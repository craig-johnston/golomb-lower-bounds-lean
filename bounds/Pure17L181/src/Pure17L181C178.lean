import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75762 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,7,0,9,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step75763 : Forces 17 181 15 [1,3,14,0,0,0,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step95158 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,7,0,9,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step95159 : Forces 17 181 16 [1,3,15,14,0,0,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(476,p 0x2141ac3662d45ca4a04a4e44f18a40a51852882942),(953,p 0x2139ac3262d45494a089a2948),(3333,p 0x5ad625291a294a)] ?_
  decide +kernel

theorem step95160 : Forces 17 181 16 [1,3,0,14,15,0,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step119951 : Forces 17 181 17 [1,3,0,14,0,15,10,12,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step119952 : Forces 17 181 17 [1,3,16,14,0,15,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 9999 [(385,p 0x2141ac3262d45ca4a04a4e3c62902946),(384,p 0x109cd619316a2e525025271e2948),(769,p 0x84e6b0c98b51525281e2948),(3077,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step119953 : Forces 17 181 17 [1,3,0,14,16,15,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a8c96940a49c4a4c2c518828c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(2,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step119954 : Forces 17 181 17 [1,3,0,14,0,15,10,12,16,7,0,9,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x42835874c5a862d22d682239482c518828c2),(1,p 0x2139ac3262d42d691e314824418820c2),(1,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step119955 : Forces 17 181 17 [1,3,0,14,0,15,10,12,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step119956 : Forces 17 181 17 [1,3,0,14,0,15,10,12,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step95161 : Forces 17 181 16 [1,3,0,14,0,15,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119952⟩, True.intro⟩, step119953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119954⟩, True.intro⟩, step119955⟩, True.intro⟩, step119956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95162 : Forces 17 181 16 [1,3,0,14,0,0,10,12,15,7,0,9,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step95163 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,7,15,9,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step95164 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,7,0,9,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step75764 : Forces 17 181 15 [1,3,0,14,0,0,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step95158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95159⟩, True.intro⟩, step95160⟩, step95161⟩, True.intro⟩, True.intro⟩, step95162⟩, True.intro⟩, step95163⟩, True.intro⟩, step95164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95165 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,7,0,9,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step95166 : Forces 17 181 16 [1,3,15,0,14,0,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(1,p 0x1ad6972d6a1294863182108),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step95167 : Forces 17 181 16 [1,3,0,15,14,0,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step119957 : Forces 17 181 17 [1,3,0,0,14,15,10,12,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step119958 : Forces 17 181 17 [1,3,16,0,14,15,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab5192d2814938949878a41852082902),(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step119959 : Forces 17 181 17 [1,3,0,16,14,15,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a8c96940a49c4a4c2c518828c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(2,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step119960 : Forces 17 181 17 [1,3,0,0,14,15,10,12,16,7,0,9,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad4316916b40f2c518828c2),(1,p 0x2141ac3662d4316916b40f2c518828c2),(2,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step119961 : Forces 17 181 17 [1,3,0,0,14,15,10,12,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step119962 : Forces 17 181 17 [1,3,0,0,14,15,10,12,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step95168 : Forces 17 181 16 [1,3,0,0,14,15,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119958⟩, step119959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119960⟩, True.intro⟩, step119961⟩, True.intro⟩, step119962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95169 : Forces 17 181 16 [1,3,0,0,14,0,10,12,15,7,0,9,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step95170 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,7,15,9,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step95171 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,7,0,9,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step75765 : Forces 17 181 15 [1,3,0,0,14,0,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step95165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95166⟩, step95167⟩, True.intro⟩, step95168⟩, True.intro⟩, True.intro⟩, step95169⟩, True.intro⟩, step95170⟩, True.intro⟩, step95171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95172 : Forces 17 181 16 [1,3,0,0,0,14,10,12,0,7,0,9,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step95173 : Forces 17 181 16 [1,3,15,0,0,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(833,p 0x109cd619316a2e525025271e58841842082102),(834,p 0x84e6b0c98b51529281a58841842082102),(1666,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step119963 : Forces 17 181 17 [1,3,0,15,0,14,10,12,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step119964 : Forces 17 181 17 [1,3,16,15,0,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine priced 9999 [(385,p 0x2141ac3262d45ca4a04a4e3c62902946),(384,p 0x109cd619316a2e525025271e2948),(769,p 0x84e6b0c98b51525281e2948),(3077,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step150281 : Forces 17 181 18 [1,3,0,15,16,14,10,12,0,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step150282 : Forces 17 181 18 [1,3,17,15,16,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step150283 : Forces 17 181 18 [1,3,0,15,16,14,10,12,17,7,0,9,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step150284 : Forces 17 181 18 [1,3,0,15,16,14,10,12,0,7,17,9,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step150285 : Forces 17 181 18 [1,3,0,15,16,14,10,12,0,7,0,9,17,5,6,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step119965 : Forces 17 181 17 [1,3,0,15,16,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150283⟩, True.intro⟩, step150284⟩, True.intro⟩, step150285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119966 : Forces 17 181 17 [1,3,0,15,0,14,10,12,16,7,0,9,0,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x42835874c5a862d22d682239482c518828c2),(1,p 0x2139ac3262d42d691e314824418820c2),(1,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step150286 : Forces 17 181 18 [1,3,0,15,0,14,10,12,0,7,16,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step150287 : Forces 17 181 18 [1,3,17,15,0,14,10,12,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 32 ?_
  decide +kernel

theorem step150288 : Forces 17 181 18 [1,3,0,15,17,14,10,12,0,7,16,9,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 32 ?_
  decide +kernel

theorem step150289 : Forces 17 181 18 [1,3,0,15,0,14,10,12,17,7,16,9,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step150290 : Forces 17 181 18 [1,3,0,15,0,14,10,12,0,7,16,9,17,5,6,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step119967 : Forces 17 181 17 [1,3,0,15,0,14,10,12,0,7,16,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150287⟩, True.intro⟩, step150288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119968 : Forces 17 181 17 [1,3,0,15,0,14,10,12,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step95174 : Forces 17 181 16 [1,3,0,15,0,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119964⟩, True.intro⟩, step119965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119966⟩, True.intro⟩, step119967⟩, True.intro⟩, step119968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119969 : Forces 17 181 17 [1,3,0,0,15,14,10,12,0,7,0,9,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step150291 : Forces 17 181 18 [1,3,16,0,15,14,10,12,0,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step150292 : Forces 17 181 18 [1,3,16,17,15,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step150293 : Forces 17 181 18 [1,3,16,0,15,14,10,12,17,7,0,9,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step150294 : Forces 17 181 18 [1,3,16,0,15,14,10,12,0,7,17,9,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step150295 : Forces 17 181 18 [1,3,16,0,15,14,10,12,0,7,0,9,17,5,6,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step119970 : Forces 17 181 17 [1,3,16,0,15,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150293⟩, True.intro⟩, step150294⟩, True.intro⟩, step150295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150296 : Forces 17 181 18 [1,3,0,16,15,14,10,12,0,7,0,9,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step150297 : Forces 17 181 18 [1,3,17,16,15,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step150298 : Forces 17 181 18 [1,3,0,16,15,14,10,12,17,7,0,9,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step150299 : Forces 17 181 18 [1,3,0,16,15,14,10,12,0,7,17,9,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step150300 : Forces 17 181 18 [1,3,0,16,15,14,10,12,0,7,0,9,17,5,6,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step119971 : Forces 17 181 17 [1,3,0,16,15,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step150296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150298⟩, True.intro⟩, step150299⟩, True.intro⟩, step150300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119972 : Forces 17 181 17 [1,3,0,0,15,14,10,12,16,7,0,9,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac3a6ad4316916b40f2c518828c2),(588,p 0x109cd619316a16b48b24418820c2),(1177,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step119973 : Forces 17 181 17 [1,3,0,0,15,14,10,12,0,7,16,9,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0d6106ac835464c4a0624e292612929134618830c2),(588,p 0x35ad1494891c318818c2),(1177,p 0x1218c6)] ?_
  decide +kernel

theorem step119974 : Forces 17 181 17 [1,3,0,0,15,14,10,12,0,7,0,9,16,5,6,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step95175 : Forces 17 181 16 [1,3,0,0,15,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step119969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119970⟩, step119971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119972⟩, True.intro⟩, step119973⟩, True.intro⟩, step119974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95176 : Forces 17 181 16 [1,3,0,0,0,14,10,12,15,7,0,9,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step95177 : Forces 17 181 16 [1,3,0,0,0,14,10,12,0,7,15,9,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step95178 : Forces 17 181 16 [1,3,0,0,0,14,10,12,0,7,0,9,15,5,6,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step75766 : Forces 17 181 15 [1,3,0,0,0,14,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step95172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95173⟩, step95174⟩, step95175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95176⟩, True.intro⟩, step95177⟩, True.intro⟩, step95178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75767 : Forces 17 181 15 [1,3,0,0,0,0,10,12,14,7,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(426,p 0x42835874c5a862d2316816b39544f2c518828c2),(212,p 0x2141ac3662d4316916b41344f2c518828c2),(639,p 0x109cd619316a16b4913cb24418820c2),(425,p 0x2d6b1a59218c6),(213,p 0x1a294a)] ?_
  decide +kernel

theorem step75768 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,7,14,9,0,5,6,2] [] Required := by
  refine priced 10001 [(412,p 0x42835841ab20d51931281893954d13c618830c2),(207,p 0x2141ac1cd5992d2814939344f2c518828c2),(206,p 0x109cd61729281293913cb24418820c2),(103,p 0x35ad12948d2c91c318818c2),(412,p 0x12948d2c91c318818c2)] ?_
  decide +kernel

theorem step75769 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,7,0,9,14,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step58614 : Forces 17 181 14 [1,3,0,0,0,0,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step75762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75763⟩, step75764⟩, step75765⟩, step75766⟩, True.intro⟩, True.intro⟩, step75767⟩, True.intro⟩, step75768⟩, True.intro⟩, step75769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35258 : Forces 17 181 13 [1,3,0,0,0,0,10,12,0,7,0,9,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58614
  decide +kernel

theorem step35259 : Forces 17 181 13 [1,3,0,0,0,0,10,0,12,7,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(149,p 0x8506b10a0b50e5a4c9883975513c718838c2),(448,p 0x8506b0e98b50c5a4b94839344f2c518828c2),(149,p 0x8506b0e98b50c5a4b9483933cf2c518828c2),(150,p 0x8506b0d98b50c5a4a9483913cd2c418820c2),(447,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step35260 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,7,12,9,0,5,6,2] [] Required := by
  refine priced 10008 [(105,p 0x8506b0835641aa3ac9883974d13c718838c2),(106,p 0x8506b0835641aa32c9883954d13c718838c2),(421,p 0x8506b0835639aa32b96839344f34518828c2),(315,p 0x35ad2a890838f2c91c318818c2),(211,p 0xd6b4990840d2c91c318818c2),(1053,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step35261 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,7,0,9,12,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
