import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90994 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,9,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90995 : Forces 17 181 15 [1,3,14,0,0,0,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step114953 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step114954 : Forces 17 181 16 [1,3,15,14,0,0,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step114955 : Forces 17 181 16 [1,3,0,14,15,0,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step145883 : Forces 17 181 17 [1,3,0,14,0,15,10,12,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145884 : Forces 17 181 17 [1,3,16,14,0,15,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(714,p 0x10a0d619316a2e525025271e3148),(715,p 0x84e6b0c98b51525281a2948),(3571,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step145885 : Forces 17 181 17 [1,3,0,14,16,15,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x42835874d5a8c96940a49c4a4c2c518828c2),(476,p 0x42835874c5a8c94940a49c4a4c2c518828c2),(953,p 0x16b5894a418c6),(476,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step145886 : Forces 17 181 17 [1,3,0,14,0,15,10,12,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step145887 : Forces 17 181 17 [1,3,0,14,0,15,10,12,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step145888 : Forces 17 181 17 [1,3,0,14,0,15,10,12,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step114956 : Forces 17 181 16 [1,3,0,14,0,15,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145884⟩, True.intro⟩, step145885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145886⟩, True.intro⟩, step145887⟩, True.intro⟩, step145888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114957 : Forces 17 181 16 [1,3,0,14,0,0,10,12,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d61d316a18b48b5a09a231482c518828c2),(1,p 0x5ad634529418c6)] ?_
  decide +kernel

theorem step114958 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,9,15,8,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940a49c9a239482c518828c2),(370,p 0x6b5a25291a294a1c318818c2),(2222,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step114959 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,9,0,8,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step90996 : Forces 17 181 15 [1,3,0,14,0,0,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114954⟩, True.intro⟩, step114955⟩, step114956⟩, True.intro⟩, True.intro⟩, step114957⟩, True.intro⟩, step114958⟩, True.intro⟩, step114959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114960 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step114961 : Forces 17 181 16 [1,3,15,0,14,0,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step114962 : Forces 17 181 16 [1,3,0,15,14,0,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step145889 : Forces 17 181 17 [1,3,0,0,14,15,10,12,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145890 : Forces 17 181 17 [1,3,16,0,14,15,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b94940949c68841842082102),(3,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145891 : Forces 17 181 17 [1,3,0,16,14,15,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x42835874d5a8c96940a49c4a4c2c518828c2),(476,p 0x42835874c5a8c94940a49c4a4c2c518828c2),(953,p 0x16b5894a418c6),(476,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step145892 : Forces 17 181 17 [1,3,0,0,14,15,10,12,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step145893 : Forces 17 181 17 [1,3,0,0,14,15,10,12,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step145894 : Forces 17 181 17 [1,3,0,0,14,15,10,12,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114963 : Forces 17 181 16 [1,3,0,0,14,15,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145890⟩, step145891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145892⟩, True.intro⟩, step145893⟩, True.intro⟩, step145894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114964 : Forces 17 181 16 [1,3,0,0,14,0,10,12,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d61d316a18b48b5a0990628d2c518828c2),(1,p 0x5ad618c61218c6)] ?_
  decide +kernel

theorem step114965 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,9,15,8,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940a49c990628f2c518828c2),(370,p 0x6b5a25290c63091c318818c2),(2222,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step114966 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,9,0,8,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step90997 : Forces 17 181 15 [1,3,0,0,14,0,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114961⟩, step114962⟩, True.intro⟩, step114963⟩, True.intro⟩, True.intro⟩, step114964⟩, True.intro⟩, step114965⟩, True.intro⟩, step114966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114967 : Forces 17 181 16 [1,3,0,0,0,14,10,12,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114968 : Forces 17 181 16 [1,3,15,0,0,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step145895 : Forces 17 181 17 [1,3,0,15,0,14,10,12,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145896 : Forces 17 181 17 [1,3,16,15,0,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(714,p 0x10a0d619316a2e525025271e3148),(715,p 0x84e6b0c98b51525281a2948),(3571,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step168115 : Forces 17 181 18 [1,3,0,15,16,14,10,12,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step168116 : Forces 17 181 18 [1,3,17,15,16,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step168117 : Forces 17 181 18 [1,3,0,15,16,14,10,12,17,9,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0e98b50c5a45ad02c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step176171 : Forces 17 181 19 [1,3,0,15,16,14,10,12,0,9,17,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step176172 : Forces 17 181 19 [1,3,18,15,16,14,10,12,0,9,17,8,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step176173 : Forces 17 181 19 [1,3,0,15,16,14,10,12,18,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step176174 : Forces 17 181 19 [1,3,0,15,16,14,10,12,0,9,17,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step168118 : Forces 17 181 18 [1,3,0,15,16,14,10,12,0,9,17,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168119 : Forces 17 181 18 [1,3,0,15,16,14,10,12,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step145897 : Forces 17 181 17 [1,3,0,15,16,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168117⟩, True.intro⟩, step168118⟩, True.intro⟩, step168119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145898 : Forces 17 181 17 [1,3,0,15,0,14,10,12,16,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145899 : Forces 17 181 17 [1,3,0,15,0,14,10,12,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145900 : Forces 17 181 17 [1,3,0,15,0,14,10,12,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step114969 : Forces 17 181 16 [1,3,0,15,0,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145896⟩, True.intro⟩, step145897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145898⟩, True.intro⟩, step145899⟩, True.intro⟩, step145900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145901 : Forces 17 181 17 [1,3,0,0,15,14,10,12,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145902 : Forces 17 181 17 [1,3,16,0,15,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b94940949c68841842082102),(3,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step168120 : Forces 17 181 18 [1,3,0,16,15,14,10,12,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step168121 : Forces 17 181 18 [1,3,17,16,15,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step168122 : Forces 17 181 18 [1,3,0,16,15,14,10,12,17,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step176175 : Forces 17 181 19 [1,3,0,16,15,14,10,12,0,9,17,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step176176 : Forces 17 181 19 [1,3,18,16,15,14,10,12,0,9,17,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step176177 : Forces 17 181 19 [1,3,0,16,15,14,10,12,18,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step176178 : Forces 17 181 19 [1,3,0,16,15,14,10,12,0,9,17,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step168123 : Forces 17 181 18 [1,3,0,16,15,14,10,12,0,9,17,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168124 : Forces 17 181 18 [1,3,0,16,15,14,10,12,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step145903 : Forces 17 181 17 [1,3,0,16,15,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168122⟩, True.intro⟩, step168123⟩, True.intro⟩, step168124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168125 : Forces 17 181 18 [1,3,0,0,15,14,10,12,16,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step176179 : Forces 17 181 19 [1,3,17,0,15,14,10,12,16,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step176180 : Forces 17 181 19 [1,3,17,18,15,14,10,12,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 6 6 10 47 ?_
  decide +kernel

theorem step176181 : Forces 17 181 19 [1,3,17,0,15,14,10,12,16,9,18,8,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 51 ?_
  decide +kernel

theorem step176182 : Forces 17 181 19 [1,3,17,0,15,14,10,12,16,9,0,8,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step168126 : Forces 17 181 18 [1,3,17,0,15,14,10,12,16,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176181⟩, True.intro⟩, step176182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168127 : Forces 17 181 18 [1,3,0,17,15,14,10,12,16,9,0,8,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step168128 : Forces 17 181 18 [1,3,0,0,15,14,10,12,16,9,17,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step168129 : Forces 17 181 18 [1,3,0,0,15,14,10,12,16,9,0,8,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step145904 : Forces 17 181 17 [1,3,0,0,15,14,10,12,16,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168126⟩, step168127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168128⟩, True.intro⟩, step168129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145905 : Forces 17 181 17 [1,3,0,0,15,14,10,12,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145906 : Forces 17 181 17 [1,3,0,0,15,14,10,12,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114970 : Forces 17 181 16 [1,3,0,0,15,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145902⟩, step145903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145904⟩, True.intro⟩, step145905⟩, True.intro⟩, step145906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114971 : Forces 17 181 16 [1,3,0,0,0,14,10,12,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114972 : Forces 17 181 16 [1,3,0,0,0,14,10,12,0,9,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step114973 : Forces 17 181 16 [1,3,0,0,0,14,10,12,0,9,0,8,15,6,5,2] [] Required := by
  refine collision 5 8 11 16 36 ?_
  decide +kernel

theorem step90998 : Forces 17 181 15 [1,3,0,0,0,14,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114968⟩, step114969⟩, step114970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114971⟩, True.intro⟩, step114972⟩, True.intro⟩, step114973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90999 : Forces 17 181 15 [1,3,0,0,0,0,10,12,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(102,p 0x42835884d5a862d2316816b39544f2c518828c2),(714,p 0x2141ac3662d4316916b41344f2c518828c2),(204,p 0x2141ac3662d4316916b41344d2c418820c2),(409,p 0xd6b4c96b50f2c91c318818c2)] ?_
  decide +kernel

theorem step91000 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,9,14,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step91001 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,9,0,8,14,6,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step71753 : Forces 17 181 14 [1,3,0,0,0,0,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90995⟩, step90996⟩, step90997⟩, step90998⟩, True.intro⟩, True.intro⟩, step90999⟩, True.intro⟩, step91000⟩, True.intro⟩, step91001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53860 : Forces 17 181 13 [1,3,0,0,0,0,10,12,0,9,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71753
  decide +kernel

theorem step53861 : Forces 17 181 13 [1,3,0,0,0,0,10,0,12,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a9483913cd2c418820c2),(2,p 0x5ad621081a59218c6),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step53862 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,9,12,8,0,6,5,2] [] Required := by
  refine priced 10002 [(235,p 0x8506b083563daa32c96839544f34618830c2),(236,p 0x8506b0835635aa32b96839544f34618830c2),(235,p 0x8506b0835635aa32b96839344f2c518828c2),(353,p 0xd6b4990840d2c91c318818c2),(1176,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step53863 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,9,0,8,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
