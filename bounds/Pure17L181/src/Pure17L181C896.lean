import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28505 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step28506 : Forces 17 181 12 [1,3,11,0,0,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step52001 : Forces 17 181 13 [1,3,0,11,0,0,0,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa6394834618830c2),(4,p 0x8506b109ab5192d282eaa2394834618830c2),(12,p 0x8506b0e9ab5192d282a9a2394834518828c2),(8,p 0x84d6b0c98b51729282689e294824418820c2),(4,p 0xd6b4c96b50a4a489e314a1c318818c2),(2,p 0x35ad16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step52002 : Forces 17 181 13 [1,3,12,11,0,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step52003 : Forces 17 181 13 [1,3,0,11,12,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c9894174c8314398834618830c2),(454,p 0x42835874d5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step87017 : Forces 17 181 15 [1,3,0,11,0,12,0,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step87018 : Forces 17 181 15 [1,3,14,11,0,12,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a9473111ca40c51862883142),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step87019 : Forces 17 181 15 [1,3,0,11,14,12,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(209,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(208,p 0x2141ac426ad464c4a0a92730839441c834618830c2),(208,p 0x2141ac3662d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step134711 : Forces 17 181 17 [1,3,0,11,0,12,14,10,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134712 : Forces 17 181 17 [1,3,16,11,0,12,14,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(442,p 0x10a0d621356a326250292714931120a40c51862883142),(89,p 0x10a0d61b316a325a5029271293111ca40a51852882942),(265,p 0x109cd619316a2a525025271a3148),(620,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step134713 : Forces 17 181 17 [1,3,0,11,16,12,14,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(161,p 0x8506b109cb519312816938a4984a4a34618830c2),(323,p 0x8506b109ab519312816938a4984a4a34618830c2),(161,p 0x42835884d5a8c98940a49c524c34618830c2),(161,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134714 : Forces 17 181 17 [1,3,0,11,0,12,14,10,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step134715 : Forces 17 181 17 [1,3,0,11,0,12,14,10,0,9,16,6,0,8,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(715,p 0x94a418c6)] ?_
  decide +kernel

theorem step134716 : Forces 17 181 17 [1,3,0,11,0,12,14,10,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step106871 : Forces 17 181 16 [1,3,0,11,0,12,14,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134712⟩, True.intro⟩, step134713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134714⟩, True.intro⟩, step134715⟩, True.intro⟩, step134716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87020 : Forces 17 181 15 [1,3,0,11,0,12,14,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106871
  decide +kernel

theorem step87021 : Forces 17 181 15 [1,3,0,11,0,12,0,10,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(112,p 0x2141ac4272d4316918b41728e622394834618830c2),(450,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(337,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(225,p 0x16b58739c18c6),(786,p 0x39ce)] ?_
  decide +kernel

theorem step87022 : Forces 17 181 15 [1,3,0,11,0,12,0,10,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 10005 [(145,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(435,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(145,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(434,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step87023 : Forces 17 181 15 [1,3,0,11,0,12,0,10,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step71190 : Forces 17 181 14 [1,3,0,11,0,12,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87018⟩, True.intro⟩, step87019⟩, True.intro⟩, step87020⟩, True.intro⟩, step87021⟩, True.intro⟩, step87022⟩, True.intro⟩, step87023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52004 : Forces 17 181 13 [1,3,0,11,0,12,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71190
  decide +kernel

theorem step87024 : Forces 17 181 15 [1,3,0,11,0,0,12,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step87025 : Forces 17 181 15 [1,3,14,11,0,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(263,p 0x2141ac3a6ad464a4a0524e4cf18a40a51852882942),(263,p 0x2141ac3662d464a4a0524e4cf18a40a51852882942),(263,p 0x2141ac3662d45ca4a04a4e44f18a40a51852882942),(264,p 0x2141ac3662d45494a089a2948),(2894,p 0x5ad625291a294a)] ?_
  decide +kernel

theorem step87026 : Forces 17 181 15 [1,3,0,11,14,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step134717 : Forces 17 181 17 [1,3,0,11,0,14,12,10,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134718 : Forces 17 181 17 [1,3,16,11,0,14,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x10a0d61b316a325a5029271293111ca40a51852882942),(371,p 0x8506b0d98b519292814938f18a40a51852882942),(1111,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step134719 : Forces 17 181 17 [1,3,0,11,16,14,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(455,p 0x42835884d5a8c98940a49c524c34618830c2),(454,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(455,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step134720 : Forces 17 181 17 [1,3,0,11,0,14,12,10,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step134721 : Forces 17 181 17 [1,3,0,11,0,14,12,10,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step134722 : Forces 17 181 17 [1,3,0,11,0,14,12,10,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step106872 : Forces 17 181 16 [1,3,0,11,0,14,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134718⟩, True.intro⟩, step134719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134720⟩, True.intro⟩, step134721⟩, True.intro⟩, step134722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87027 : Forces 17 181 15 [1,3,0,11,0,14,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106872
  decide +kernel

theorem step87028 : Forces 17 181 15 [1,3,0,11,0,0,12,10,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(926,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(185,p 0x8506b0d98b50c5a489a294824418820c2),(185,p 0x316b1e294a1c318818c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step87029 : Forces 17 181 15 [1,3,0,11,0,0,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9999 [(78,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(348,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(78,p 0x2141ac20d58e6a8c98940b49caa2394834618830c2),(232,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(233,p 0x6b5a5494a0796294824418820c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step87030 : Forces 17 181 15 [1,3,0,11,0,0,12,10,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step71191 : Forces 17 181 14 [1,3,0,11,0,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87025⟩, True.intro⟩, step87026⟩, step87027⟩, True.intro⟩, True.intro⟩, step87028⟩, True.intro⟩, step87029⟩, True.intro⟩, step87030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52005 : Forces 17 181 13 [1,3,0,11,0,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71191
  decide +kernel

theorem step52006 : Forces 17 181 13 [1,3,0,11,0,0,0,10,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(158,p 0x42835884d5a862d231682eaa6394834618830c2),(114,p 0x42835874d5a862d231682aaa2394834618830c2),(58,p 0x42835874d5a862d231682aaa2394834518828c2),(100,p 0x4283586cc5a862d231682aaa2394834518828c2),(401,p 0x4283586cc5a862d231682aa9e31482c518828c2),(14,p 0x4283586cc5a862d231682a99e31482c518828c2),(144,p 0x4283586cc5a862d22d682a99e31482c518828c2),(14,p 0x4283586cc5a862d22d682a89a31482c518828c2)] ?_
  decide +kernel

theorem step52007 : Forces 17 181 13 [1,3,0,11,0,0,0,10,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 10002 [(132,p 0x42835841ab20d51b312832aa641483c718838c2),(56,p 0x42835841ab20d51b312832aa6414834618830c2),(207,p 0x42835841ab20d51b312832aa2414834618830c2),(132,p 0x42835841ab20d519312832aa2414834618830c2),(57,p 0x42835841ab1ad51931282eaa2394834618830c2),(433,p 0x1ad69525282279a294824418820c2)] ?_
  decide +kernel

theorem step52008 : Forces 17 181 13 [1,3,0,11,0,0,0,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa6394834618830c2),(4,p 0x109ab5192d282eaa2394834618830c2),(12,p 0xe9ab5192d282a9a2394834518828c2),(8,p 0xc98b51729282689e294824418820c2),(4,p 0xc96b50a4a489e314a1c318818c2),(2,p 0x16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step28507 : Forces 17 181 12 [1,3,0,11,0,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step52001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52002⟩, True.intro⟩, step52003⟩, step52004⟩, step52005⟩, True.intro⟩, step52006⟩, True.intro⟩, step52007⟩, True.intro⟩, step52008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52009 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step52010 : Forces 17 181 13 [1,3,12,0,11,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step52011 : Forces 17 181 13 [1,3,0,12,11,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c9894174c8314398834618830c2),(454,p 0x42835874d5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step52012 : Forces 17 181 13 [1,3,0,0,11,12,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835884d5a8c98941528e612728f34618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step87031 : Forces 17 181 15 [1,3,0,0,11,0,12,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step87032 : Forces 17 181 15 [1,3,14,0,11,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x2141ac3662d464a4a0524e44831468a41852082902),(555,p 0x2141ac3662d45ca4a0524e44831458a41842082102),(1667,p 0x2d6b1294863182108),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step87033 : Forces 17 181 15 [1,3,0,14,11,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step87034 : Forces 17 181 15 [1,3,0,0,11,14,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(270,p 0x10a0d61b316a325250292712930d2c518828c2),(1081,p 0x18c6)] ?_
  decide +kernel

theorem step87035 : Forces 17 181 15 [1,3,0,0,11,0,12,10,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(170,p 0x2141ac4282d4356918b40c59ca9462913c618830c2),(256,p 0x10a0d61b316a18b48c5a0990628f2c518828c2),(510,p 0x8506b0d98b50c5a4990628d2c518828c2),(213,p 0x6b5a64b5a878c62891c318818c2),(85,p 0x192d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step87036 : Forces 17 181 15 [1,3,0,0,11,0,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(110,p 0x2141ac20d5906a8d98940c49ca9462913c718838c2),(439,p 0x2141ac20d5906a8d98940c49ca9262913c618830c2),(220,p 0x6b5a29290c63091c318818c2),(440,p 0x6b5a25290c63091c318818c2),(220,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step87037 : Forces 17 181 15 [1,3,0,0,11,0,12,10,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step71192 : Forces 17 181 14 [1,3,0,0,11,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87032⟩, step87033⟩, True.intro⟩, step87034⟩, True.intro⟩, True.intro⟩, step87035⟩, True.intro⟩, step87036⟩, True.intro⟩, step87037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52013 : Forces 17 181 13 [1,3,0,0,11,0,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71192
  decide +kernel

theorem step52014 : Forces 17 181 13 [1,3,0,0,11,0,0,10,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(444,p 0x42835884d5a862d231682ea92628f34618830c2),(112,p 0x4283586cc5a862d231682aa90628d2c518828c2),(111,p 0x4283586cc5a862d22d682aa90628d2c518828c2),(111,p 0x4283586cc5a862d22d682a990628d2c518828c2),(111,p 0x2141ac3662d431692a88e628d2c518828c2),(222,p 0x1ad68b5ac78c63091c318818c2)] ?_
  decide +kernel

theorem step52015 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 10004 [(155,p 0x42835841ab20d519312832a92629134618830c2),(78,p 0x42835841ab1cd519312832a92628f34618830c2),(387,p 0x42835841ab1cd519312832990628f34618830c2),(78,p 0x42835841ab1ad51931282e990628f34618830c2),(542,p 0x94a488c63091c318818c2)] ?_
  decide +kernel

theorem step52016 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step28508 : Forces 17 181 12 [1,3,0,0,11,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step52009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52010⟩, step52011⟩, True.intro⟩, step52012⟩, step52013⟩, True.intro⟩, step52014⟩, True.intro⟩, step52015⟩, True.intro⟩, step52016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52017 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step52018 : Forces 17 181 13 [1,3,12,0,0,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step87038 : Forces 17 181 15 [1,3,0,12,0,11,0,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step87039 : Forces 17 181 15 [1,3,14,12,0,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a9473111ca40c51862883142),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step87040 : Forces 17 181 15 [1,3,0,12,14,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(209,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(208,p 0x2141ac426ad464c4a0a92730839441c834618830c2),(208,p 0x2141ac3662d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step134723 : Forces 17 181 17 [1,3,0,12,0,11,14,10,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159489 : Forces 17 181 18 [1,3,16,12,0,11,14,10,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step159490 : Forces 17 181 18 [1,3,16,12,17,11,14,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 28 ?_
  decide +kernel

theorem step159491 : Forces 17 181 18 [1,3,16,12,0,11,14,10,17,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x2141ac3662d4316916b4111ca40a51852882942),(277,p 0x109cd619316a1a3148),(1111,p 0xe9ad619316a1a2948)] ?_
  decide +kernel

theorem step159492 : Forces 17 181 18 [1,3,16,12,0,11,14,10,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step159493 : Forces 17 181 18 [1,3,16,12,0,11,14,10,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step134724 : Forces 17 181 17 [1,3,16,12,0,11,14,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159491⟩, True.intro⟩, step159492⟩, True.intro⟩, step159493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134725 : Forces 17 181 17 [1,3,0,12,16,11,14,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(455,p 0x42835884d5a8c98940a49c524c34618830c2),(454,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(455,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step134726 : Forces 17 181 17 [1,3,0,12,0,11,14,10,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step134727 : Forces 17 181 17 [1,3,0,12,0,11,14,10,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step134728 : Forces 17 181 17 [1,3,0,12,0,11,14,10,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step106873 : Forces 17 181 16 [1,3,0,12,0,11,14,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134724⟩, True.intro⟩, step134725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134726⟩, True.intro⟩, step134727⟩, True.intro⟩, step134728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87041 : Forces 17 181 15 [1,3,0,12,0,11,14,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106873
  decide +kernel

theorem step87042 : Forces 17 181 15 [1,3,0,12,0,11,0,10,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(112,p 0x2141ac4272d4316918b41728e622394834618830c2),(450,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(337,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(225,p 0x16b58739c18c6),(786,p 0x39ce)] ?_
  decide +kernel

theorem step87043 : Forces 17 181 15 [1,3,0,12,0,11,0,10,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 10005 [(145,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(435,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(145,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(434,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step87044 : Forces 17 181 15 [1,3,0,12,0,11,0,10,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step71193 : Forces 17 181 14 [1,3,0,12,0,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87039⟩, True.intro⟩, step87040⟩, True.intro⟩, step87041⟩, True.intro⟩, step87042⟩, True.intro⟩, step87043⟩, True.intro⟩, step87044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52019 : Forces 17 181 13 [1,3,0,12,0,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71193
  decide +kernel

theorem step52020 : Forces 17 181 13 [1,3,0,0,12,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835884d5a8c98941528e612728f34618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step87045 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step87046 : Forces 17 181 15 [1,3,14,0,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134729 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134730 : Forces 17 181 17 [1,3,16,14,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step134731 : Forces 17 181 17 [1,3,0,14,16,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(455,p 0x42835884d5a8c98940a49c524c34618830c2),(454,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(455,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step159494 : Forces 17 181 18 [1,3,0,14,0,11,12,10,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159495 : Forces 17 181 18 [1,3,17,14,0,11,12,10,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step159496 : Forces 17 181 18 [1,3,0,14,17,11,12,10,16,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step159497 : Forces 17 181 18 [1,3,0,14,0,11,12,10,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step159498 : Forces 17 181 18 [1,3,0,14,0,11,12,10,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step134732 : Forces 17 181 17 [1,3,0,14,0,11,12,10,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159495⟩, True.intro⟩, step159496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159497⟩, True.intro⟩, step159498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134733 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step134734 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step106874 : Forces 17 181 16 [1,3,0,14,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134730⟩, True.intro⟩, step134731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134732⟩, True.intro⟩, step134733⟩, True.intro⟩, step134734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87047 : Forces 17 181 15 [1,3,0,14,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106874
  decide +kernel

theorem step134735 : Forces 17 181 17 [1,3,0,0,14,11,12,10,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159499 : Forces 17 181 18 [1,3,16,0,14,11,12,10,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159500 : Forces 17 181 18 [1,3,16,17,14,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step173020 : Forces 17 181 19 [1,3,16,0,14,11,12,10,17,9,0,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step173021 : Forces 17 181 19 [1,3,16,18,14,11,12,10,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 5 6 10 48 ?_
  decide +kernel

theorem step173022 : Forces 17 181 19 [1,3,16,0,14,11,12,10,17,9,18,6,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step173023 : Forces 17 181 19 [1,3,16,0,14,11,12,10,17,9,0,6,18,8,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step159501 : Forces 17 181 18 [1,3,16,0,14,11,12,10,17,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173022⟩, True.intro⟩, step173023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159502 : Forces 17 181 18 [1,3,16,0,14,11,12,10,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step159503 : Forces 17 181 18 [1,3,16,0,14,11,12,10,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step134736 : Forces 17 181 17 [1,3,16,0,14,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159501⟩, True.intro⟩, step159502⟩, True.intro⟩, step159503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134737 : Forces 17 181 17 [1,3,0,16,14,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(455,p 0x42835884d5a8c98940a49c524c34618830c2),(454,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(455,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step134738 : Forces 17 181 17 [1,3,0,0,14,11,12,10,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step134739 : Forces 17 181 17 [1,3,0,0,14,11,12,10,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step134740 : Forces 17 181 17 [1,3,0,0,14,11,12,10,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 4 7 11 16 37 ?_
  decide +kernel

theorem step106875 : Forces 17 181 16 [1,3,0,0,14,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134736⟩, step134737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134738⟩, True.intro⟩, step134739⟩, True.intro⟩, step134740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87048 : Forces 17 181 15 [1,3,0,0,14,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106875
  decide +kernel

theorem step87049 : Forces 17 181 15 [1,3,0,0,0,11,12,10,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step87050 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step87051 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step71194 : Forces 17 181 14 [1,3,0,0,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87046⟩, step87047⟩, step87048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87049⟩, True.intro⟩, step87050⟩, True.intro⟩, step87051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52021 : Forces 17 181 13 [1,3,0,0,0,11,12,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71194
  decide +kernel

theorem step52022 : Forces 17 181 13 [1,3,0,0,0,11,0,10,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(172,p 0x42835884d5a862d231682e51cc4cf34618830c2),(87,p 0x4283587cd5a862d231682a51cc44f34618830c2),(258,p 0x42835874d5a862d231682a51cc44f34518828c2),(259,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(172,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(259,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step52023 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 10006 [(33,p 0x42835841ab20d51b31283259cc4d134618830c2),(266,p 0x42835841ab1ed51931282e51cc4d134618830c2),(99,p 0x42835841ab1ed51931282e51cc45134618830c2),(299,p 0x42835841ab1ad51931282e51cc44f34618830c2),(82,p 0x6b5a25292239cc2c91c318818c2),(83,p 0x25292239cc2c91c318818c2),(83,p 0x94a439ce2c91c318818c2),(299,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step52024 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step28509 : Forces 17 181 12 [1,3,0,0,0,11,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step52017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52018⟩, step52019⟩, step52020⟩, True.intro⟩, step52021⟩, True.intro⟩, step52022⟩, True.intro⟩, step52023⟩, True.intro⟩, step52024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52025 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step52026 : Forces 17 181 13 [1,3,12,0,0,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step87052 : Forces 17 181 15 [1,3,0,12,0,0,11,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step87053 : Forces 17 181 15 [1,3,14,12,0,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(263,p 0x2141ac3a6ad464a4a0524e4cf18a40a51852882942),(263,p 0x2141ac3662d464a4a0524e4cf18a40a51852882942),(263,p 0x2141ac3662d45ca4a04a4e44f18a40a51852882942),(264,p 0x2141ac3662d45494a089a2948),(2894,p 0x5ad625291a294a)] ?_
  decide +kernel

theorem step87054 : Forces 17 181 15 [1,3,0,12,14,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step134741 : Forces 17 181 17 [1,3,0,12,0,14,11,10,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159504 : Forces 17 181 18 [1,3,16,12,0,14,11,10,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step159505 : Forces 17 181 18 [1,3,16,12,17,14,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 31 ?_
  decide +kernel

theorem step159506 : Forces 17 181 18 [1,3,16,12,0,14,11,10,17,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x2141ac3662d4316916b4111ca40a51852882942),(277,p 0x109cd619316a1a3148),(1111,p 0xe9ad619316a1a2948)] ?_
  decide +kernel

theorem step159507 : Forces 17 181 18 [1,3,16,12,0,14,11,10,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step159508 : Forces 17 181 18 [1,3,16,12,0,14,11,10,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step134742 : Forces 17 181 17 [1,3,16,12,0,14,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159506⟩, True.intro⟩, step159507⟩, True.intro⟩, step159508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134743 : Forces 17 181 17 [1,3,0,12,16,14,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(455,p 0x42835884d5a8c98940a49c524c34618830c2),(454,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(455,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step134744 : Forces 17 181 17 [1,3,0,12,0,14,11,10,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step134745 : Forces 17 181 17 [1,3,0,12,0,14,11,10,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step134746 : Forces 17 181 17 [1,3,0,12,0,14,11,10,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step106876 : Forces 17 181 16 [1,3,0,12,0,14,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134742⟩, True.intro⟩, step134743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134744⟩, True.intro⟩, step134745⟩, True.intro⟩, step134746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87055 : Forces 17 181 15 [1,3,0,12,0,14,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106876
  decide +kernel

theorem step87056 : Forces 17 181 15 [1,3,0,12,0,0,11,10,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(926,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(185,p 0x8506b0d98b50c5a489a294824418820c2),(185,p 0x316b1e294a1c318818c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step87057 : Forces 17 181 15 [1,3,0,12,0,0,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9999 [(78,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(348,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(78,p 0x2141ac20d58e6a8c98940b49caa2394834618830c2),(232,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(233,p 0x6b5a5494a0796294824418820c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step87058 : Forces 17 181 15 [1,3,0,12,0,0,11,10,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step71195 : Forces 17 181 14 [1,3,0,12,0,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87053⟩, True.intro⟩, step87054⟩, step87055⟩, True.intro⟩, True.intro⟩, step87056⟩, True.intro⟩, step87057⟩, True.intro⟩, step87058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52027 : Forces 17 181 13 [1,3,0,12,0,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71195
  decide +kernel

theorem step87059 : Forces 17 181 15 [1,3,0,0,12,0,11,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step87060 : Forces 17 181 15 [1,3,14,0,12,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x2141ac3662d464a4a0524e44831468a41852082902),(555,p 0x2141ac3662d45ca4a0524e44831458a41842082102),(1667,p 0x2d6b1294863182108),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step87061 : Forces 17 181 15 [1,3,0,14,12,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step87062 : Forces 17 181 15 [1,3,0,0,12,14,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(270,p 0x10a0d61b316a325250292712930d2c518828c2),(1081,p 0x18c6)] ?_
  decide +kernel

theorem step87063 : Forces 17 181 15 [1,3,0,0,12,0,11,10,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(170,p 0x2141ac4282d4356918b40c59ca9462913c618830c2),(256,p 0x10a0d61b316a18b48c5a0990628f2c518828c2),(510,p 0x8506b0d98b50c5a4990628d2c518828c2),(213,p 0x6b5a64b5a878c62891c318818c2),(85,p 0x192d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step87064 : Forces 17 181 15 [1,3,0,0,12,0,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(110,p 0x2141ac20d5906a8d98940c49ca9462913c718838c2),(439,p 0x2141ac20d5906a8d98940c49ca9262913c618830c2),(220,p 0x6b5a29290c63091c318818c2),(440,p 0x6b5a25290c63091c318818c2),(220,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step87065 : Forces 17 181 15 [1,3,0,0,12,0,11,10,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step71196 : Forces 17 181 14 [1,3,0,0,12,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87060⟩, step87061⟩, True.intro⟩, step87062⟩, True.intro⟩, True.intro⟩, step87063⟩, True.intro⟩, step87064⟩, True.intro⟩, step87065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52028 : Forces 17 181 13 [1,3,0,0,12,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71196
  decide +kernel

theorem step87066 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step87067 : Forces 17 181 15 [1,3,14,0,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134747 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134748 : Forces 17 181 17 [1,3,16,14,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step134749 : Forces 17 181 17 [1,3,0,14,16,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10006 [(235,p 0x8506b10a0b519312818938a4984a4a3c718838c2),(236,p 0x8506b109ab519312816938a4984a4a34618830c2),(353,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159509 : Forces 17 181 18 [1,3,0,14,0,12,11,10,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159510 : Forces 17 181 18 [1,3,17,14,0,12,11,10,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step159511 : Forces 17 181 18 [1,3,0,14,17,12,11,10,16,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step159512 : Forces 17 181 18 [1,3,0,14,0,12,11,10,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step159513 : Forces 17 181 18 [1,3,0,14,0,12,11,10,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step134750 : Forces 17 181 17 [1,3,0,14,0,12,11,10,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159510⟩, True.intro⟩, step159511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159512⟩, True.intro⟩, step159513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134751 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,9,16,6,0,8,5,2] [] Required := by
  refine priced 9999 [(362,p 0x10a0d6106ac735464c4a0624e292622414834618830c2),(290,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(145,p 0x2139ac2a525025271a294824418820c2),(435,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step134752 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,9,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106877 : Forces 17 181 16 [1,3,0,14,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134748⟩, True.intro⟩, step134749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134750⟩, True.intro⟩, step134751⟩, True.intro⟩, step134752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87068 : Forces 17 181 15 [1,3,0,14,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106877
  decide +kernel

theorem step134753 : Forces 17 181 17 [1,3,0,0,14,12,11,10,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159514 : Forces 17 181 18 [1,3,16,0,14,12,11,10,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159515 : Forces 17 181 18 [1,3,16,17,14,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step159516 : Forces 17 181 18 [1,3,16,0,14,12,11,10,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step159517 : Forces 17 181 18 [1,3,16,0,14,12,11,10,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step159518 : Forces 17 181 18 [1,3,16,0,14,12,11,10,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step134754 : Forces 17 181 17 [1,3,16,0,14,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159516⟩, True.intro⟩, step159517⟩, True.intro⟩, step159518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134755 : Forces 17 181 17 [1,3,0,16,14,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10006 [(235,p 0x8506b10a0b519312818938a4984a4a3c718838c2),(236,p 0x8506b109ab519312816938a4984a4a34618830c2),(353,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134756 : Forces 17 181 17 [1,3,0,0,14,12,11,10,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step134757 : Forces 17 181 17 [1,3,0,0,14,12,11,10,0,9,16,6,0,8,5,2] [] Required := by
  refine priced 10004 [(76,p 0x10a0d6106ac83546cc4a0624e29261492913c718838c2),(458,p 0x10a0d6106ac835464c4a0624e29261492913c718838c2),(77,p 0x10a0d6106ac835464c4a05a4e292612928f2c518828c2),(152,p 0x35ad1494891c318818c2)] ?_
  decide +kernel

theorem step134758 : Forces 17 181 17 [1,3,0,0,14,12,11,10,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 4 7 11 16 37 ?_
  decide +kernel

theorem step106878 : Forces 17 181 16 [1,3,0,0,14,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134754⟩, step134755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134756⟩, True.intro⟩, step134757⟩, True.intro⟩, step134758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87069 : Forces 17 181 15 [1,3,0,0,14,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106878
  decide +kernel

theorem step87070 : Forces 17 181 15 [1,3,0,0,0,12,11,10,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step87071 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step87072 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 8 11 15 33 ?_
  decide +kernel

theorem step71197 : Forces 17 181 14 [1,3,0,0,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87067⟩, step87068⟩, step87069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87070⟩, True.intro⟩, step87071⟩, True.intro⟩, step87072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52029 : Forces 17 181 13 [1,3,0,0,0,12,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71197
  decide +kernel

theorem step52030 : Forces 17 181 13 [1,3,0,0,0,0,11,10,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step52031 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step52032 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step28510 : Forces 17 181 12 [1,3,0,0,0,0,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step52025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52026⟩, step52027⟩, step52028⟩, step52029⟩, True.intro⟩, True.intro⟩, step52030⟩, True.intro⟩, step52031⟩, True.intro⟩, step52032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28511 : Forces 17 181 12 [1,3,0,0,0,0,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(325,p 0x8506b109ab50c5a462d05d54cf34618830c2),(65,p 0x8506b0d98b50c5a462d055544f34518828c2),(86,p 0x8506b0d98b50c5a462d055344d2c518828c2),(347,p 0x8506b0d98b50c5a462d05533cd2c518828c2),(64,p 0x8506b0d98b50c5a45ad05533cd2c518828c2),(22,p 0x4283586cc5a85ad25533cb24418820c2),(65,p 0x42835864c5a85ad25533cb24418820c2),(152,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step28512 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,9,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(290,p 0x8506b0835641aa3262506554d134618830c2),(72,p 0x8506b0835641aa32625065545134618830c2),(290,p 0x8506b0835635aa3262505d544f34618830c2),(145,p 0x1b35ac2a4a5044f34b24418820c2),(145,p 0xd6b44a5244d2c91c318818c2),(145,p 0x4a5244d2c91c318818c2),(145,p 0x4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step28513 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11399 : Forces 17 181 11 [1,3,0,0,0,0,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step28505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28506⟩, step28507⟩, step28508⟩, step28509⟩, step28510⟩, True.intro⟩, step28511⟩, True.intro⟩, step28512⟩, True.intro⟩, step28513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
