import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47826 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47827 : Forces 17 181 13 [1,3,12,0,0,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step84201 : Forces 17 181 15 [1,3,0,12,0,0,10,11,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step84202 : Forces 17 181 15 [1,3,14,12,0,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f35ac3262d45494a079a2948),(1,p 0x25291a294a)] ?_
  decide +kernel

theorem step84203 : Forces 17 181 15 [1,3,0,12,14,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131935 : Forces 17 181 17 [1,3,0,12,0,14,10,11,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157522 : Forces 17 181 18 [1,3,16,12,0,14,10,11,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step157523 : Forces 17 181 18 [1,3,16,12,17,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 31 ?_
  decide +kernel

theorem step157524 : Forces 17 181 18 [1,3,16,12,0,14,10,11,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 28 ?_
  decide +kernel

theorem step157525 : Forces 17 181 18 [1,3,16,12,0,14,10,11,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step157526 : Forces 17 181 18 [1,3,16,12,0,14,10,11,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step131936 : Forces 17 181 17 [1,3,16,12,0,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157524⟩, True.intro⟩, step157525⟩, True.intro⟩, step157526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131937 : Forces 17 181 17 [1,3,0,12,16,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(270,p 0x8506b10a0b519312818938a4984a4a3c718838c2),(451,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(180,p 0x2141ac3662d464a4a0524e2c518828c2),(270,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step131938 : Forces 17 181 17 [1,3,0,12,0,14,10,11,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(220,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(183,p 0x4283586cc5a862d22d682239482c518828c2),(769,p 0x2139ac3262d42d691e314824418820c2),(147,p 0x5cb5a8294a1c318818c2)] ?_
  decide +kernel

theorem step157527 : Forces 17 181 18 [1,3,0,12,0,14,10,11,0,6,16,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157528 : Forces 17 181 18 [1,3,17,12,0,14,10,11,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step157529 : Forces 17 181 18 [1,3,0,12,17,14,10,11,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 31 ?_
  decide +kernel

theorem step157530 : Forces 17 181 18 [1,3,0,12,0,14,10,11,17,6,16,9,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x8506b0735635aa22394834518828c2),(139,p 0x2135ac1e294824418820c2),(139,p 0x35ad16294824418820c2)] ?_
  decide +kernel

theorem step157531 : Forces 17 181 18 [1,3,0,12,0,14,10,11,0,6,16,9,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step131939 : Forces 17 181 17 [1,3,0,12,0,14,10,11,0,6,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157528⟩, True.intro⟩, step157529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131940 : Forces 17 181 17 [1,3,0,12,0,14,10,11,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104400 : Forces 17 181 16 [1,3,0,12,0,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131936⟩, True.intro⟩, step131937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131938⟩, True.intro⟩, step131939⟩, True.intro⟩, step131940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84204 : Forces 17 181 15 [1,3,0,12,0,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104400
  decide +kernel

theorem step84205 : Forces 17 181 15 [1,3,0,12,0,0,10,11,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step84206 : Forces 17 181 15 [1,3,0,12,0,0,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(334,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step84207 : Forces 17 181 15 [1,3,0,12,0,0,10,11,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67934 : Forces 17 181 14 [1,3,0,12,0,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84202⟩, True.intro⟩, step84203⟩, step84204⟩, True.intro⟩, True.intro⟩, step84205⟩, True.intro⟩, step84206⟩, True.intro⟩, step84207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47828 : Forces 17 181 13 [1,3,0,12,0,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67934
  decide +kernel

theorem step84208 : Forces 17 181 15 [1,3,0,0,12,0,10,11,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step84209 : Forces 17 181 15 [1,3,14,0,12,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(789,p 0x2141ac3662d464b4a0524e44831468a41852082902),(264,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(526,p 0x6b5a5cb5a852523c63142108),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step84210 : Forces 17 181 15 [1,3,0,14,12,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131941 : Forces 17 181 17 [1,3,0,0,12,14,10,11,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157532 : Forces 17 181 18 [1,3,16,0,12,14,10,11,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157533 : Forces 17 181 18 [1,3,16,17,12,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step157534 : Forces 17 181 18 [1,3,16,0,12,14,10,11,17,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x10a0d61b316a18b48b5a068a41852082902),(526,p 0x6b5a64b5a82108)] ?_
  decide +kernel

theorem step157535 : Forces 17 181 18 [1,3,16,0,12,14,10,11,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step157536 : Forces 17 181 18 [1,3,16,0,12,14,10,11,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step131942 : Forces 17 181 17 [1,3,16,0,12,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157534⟩, True.intro⟩, step157535⟩, True.intro⟩, step157536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131943 : Forces 17 181 17 [1,3,0,16,12,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(270,p 0x8506b10a0b519312818938a4984a4a3c718838c2),(451,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(180,p 0x2141ac3662d464a4a0524e2c518828c2),(270,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step131944 : Forces 17 181 17 [1,3,0,0,12,14,10,11,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x42835884f5a862d2316816b39134618830c2),(416,p 0x2141ac3662d4316916b40f2c518828c2)] ?_
  decide +kernel

theorem step131945 : Forces 17 181 17 [1,3,0,0,12,14,10,11,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 10004 [(145,p 0x10a0d6106ac83546cc4a05a4e29261492913c718838c2),(290,p 0x10a0d6106ac835464c4a05a4e29261492913c718838c2),(145,p 0x10a0d6106ac835464c4a05a4e292614929134618830c2),(579,p 0x35ad1494891c318818c2)] ?_
  decide +kernel

theorem step131946 : Forces 17 181 17 [1,3,0,0,12,14,10,11,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104401 : Forces 17 181 16 [1,3,0,0,12,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131942⟩, step131943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131944⟩, True.intro⟩, step131945⟩, True.intro⟩, step131946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84211 : Forces 17 181 15 [1,3,0,0,12,14,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104401
  decide +kernel

theorem step84212 : Forces 17 181 15 [1,3,0,0,12,0,10,11,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0x2141ac4282d4356918b40c59ca94629134618830c2),(400,p 0x10a0d61b316a18b48b5a0a90628f2c518828c2),(444,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(14,p 0x84e6b0c98b50b5a488e628b24318818c2),(311,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step84213 : Forces 17 181 15 [1,3,0,0,12,0,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step84214 : Forces 17 181 15 [1,3,0,0,12,0,10,11,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step67935 : Forces 17 181 14 [1,3,0,0,12,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84209⟩, step84210⟩, True.intro⟩, step84211⟩, True.intro⟩, True.intro⟩, step84212⟩, True.intro⟩, step84213⟩, True.intro⟩, step84214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47829 : Forces 17 181 13 [1,3,0,0,12,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67935
  decide +kernel

theorem step84215 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step84216 : Forces 17 181 15 [1,3,14,0,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step131947 : Forces 17 181 17 [1,3,0,14,0,12,10,11,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131948 : Forces 17 181 17 [1,3,16,14,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step157537 : Forces 17 181 18 [1,3,0,14,16,12,10,11,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step157538 : Forces 17 181 18 [1,3,17,14,16,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step157539 : Forces 17 181 18 [1,3,0,14,16,12,10,11,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 28 ?_
  decide +kernel

theorem step157540 : Forces 17 181 18 [1,3,0,14,16,12,10,11,0,6,17,9,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x42835841ab20d519312818938b498524a3c718838c2),(334,p 0x2141ac20d58e6a8c98940b49c524c3c618830c2)] ?_
  decide +kernel

theorem step157541 : Forces 17 181 18 [1,3,0,14,16,12,10,11,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step131949 : Forces 17 181 17 [1,3,0,14,16,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157539⟩, True.intro⟩, step157540⟩, True.intro⟩, step157541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131950 : Forces 17 181 17 [1,3,0,14,0,12,10,11,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131951 : Forces 17 181 17 [1,3,0,14,0,12,10,11,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step131952 : Forces 17 181 17 [1,3,0,14,0,12,10,11,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step104402 : Forces 17 181 16 [1,3,0,14,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131948⟩, True.intro⟩, step131949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131950⟩, True.intro⟩, step131951⟩, True.intro⟩, step131952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84217 : Forces 17 181 15 [1,3,0,14,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104402
  decide +kernel

theorem step131953 : Forces 17 181 17 [1,3,0,0,14,12,10,11,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157542 : Forces 17 181 18 [1,3,16,0,14,12,10,11,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157543 : Forces 17 181 18 [1,3,16,17,14,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step157544 : Forces 17 181 18 [1,3,16,0,14,12,10,11,17,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x10a0d61b316a18b48b5a068a41852082902),(526,p 0x6b5a64b5a82108)] ?_
  decide +kernel

theorem step157545 : Forces 17 181 18 [1,3,16,0,14,12,10,11,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step157546 : Forces 17 181 18 [1,3,16,0,14,12,10,11,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step131954 : Forces 17 181 17 [1,3,16,0,14,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157544⟩, True.intro⟩, step157545⟩, True.intro⟩, step157546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131955 : Forces 17 181 17 [1,3,0,16,14,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131956 : Forces 17 181 17 [1,3,0,0,14,12,10,11,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131957 : Forces 17 181 17 [1,3,0,0,14,12,10,11,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step131958 : Forces 17 181 17 [1,3,0,0,14,12,10,11,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step104403 : Forces 17 181 16 [1,3,0,0,14,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131954⟩, step131955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131956⟩, True.intro⟩, step131957⟩, True.intro⟩, step131958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84218 : Forces 17 181 15 [1,3,0,0,14,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104403
  decide +kernel

theorem step84219 : Forces 17 181 15 [1,3,0,0,0,12,10,11,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step84220 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10005 [(155,p 0x2141ac20d5906a8d98940c49c5a4c4d134618830c2),(388,p 0x2141ac20d5906a8c98940b49c524c45134618830c2),(1085,p 0xd6b452523491c318818c2),(77,p 0xd6b452522c91c318818c2),(1241,p 0x2108)] ?_
  decide +kernel

theorem step84221 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step67936 : Forces 17 181 14 [1,3,0,0,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84216⟩, step84217⟩, step84218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84219⟩, True.intro⟩, step84220⟩, True.intro⟩, step84221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47830 : Forces 17 181 13 [1,3,0,0,0,12,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67936
  decide +kernel

theorem step47831 : Forces 17 181 13 [1,3,0,0,0,0,10,11,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x42835874d5a862d2316818b3954cf34518828c2),(218,p 0x2141ac3a6ad4316916b41544f2c518828c2),(217,p 0x2141ac3662d4316916b41344f2c518828c2),(652,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step47832 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step47833 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step25786 : Forces 17 181 12 [1,3,0,0,0,0,10,11,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47827⟩, step47828⟩, step47829⟩, step47830⟩, True.intro⟩, True.intro⟩, step47831⟩, True.intro⟩, step47832⟩, True.intro⟩, step47833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25787 : Forces 17 181 12 [1,3,0,0,0,0,10,0,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 10006 [(248,p 0x8506b10a0b50e5a4c9883975513c718838c2),(49,p 0x8506b0d9ab50c5a4b94839544f2c518828c2),(50,p 0x8506b0d9ab50c5a4b94839344f2c518828c2),(49,p 0x8506b0d98b50c5a4b94839344f2c518828c2),(149,p 0x8506b0d98b50c5a4a9483933cf2c518828c2),(346,p 0x8506b0c98b50c5a4a9483913cd2c418820c2),(396,p 0x2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step25788 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,6,11,9,0,8,5,2] [] Required := by
  refine priced 9999 [(236,p 0x8506b0835641aa36c9883974d13c718838c2),(315,p 0x8506b0835641aa32c98839545134618830c2),(158,p 0x1d35ac2e990838f34b24418820c2),(157,p 0xd6b4a90840f2c91c318818c2),(315,p 0xd6b4990840d2c91c318818c2),(315,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step25789 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step25790 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,6,0,9,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step25791 : Forces 17 181 12 [1,3,11,0,0,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step47834 : Forces 17 181 13 [1,3,0,11,0,0,0,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa6394834618830c2),(4,p 0x8506b109ab5192d282eaa2394834618830c2),(12,p 0x8506b0e9ab5192d282a9a2394834518828c2),(8,p 0x84d6b0c98b51729282689e294824418820c2),(4,p 0xd6b4c96b50a4a489e314a1c318818c2),(2,p 0x35ad16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step47835 : Forces 17 181 13 [1,3,12,11,0,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47836 : Forces 17 181 13 [1,3,0,11,12,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(405,p 0x42835884e5a8c989417548314418834618830c2),(271,p 0x4283586cc5a8c9694154c8314398834518828c2),(135,p 0x4283586cc5a8c96941544731431882c518828c2),(135,p 0x426b5864c5a8b94941344731431882c518828c2)] ?_
  decide +kernel

theorem step84222 : Forces 17 181 15 [1,3,0,11,0,12,0,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step84223 : Forces 17 181 15 [1,3,14,11,0,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x213dac3262d45ca4a0890730f18a40a51852882942),(476,p 0x426b5864c5a8a94941120e61a3148),(1429,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step84224 : Forces 17 181 15 [1,3,0,11,14,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131959 : Forces 17 181 17 [1,3,0,11,0,12,14,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131960 : Forces 17 181 17 [1,3,16,11,0,12,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(111,p 0x10a0d621396a326250292714931120a40c51862883142),(222,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(445,p 0x84e6b0c98b51529281e3148),(1111,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step131961 : Forces 17 181 17 [1,3,0,11,16,12,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c98940a49c524c34618830c2),(454,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step131962 : Forces 17 181 17 [1,3,0,11,0,12,14,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step131963 : Forces 17 181 17 [1,3,0,11,0,12,14,10,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(417,p 0xe9ad61529281a294824418820c2)] ?_
  decide +kernel

theorem step131964 : Forces 17 181 17 [1,3,0,11,0,12,14,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step104404 : Forces 17 181 16 [1,3,0,11,0,12,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131960⟩, True.intro⟩, step131961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131962⟩, True.intro⟩, step131963⟩, True.intro⟩, step131964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84225 : Forces 17 181 15 [1,3,0,11,0,12,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104404
  decide +kernel

theorem step84226 : Forces 17 181 15 [1,3,0,11,0,12,0,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(250,p 0x2141ac4272d4316918b41728e622394834618830c2),(417,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(250,p 0x109cd619316a16b49320e61a314824418820c2),(83,p 0x109ad619316a16b49120e61a314824418820c2),(833,p 0x39ce)] ?_
  decide +kernel

theorem step84227 : Forces 17 181 15 [1,3,0,11,0,12,0,10,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(104,p 0x84d6b0b94941120e61a294824418820c2),(104,p 0x74d6b0b94941120e61a294824418820c2),(105,p 0x74d6b0b9494111ce61a294824418820c2),(104,p 0xd6b4a9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step84228 : Forces 17 181 15 [1,3,0,11,0,12,0,10,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67937 : Forces 17 181 14 [1,3,0,11,0,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84223⟩, True.intro⟩, step84224⟩, True.intro⟩, step84225⟩, True.intro⟩, step84226⟩, True.intro⟩, step84227⟩, True.intro⟩, step84228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47837 : Forces 17 181 13 [1,3,0,11,0,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67937
  decide +kernel

theorem step84229 : Forces 17 181 15 [1,3,0,11,0,0,12,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step84230 : Forces 17 181 15 [1,3,14,11,0,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f35ac3262d45494a079a2948),(1,p 0x25291a294a)] ?_
  decide +kernel

theorem step84231 : Forces 17 181 15 [1,3,0,11,14,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131965 : Forces 17 181 17 [1,3,0,11,0,14,12,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131966 : Forces 17 181 17 [1,3,16,11,0,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(448,p 0x10a0d61b316a325a5029271293111ca40a51852882942),(149,p 0x8506b0d98b51929281493911ca40a51852882942),(299,p 0x84d6b0c98b51529281a2948),(1044,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step131967 : Forces 17 181 17 [1,3,0,11,16,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(296,p 0x42835884e5a8c98940b49c524c34618830c2),(532,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(119,p 0x2141ac3662d45ca4a0524e2c518828c2),(591,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step131968 : Forces 17 181 17 [1,3,0,11,0,14,12,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step131969 : Forces 17 181 17 [1,3,0,11,0,14,12,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step131970 : Forces 17 181 17 [1,3,0,11,0,14,12,10,0,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step104405 : Forces 17 181 16 [1,3,0,11,0,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131966⟩, True.intro⟩, step131967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131968⟩, True.intro⟩, step131969⟩, True.intro⟩, step131970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84232 : Forces 17 181 15 [1,3,0,11,0,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104405
  decide +kernel

theorem step84233 : Forces 17 181 15 [1,3,0,11,0,0,12,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step84234 : Forces 17 181 15 [1,3,0,11,0,0,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(334,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step84235 : Forces 17 181 15 [1,3,0,11,0,0,12,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step67938 : Forces 17 181 14 [1,3,0,11,0,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84230⟩, True.intro⟩, step84231⟩, step84232⟩, True.intro⟩, True.intro⟩, step84233⟩, True.intro⟩, step84234⟩, True.intro⟩, step84235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47838 : Forces 17 181 13 [1,3,0,11,0,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67938
  decide +kernel

theorem step47839 : Forces 17 181 13 [1,3,0,11,0,0,0,10,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(103,p 0x42835874d5a862d231682aaa2394834618830c2),(309,p 0x42835874d5a862d231682aaa2394834518828c2),(103,p 0x4283586cc5a862d231682aaa2394834518828c2),(413,p 0x4283586cc5a862d231682a99e31482c518828c2),(103,p 0x42835864c5a862d231682a99e31482c518828c2)] ?_
  decide +kernel

theorem step47840 : Forces 17 181 13 [1,3,0,11,0,0,0,10,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 10000 [(565,p 0x42835841ab1cd51931282eaa2414834618830c2),(113,p 0x109cd6192d282a89e31482c518828c2),(226,p 0x109ad61729282689e294824418820c2),(282,p 0x1ad6894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step47841 : Forces 17 181 13 [1,3,0,11,0,0,0,10,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa6394834618830c2),(4,p 0x109ab5192d282eaa2394834618830c2),(12,p 0xe9ab5192d282a9a2394834518828c2),(8,p 0xc98b51729282689e294824418820c2),(4,p 0xc96b50a4a489e314a1c318818c2),(2,p 0x16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step25792 : Forces 17 181 12 [1,3,0,11,0,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47835⟩, True.intro⟩, step47836⟩, step47837⟩, step47838⟩, True.intro⟩, step47839⟩, True.intro⟩, step47840⟩, True.intro⟩, step47841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47842 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step47843 : Forces 17 181 13 [1,3,12,0,11,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47844 : Forces 17 181 13 [1,3,0,12,11,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(405,p 0x42835884e5a8c989417548314418834618830c2),(271,p 0x4283586cc5a8c9694154c8314398834518828c2),(135,p 0x4283586cc5a8c96941544731431882c518828c2),(135,p 0x426b5864c5a8b94941344731431882c518828c2)] ?_
  decide +kernel

theorem step84236 : Forces 17 181 15 [1,3,0,0,11,12,0,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step131971 : Forces 17 181 17 [1,3,14,0,11,12,0,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step131972 : Forces 17 181 17 [1,3,14,16,11,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step177000 : Forces 17 181 20 [1,3,14,0,11,12,16,10,0,6,0,9,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step177001 : Forces 17 181 20 [1,3,14,19,11,12,16,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a8c96940a49c4a4c)] ?_
  decide +kernel

theorem step177841 : Forces 17 181 21 [1,3,14,0,11,12,16,10,19,6,0,9,0,8,5,2] [20] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step177842 : Forces 17 181 21 [1,3,14,20,11,12,16,10,19,6,0,9,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 45 ?_
  decide +kernel

theorem step177843 : Forces 17 181 21 [1,3,14,0,11,12,16,10,19,6,20,9,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step177844 : Forces 17 181 21 [1,3,14,0,11,12,16,10,19,6,0,9,20,8,5,2] [] Required := by
  refine collision 7 10 12 16 35 ?_
  decide +kernel

theorem step177002 : Forces 17 181 20 [1,3,14,0,11,12,16,10,19,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step177841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177843⟩, True.intro⟩, step177844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177003 : Forces 17 181 20 [1,3,14,0,11,12,16,10,0,6,19,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step177004 : Forces 17 181 20 [1,3,14,0,11,12,16,10,0,6,0,9,19,8,5,2] [] Required := by
  refine collision 5 7 11 13 28 ?_
  decide +kernel

theorem step172554 : Forces 17 181 19 [1,3,14,0,11,12,16,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step177000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177002⟩, True.intro⟩, step177003⟩, True.intro⟩, step177004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157547 : Forces 17 181 18 [1,3,14,0,11,12,16,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 0 3 ?_ step172554
  decide +kernel

theorem step131973 : Forces 17 181 17 [1,3,14,0,11,12,16,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 1 3 ?_ step157547
  decide +kernel

theorem step131974 : Forces 17 181 17 [1,3,14,0,11,12,0,10,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step131975 : Forces 17 181 17 [1,3,14,0,11,12,0,10,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step131976 : Forces 17 181 17 [1,3,14,0,11,12,0,10,0,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a0b94730939478c41862083102),(4,p 0x426ad464b4a0b94730839478c41862083102),(12,p 0x3a6ad464b4a0a92730839478c41852082902),(8,p 0x3262d45ca4a0990730739458841842082102),(4,p 0x64b5a852524473982108),(2,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step104406 : Forces 17 181 16 [1,3,14,0,11,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131972⟩, True.intro⟩, True.intro⟩, step131973⟩, True.intro⟩, step131974⟩, True.intro⟩, step131975⟩, True.intro⟩, step131976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84237 : Forces 17 181 15 [1,3,14,0,11,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104406
  decide +kernel

theorem step84238 : Forces 17 181 15 [1,3,0,14,11,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131977 : Forces 17 181 17 [1,3,0,0,11,12,14,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157548 : Forces 17 181 18 [1,3,16,0,11,12,14,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157549 : Forces 17 181 18 [1,3,16,17,11,12,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step157550 : Forces 17 181 18 [1,3,16,0,11,12,14,10,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step157551 : Forces 17 181 18 [1,3,16,0,11,12,14,10,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step157552 : Forces 17 181 18 [1,3,16,0,11,12,14,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step131978 : Forces 17 181 17 [1,3,16,0,11,12,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157550⟩, True.intro⟩, step157551⟩, True.intro⟩, step157552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131979 : Forces 17 181 17 [1,3,0,16,11,12,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131980 : Forces 17 181 17 [1,3,0,0,11,12,14,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step131981 : Forces 17 181 17 [1,3,0,0,11,12,14,10,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 10004 [(145,p 0x10a0d6106ac83546cc4a05a4e29261492913c718838c2),(290,p 0x10a0d6106ac835464c4a05a4e29261492913c718838c2),(145,p 0x10a0d6106ac835464c4a05a4e292614929134618830c2),(579,p 0x35ad1494891c318818c2)] ?_
  decide +kernel

theorem step131982 : Forces 17 181 17 [1,3,0,0,11,12,14,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step104407 : Forces 17 181 16 [1,3,0,0,11,12,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131978⟩, step131979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131980⟩, True.intro⟩, step131981⟩, True.intro⟩, step131982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84239 : Forces 17 181 15 [1,3,0,0,11,12,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104407
  decide +kernel

theorem step84240 : Forces 17 181 15 [1,3,0,0,11,12,0,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(296,p 0x2141ac4272d4316918b41728e612728f34618830c2),(148,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(445,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(74,p 0x6b5a64b5a888e73091c318818c2),(148,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step84241 : Forces 17 181 15 [1,3,0,0,11,12,0,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step84242 : Forces 17 181 15 [1,3,0,0,11,12,0,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step67939 : Forces 17 181 14 [1,3,0,0,11,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84237⟩, step84238⟩, True.intro⟩, True.intro⟩, step84239⟩, True.intro⟩, step84240⟩, True.intro⟩, step84241⟩, True.intro⟩, step84242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47845 : Forces 17 181 13 [1,3,0,0,11,12,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67939
  decide +kernel

theorem step84243 : Forces 17 181 15 [1,3,0,0,11,0,12,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step84244 : Forces 17 181 15 [1,3,14,0,11,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(789,p 0x2141ac3662d464b4a0524e44831468a41852082902),(264,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(526,p 0x6b5a5cb5a852523c63142108),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step84245 : Forces 17 181 15 [1,3,0,14,11,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131983 : Forces 17 181 17 [1,3,0,0,11,14,12,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157553 : Forces 17 181 18 [1,3,16,0,11,14,12,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157554 : Forces 17 181 18 [1,3,16,17,11,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step157555 : Forces 17 181 18 [1,3,16,0,11,14,12,10,17,6,0,9,0,8,5,2] [] Required := by
  refine priced 23 [(1,p 0x2141ac4272d4316918b40b59c88c41862083102),(1,p 0x10a0d61b316a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step157556 : Forces 17 181 18 [1,3,16,0,11,14,12,10,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step157557 : Forces 17 181 18 [1,3,16,0,11,14,12,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step131984 : Forces 17 181 17 [1,3,16,0,11,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157555⟩, True.intro⟩, step157556⟩, True.intro⟩, step157557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131985 : Forces 17 181 17 [1,3,0,16,11,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(270,p 0x8506b10a0b519312818938a4984a4a3c718838c2),(451,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(180,p 0x2141ac3662d464a4a0524e2c518828c2),(270,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step131986 : Forces 17 181 17 [1,3,0,0,11,14,12,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step131987 : Forces 17 181 17 [1,3,0,0,11,14,12,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step131988 : Forces 17 181 17 [1,3,0,0,11,14,12,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step104408 : Forces 17 181 16 [1,3,0,0,11,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131984⟩, step131985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131986⟩, True.intro⟩, step131987⟩, True.intro⟩, step131988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84246 : Forces 17 181 15 [1,3,0,0,11,14,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104408
  decide +kernel

theorem step84247 : Forces 17 181 15 [1,3,0,0,11,0,12,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0x2141ac4282d4356918b40c59ca94629134618830c2),(400,p 0x10a0d61b316a18b48b5a0a90628f2c518828c2),(444,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(14,p 0x84e6b0c98b50b5a488e628b24318818c2),(311,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step84248 : Forces 17 181 15 [1,3,0,0,11,0,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step84249 : Forces 17 181 15 [1,3,0,0,11,0,12,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step67940 : Forces 17 181 14 [1,3,0,0,11,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84244⟩, step84245⟩, True.intro⟩, step84246⟩, True.intro⟩, True.intro⟩, step84247⟩, True.intro⟩, step84248⟩, True.intro⟩, step84249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47846 : Forces 17 181 13 [1,3,0,0,11,0,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67940
  decide +kernel

theorem step47847 : Forces 17 181 13 [1,3,0,0,11,0,0,10,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x42835884e5a862d231682ea94629134618830c2),(1,p 0x4283586cc5a862d22d682aa90628d2c518828c2),(1,p 0x4283586cc5a862d22d682a88e628d2c518828c2),(1,p 0x1ad6972d6a1e68c62891c318818c2)] ?_
  decide +kernel

theorem step47848 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 10002 [(317,p 0x42835841ab20d519312832a92629134618830c2),(318,p 0x42835841ab1cd51931282ea90629134618830c2),(159,p 0x6b5a5494a088c630b1c318818c2),(158,p 0x1ad6894a488c630b1c318818c2),(159,p 0x1ad6894a478c63091c318818c2),(318,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step47849 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step25793 : Forces 17 181 12 [1,3,0,0,11,0,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47843⟩, step47844⟩, True.intro⟩, step47845⟩, step47846⟩, True.intro⟩, step47847⟩, True.intro⟩, step47848⟩, True.intro⟩, step47849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
