import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47474 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47475 : Forces 17 181 13 [1,3,12,0,0,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step83620 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83621 : Forces 17 181 15 [1,3,14,12,0,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x2141ac366ad464b4a0524e4d118a40a51852882942),(500,p 0x2141ac3662d45ca4a0524e45118a40a51852882942),(167,p 0x1d35ac3262d45494a079a2948),(1000,p 0x35ad2e5ad429291e294a),(667,p 0x35ad2e5ad425291e294a)] ?_
  decide +kernel

theorem step83622 : Forces 17 181 15 [1,3,0,12,14,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131391 : Forces 17 181 17 [1,3,0,12,0,14,9,10,0,6,0,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131392 : Forces 17 181 17 [1,3,16,12,0,14,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step131393 : Forces 17 181 17 [1,3,0,12,16,14,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131394 : Forces 17 181 17 [1,3,0,12,0,14,9,10,16,6,0,11,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step131395 : Forces 17 181 17 [1,3,0,12,0,14,9,10,0,6,16,11,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step131396 : Forces 17 181 17 [1,3,0,12,0,14,9,10,0,6,0,11,16,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step104306 : Forces 17 181 16 [1,3,0,12,0,14,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step131391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131392⟩, True.intro⟩, step131393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131394⟩, True.intro⟩, step131395⟩, True.intro⟩, step131396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83623 : Forces 17 181 15 [1,3,0,12,0,14,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104306
  decide +kernel

theorem step83624 : Forces 17 181 15 [1,3,0,12,0,0,9,10,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step83625 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,6,14,11,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(334,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step83626 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,6,0,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67851 : Forces 17 181 14 [1,3,0,12,0,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step83620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83621⟩, True.intro⟩, step83622⟩, step83623⟩, True.intro⟩, True.intro⟩, step83624⟩, True.intro⟩, step83625⟩, True.intro⟩, step83626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47476 : Forces 17 181 13 [1,3,0,12,0,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67851
  decide +kernel

theorem step83627 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step83628 : Forces 17 181 15 [1,3,14,0,12,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(789,p 0x2141ac3662d464b4a0524e44831468a41852082902),(264,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(526,p 0x6b5a5cb5a852523c63142108),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step83629 : Forces 17 181 15 [1,3,0,14,12,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131397 : Forces 17 181 17 [1,3,0,0,12,14,9,10,0,6,0,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step131398 : Forces 17 181 17 [1,3,16,0,12,14,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step131399 : Forces 17 181 17 [1,3,0,16,12,14,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131400 : Forces 17 181 17 [1,3,0,0,12,14,9,10,16,6,0,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step131401 : Forces 17 181 17 [1,3,0,0,12,14,9,10,0,6,16,11,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step131402 : Forces 17 181 17 [1,3,0,0,12,14,9,10,0,6,0,11,16,8,5,2] [] Required := by
  refine collision 4 7 11 14 35 ?_
  decide +kernel

theorem step104307 : Forces 17 181 16 [1,3,0,0,12,14,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step131397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131398⟩, step131399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131400⟩, True.intro⟩, step131401⟩, True.intro⟩, step131402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83630 : Forces 17 181 15 [1,3,0,0,12,14,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104307
  decide +kernel

theorem step83631 : Forces 17 181 15 [1,3,0,0,12,0,9,10,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0x2141ac4282d4356918b40c59ca94629134618830c2),(400,p 0x10a0d61b316a18b48b5a0a90628f2c518828c2),(444,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(14,p 0x84e6b0c98b50b5a488e628b24318818c2),(311,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step83632 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,6,14,11,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step83633 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,6,0,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step67852 : Forces 17 181 14 [1,3,0,0,12,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step83627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83628⟩, step83629⟩, True.intro⟩, step83630⟩, True.intro⟩, True.intro⟩, step83631⟩, True.intro⟩, step83632⟩, True.intro⟩, step83633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47477 : Forces 17 181 13 [1,3,0,0,12,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67852
  decide +kernel

theorem step83634 : Forces 17 181 15 [1,3,0,0,0,12,9,10,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step83635 : Forces 17 181 15 [1,3,14,0,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step131403 : Forces 17 181 17 [1,3,0,14,0,12,9,10,0,6,0,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131404 : Forces 17 181 17 [1,3,16,14,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step131405 : Forces 17 181 17 [1,3,0,14,16,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131406 : Forces 17 181 17 [1,3,0,14,0,12,9,10,16,6,0,11,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step131407 : Forces 17 181 17 [1,3,0,14,0,12,9,10,0,6,16,11,0,8,5,2] [] Required := by
  refine priced 10003 [(325,p 0x10a0d6106ac83546cc4a0624e2d262a41483c718838c2),(163,p 0x10a0d6106ac7b5464c4a05a4e292622414834618830c2),(244,p 0x2139ac2e525025271e294824418820c2),(569,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131408 : Forces 17 181 17 [1,3,0,14,0,12,9,10,0,6,0,11,16,8,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step104308 : Forces 17 181 16 [1,3,0,14,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step131403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131404⟩, True.intro⟩, step131405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131406⟩, True.intro⟩, step131407⟩, True.intro⟩, step131408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83636 : Forces 17 181 15 [1,3,0,14,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104308
  decide +kernel

theorem step83637 : Forces 17 181 15 [1,3,0,0,14,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4282d464c4a0624e29261492913c718838c2),(1,p 0x8506b0c98b517292814938d2c418820c2),(1,p 0x1ad6972d6a1494891c318818c2)] ?_
  decide +kernel

theorem step83638 : Forces 17 181 15 [1,3,0,0,0,12,9,10,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step83639 : Forces 17 181 15 [1,3,0,0,0,12,9,10,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step83640 : Forces 17 181 15 [1,3,0,0,0,12,9,10,0,6,0,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67853 : Forces 17 181 14 [1,3,0,0,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step83634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83635⟩, step83636⟩, step83637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83638⟩, True.intro⟩, step83639⟩, True.intro⟩, step83640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47478 : Forces 17 181 13 [1,3,0,0,0,12,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67853
  decide +kernel

theorem step47479 : Forces 17 181 13 [1,3,0,0,0,0,9,10,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x42835874d5a862d2316818b3954cf34518828c2),(218,p 0x2141ac3a6ad4316916b41544f2c518828c2),(217,p 0x2141ac3662d4316916b41344f2c518828c2),(652,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step47480 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,6,12,11,0,8,5,2] [] Required := by
  refine priced 9997 [(526,p 0x42835841ab20d51b31281893974d13c618830c2),(1053,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47481 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step25671 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step47474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47475⟩, step47476⟩, step47477⟩, step47478⟩, True.intro⟩, True.intro⟩, step47479⟩, True.intro⟩, step47480⟩, True.intro⟩, step47481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25672 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,6,0,0,11,8,5,2] [] Required := by
  refine collision 6 8 12 14 19 ?_
  decide +kernel

theorem step25673 : Forces 17 181 12 [1,3,0,0,0,0,9,0,10,6,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4c9683954cf34618830c2),(4,p 0x10c309ab50c5a4b96839544f34618830c2),(12,p 0x10c2e9ab50c5a4b94839344f34518828c2),(8,p 0x10b6c98b50b5a4a9283913cb24418820c2),(4,p 0x6d964b5a8890838f3491c318818c2),(2,p 0x6d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step25674 : Forces 17 181 12 [1,3,11,0,0,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step25675 : Forces 17 181 12 [1,3,0,11,0,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10005 [(165,p 0x8618505a872d264c41cbaa41483c718838c2),(576,p 0x8616cc5a862d25ca41c99e39482c518828c2),(247,p 0x85b64c5a85ad254941c89e314824418820c2),(41,p 0x85b64c5a85ad254941c89e294824418820c2),(82,p 0x216d9316a16b48842079a294824418820c2),(41,p 0xcae5ad421081e294a1c318818c2)] ?_
  decide +kernel

theorem step47482 : Forces 17 181 13 [1,3,0,0,11,0,9,0,10,6,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step47483 : Forces 17 181 13 [1,3,12,0,11,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47484 : Forces 17 181 13 [1,3,0,12,11,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(192,p 0x430c27ad43569325a0e5ca31449883c718838c2),(193,p 0x430ba6ad431692e520e4c8314398834518828c2),(577,p 0x42fb662d431692e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step47485 : Forces 17 181 13 [1,3,0,0,11,12,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(381,p 0x430c282d43569325a0e29061482913c718838c2),(286,p 0x430b662d431692e520e250610828f2c518828c2),(47,p 0x8595cb5a8990838b1c318818c2),(48,p 0x7595cb5a8990838b1c318818c2),(143,p 0x7595cb5a899083891c318818c2),(47,p 0x1d6572d6a1084091c318818c2),(286,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step47486 : Forces 17 181 13 [1,3,0,0,11,0,9,12,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(101,p 0x430c272d4316918b40b59ca94628f34518828c2),(51,p 0x430ba6ad4316918b40b59ca92628f34518828c2),(101,p 0x430ba6ad4316918b40b59ca92628f2c518828c2),(25,p 0x430b662d4316918b40b59ca92628f2c518828c2),(50,p 0x430b662d4316918b40b59c990628f2c518828c2),(329,p 0x2185b316a18b48b5a0990628f2c518828c2),(656,p 0x10b6c98b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step47487 : Forces 17 181 13 [1,3,0,0,11,0,9,0,10,6,12,0,0,8,5,2] [] Required := by
  refine priced 10004 [(331,p 0x430a0c590628731264c41cb9462913c718838c2),(82,p 0x42f9ac58c62863125ca41c88e628f2c518828c2),(83,p 0x216cc62c631454941c78e628d2c418820c2),(578,p 0x216cc62c631454941c78e628b24418820c2),(83,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step47488 : Forces 17 181 13 [1,3,0,0,11,0,9,0,10,6,0,12,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x4283588505a872d264c41ca9462913c718838c2),(129,p 0x42835874d5a862d25ca41c990628f2c518828c2),(384,p 0x4283586cc5a862d25ca41c990628f2c518828c2),(513,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step47489 : Forces 17 181 13 [1,3,0,0,11,0,9,0,10,6,0,0,12,8,5,2] [] Required := by
  refine priced 10004 [(824,p 0x2174d5a862d25ca41c990628f34518828c2),(117,p 0x1b64b5a85ad254841c78e628b1c318818c2),(118,p 0x1964b5a85ad254841c78e628b1c318818c2),(117,p 0x195cb5a85ad254841c78c628b1c318818c2),(118,p 0xcae5ad444841c78c62891c318818c2),(118,p 0x325ad621080c63091c318818c2),(117,p 0x5ad6)] ?_
  decide +kernel

theorem step25676 : Forces 17 181 12 [1,3,0,0,11,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47483⟩, step47484⟩, True.intro⟩, step47485⟩, True.intro⟩, step47486⟩, True.intro⟩, True.intro⟩, step47487⟩, step47488⟩, step47489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25677 : Forces 17 181 12 [1,3,0,0,0,11,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 5002 [(145,p 0x8618505a872d264b41c5a0c5513c718838c2),(145,p 0x8616cc5a862d25ca41c520c3cf2c518828c2),(145,p 0x85d64c5a85ad254941c420c3cd24418820c2),(217,p 0x1b64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step25678 : Forces 17 181 12 [1,3,0,0,0,0,9,11,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 34 [(1,p 0x86184d5a862d2316816b3954cf34618830c2),(1,p 0x430ba6ad4316916b41344f34518828c2),(2,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step25679 : Forces 17 181 12 [1,3,0,0,0,0,9,0,10,6,11,0,0,8,5,2] [] Required := by
  refine priced 10004 [(287,p 0x861418b20c510624c9883975513c718838c2),(215,p 0x85d318b18c50c624b9483913cf2c518828c2),(358,p 0x42d98c58c628a9283913cb24418820c2),(215,p 0x42d98c58c628a90838f3cb24418820c2),(108,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step25680 : Forces 17 181 12 [1,3,0,0,0,0,9,0,10,6,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x8506b10a0b50e5a4c9883975513c718838c2),(222,p 0x8506b0d9ab50c5a4b94839344f2c518828c2),(75,p 0x8506b0d98b50c5a4b9483933cf2c518828c2),(148,p 0x8506b0d98b50c5a4a9483933cd2c518828c2),(222,p 0x8506b0c98b50c5a4a9483913cd2c418820c2),(222,p 0x2d6b10840f2c91c318818c2),(148,p 0x2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step25681 : Forces 17 181 12 [1,3,0,0,0,0,9,0,10,6,0,0,11,8,5,2] [] Required := by
  refine priced 10000 [(315,p 0x42e9ab50c5a4b94839344f34518828c2),(236,p 0x42e9ab50c5a4b9483933cf2c518828c2),(315,p 0x42d98b50b5a4a9283913cd24418820c2),(236,p 0x36c98b50b5a4a9283913cb24418820c2),(473,p 0x32b96b50b5a4990838f3cb1c318818c2)] ?_
  decide +kernel

theorem step10409 : Forces 17 181 11 [1,3,0,0,0,0,9,0,10,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25674⟩, step25675⟩, step25676⟩, step25677⟩, True.intro⟩, step25678⟩, True.intro⟩, True.intro⟩, step25679⟩, step25680⟩, step25681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
