import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24755 : Forces 17 181 12 [1,3,0,0,0,0,8,10,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51931281693954cf34618830c2),(4,p 0x10c309ab5192d2816939544f34618830c2),(12,p 0x10c2e9ab5192d2814939344f34518828c2),(8,p 0x10b6c98b51729281293913cb24418820c2),(4,p 0x1b6592d6a14948f3491c318818c2),(2,p 0x6d92d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step24756 : Forces 17 181 12 [1,3,11,0,0,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step45860 : Forces 17 181 13 [1,3,0,11,0,0,8,10,0,6,0,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49caa6394834618830c2),(4,p 0x86184d5a8c96940b49caa2394834618830c2),(12,p 0x86174d5a8c96940a49c9a2394834518828c2),(8,p 0x85b64c5a8b94940949c89e294824418820c2),(4,p 0x36cb25ad429291e314a1c318818c2),(2,p 0xdb25ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step45861 : Forces 17 181 13 [1,3,12,11,0,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step45862 : Forces 17 181 13 [1,3,0,11,12,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 51 [(1,p 0x430c272d464c4a05a4e54831441883c618830c2),(2,p 0x430ba6ad464b4a05a4e4c8314418834518828c2),(1,p 0x430b662d464b4a0524e44831439882c518828c2),(1,p 0x42eb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step45863 : Forces 17 181 13 [1,3,0,11,0,12,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(175,p 0x430c282d46cc4a0624e2d262a41483c718838c2),(176,p 0x430c27ad464c4a05a4e292622414834618830c2),(175,p 0x216d9316a2e525025271e314824418820c2),(527,p 0x216d9316a2a525025271e314824418820c2),(175,p 0x216d9316a2a525025271e294824418820c2)] ?_
  decide +kernel

theorem step45864 : Forces 17 181 13 [1,3,0,11,0,0,8,10,12,6,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step45865 : Forces 17 181 13 [1,3,0,11,0,0,8,10,0,6,12,0,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step66464 : Forces 17 181 14 [1,3,0,11,0,0,8,10,0,6,0,12,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step66465 : Forces 17 181 14 [1,3,13,11,0,0,8,10,0,6,0,12,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66466 : Forces 17 181 14 [1,3,0,11,13,0,8,10,0,6,0,12,0,9,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step66467 : Forces 17 181 14 [1,3,0,11,0,13,8,10,0,6,0,12,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141ac4282d464c4a0624e2d262641483c718838c2),(2,p 0x109cd619316a2e525025271e314824418820c2),(1,p 0x109ad619316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step66468 : Forces 17 181 14 [1,3,0,11,0,0,8,10,13,6,0,12,0,9,5,2] [] Required := by
  refine priced 10001 [(101,p 0x2141ac3a6ad4316918b40b59caa2414834518828c2),(202,p 0x2141ac3a6ad4316918b40b59caa2394834518828c2),(51,p 0x2141ac366ad4316918b40b59caa239482c518828c2),(101,p 0x10a0d61b356a18b48b5a0aa239482c518828c2),(202,p 0x10a0d61b356a18b48b5a09a239482c518828c2),(101,p 0x10a0d619316a18b48b5a09a239482c518828c2),(50,p 0x109cd619316a18b48b5a089e31482c518828c2),(404,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step66469 : Forces 17 181 14 [1,3,0,11,0,0,8,10,0,6,13,12,0,9,5,2] [] Required := by
  refine priced 10000 [(147,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(294,p 0x2141ac20d5906a8c98940c49caa241483c618830c2),(221,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(73,p 0x84d6b0b94940949c89a294824418820c2),(515,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step66470 : Forces 17 181 14 [1,3,0,11,0,0,8,10,0,6,0,12,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step45866 : Forces 17 181 13 [1,3,0,11,0,0,8,10,0,6,0,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step66464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66465⟩, True.intro⟩, step66466⟩, step66467⟩, True.intro⟩, True.intro⟩, step66468⟩, True.intro⟩, step66469⟩, True.intro⟩, step66470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45867 : Forces 17 181 13 [1,3,0,11,0,0,8,10,0,6,0,0,12,9,5,2] [] Required := by
  refine priced 10000 [(48,p 0x218505a8c98940b49caa6414834618830c2),(96,p 0x218505a8c96940b49caa2414834618830c2),(48,p 0x2184d5a8c96940b49caa2414834618830c2),(48,p 0x2174d5a8c96940a49c9a2414834518828c2),(337,p 0x2174d5a8c96940a49c9a2394834518828c2),(96,p 0x216cd5a8b96940a49c9a2394834518828c2),(481,p 0x1b64c5a8b94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step24757 : Forces 17 181 12 [1,3,0,11,0,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step45860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45861⟩, True.intro⟩, step45862⟩, step45863⟩, True.intro⟩, True.intro⟩, step45864⟩, True.intro⟩, step45865⟩, step45866⟩, step45867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45868 : Forces 17 181 13 [1,3,0,0,11,0,8,10,0,6,0,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49ca92628f34618830c2),(4,p 0x86184d5a8c96940b49ca90628f34618830c2),(12,p 0x86174d5a8c96940a49c990628f34518828c2),(8,p 0x85b64c5a8b94940949c88e628b24418820c2),(4,p 0xdb2c96b50a4a478c62891c318818c2),(2,p 0xdb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step45869 : Forces 17 181 13 [1,3,12,0,11,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step45870 : Forces 17 181 13 [1,3,0,12,11,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 51 [(1,p 0x430c272d464c4a05a4e54831441883c618830c2),(2,p 0x430ba6ad464b4a05a4e4c8314418834518828c2),(1,p 0x430b662d464b4a0524e44831439882c518828c2),(1,p 0x42eb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step45871 : Forces 17 181 13 [1,3,0,0,11,12,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10001 [(53,p 0x430c282d46cc4a0624e2d261492913c718838c2),(476,p 0x430c27ad464c4a05a4e29261492913c718838c2),(291,p 0x10b6c96b515292812938b1c318818c2),(27,p 0x85b64b5a8a92940b1c318818c2),(370,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step45872 : Forces 17 181 13 [1,3,0,0,11,0,8,10,12,6,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step45873 : Forces 17 181 13 [1,3,0,0,11,0,8,10,0,6,12,0,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step45874 : Forces 17 181 13 [1,3,0,0,11,0,8,10,0,6,0,12,0,9,5,2] [] Required := by
  refine priced 9996 [(123,p 0x4283588505a8d98940c49ca9462913c718838c2),(741,p 0x4283586cd5a8c96940a49c990628f2c518828c2),(494,p 0x35ad2e5ad425290e63091c318818c2)] ?_
  decide +kernel

theorem step45875 : Forces 17 181 13 [1,3,0,0,11,0,8,10,0,6,0,0,12,9,5,2] [] Required := by
  refine priced 10000 [(833,p 0x2174d5a8b96940a49c890628f2c518828c2),(417,p 0x1b64b5a8b94940949c88e628b1c318818c2),(417,p 0x32b96b50a4a478c628b1c318818c2)] ?_
  decide +kernel

theorem step24758 : Forces 17 181 12 [1,3,0,0,11,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step45868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45869⟩, step45870⟩, True.intro⟩, step45871⟩, True.intro⟩, True.intro⟩, step45872⟩, True.intro⟩, step45873⟩, step45874⟩, step45875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24759 : Forces 17 181 12 [1,3,0,0,0,11,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 9996 [(148,p 0x8618505a8d98940c49c5a4c5513c718838c2),(148,p 0x8618505a8c98940b49c5a4c5513c718838c2),(667,p 0x42eb262d45ca4a04a4e3cd24418820c2),(148,p 0x42eb262d454a4a04a4e3cb24418820c2),(222,p 0x6d95cb5a84a523491c318818c2)] ?_
  decide +kernel

theorem step24760 : Forces 17 181 12 [1,3,0,0,0,0,8,10,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 34 [(1,p 0x86184d5a862d2316816b3954cf34618830c2),(1,p 0x430ba6ad4316916b41344f34518828c2),(2,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step45876 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step45877 : Forces 17 181 13 [1,3,12,0,0,0,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step66471 : Forces 17 181 14 [1,3,0,12,0,0,8,10,0,6,11,0,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step66472 : Forces 17 181 14 [1,3,13,12,0,0,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66473 : Forces 17 181 14 [1,3,0,12,13,0,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10000 [(90,p 0x2185062c83146cc4a0624e5ca31449883c718838c2),(90,p 0x2185062c831464c4a0624e54931441883c718838c2),(325,p 0x2184d62c6b1464b4a0524e44831439882c518828c2),(126,p 0x217cd62c631464b4a0524e44831439882c518828c2),(324,p 0x217cd62c63145cb4a0524e44831439882c518828c2),(36,p 0x216cc62c63145cb4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step66474 : Forces 17 181 14 [1,3,0,12,0,13,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10005 [(208,p 0x2185062c831464c4a0624e2d262641483c718838c2),(209,p 0x2185062c831464c4a05a4e292622414834618830c2),(625,p 0x10b66316318a2e525025271e314824418820c2),(208,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step66475 : Forces 17 181 14 [1,3,0,12,0,0,8,10,13,6,11,0,0,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620aa6394834618830c2),(4,p 0x861418b1ac50c624aa2394834618830c2),(12,p 0x861398b1ac50c6249a2394834518828c2),(8,p 0x42d98c58c62889e294824418820c2),(4,p 0x6d9318b1e314a1c318818c2),(2,p 0x1b318c1a294a1c318818c2)] ?_
  decide +kernel

theorem step66476 : Forces 17 181 14 [1,3,0,12,0,0,8,10,0,6,11,13,0,9,5,2] [] Required := by
  refine priced 10000 [(147,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(294,p 0x2141ac20d5906a8c98940c49caa241483c618830c2),(221,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(73,p 0x84d6b0b94940949c89a294824418820c2),(515,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step66477 : Forces 17 181 14 [1,3,0,12,0,0,8,10,0,6,11,0,13,9,5,2] [] Required := by
  refine priced 9999 [(227,p 0x10a0c58e628c96940b49caa2414834618830c2),(455,p 0x109cc58d628c96940a49c9a2394834518828c2),(454,p 0xd98c58c628b94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step45878 : Forces 17 181 13 [1,3,0,12,0,0,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step66471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66472⟩, True.intro⟩, step66473⟩, step66474⟩, True.intro⟩, True.intro⟩, step66475⟩, True.intro⟩, True.intro⟩, step66476⟩, step66477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45879 : Forces 17 181 13 [1,3,0,0,12,0,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10000 [(247,p 0x430a0c590628d98940c49cb9462913c718838c2),(148,p 0x4309ac58d628c96940b49c990628f2c518828c2),(296,p 0x4309ac58d628b96940a49c890628f2c518828c2),(198,p 0x42d98c58c628b94940949c88e628b24418820c2),(370,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step45880 : Forces 17 181 13 [1,3,0,0,0,12,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10000 [(249,p 0x430a0c590628d98940c49c5a4c5513c718838c2),(187,p 0x430a0c590628c96940b49c524c4513c618830c2),(187,p 0x216cc62c63145ca4a04a4e3cd24418820c2),(312,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(280,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step45881 : Forces 17 181 13 [1,3,0,0,0,0,8,10,12,6,11,0,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step45882 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,6,11,12,0,9,5,2] [] Required := by
  refine priced 9997 [(526,p 0x42835841ab20d51b31281893974d13c618830c2),(1053,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step45883 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,6,11,0,12,9,5,2] [] Required := by
  refine priced 10005 [(417,p 0x21418b20c5192d281693954d12c518828c2),(625,p 0x1b318b18c51729281293913cb24418820c2),(833,p 0x318c12948d2c91c318818c2),(1042,p 0x6962108)] ?_
  decide +kernel

theorem step24761 : Forces 17 181 12 [1,3,0,0,0,0,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step45876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45877⟩, step45878⟩, step45879⟩, step45880⟩, True.intro⟩, True.intro⟩, step45881⟩, True.intro⟩, True.intro⟩, step45882⟩, step45883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45884 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step45885 : Forces 17 181 13 [1,3,12,0,0,0,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step66478 : Forces 17 181 14 [1,3,0,12,0,0,8,10,0,6,0,11,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step66479 : Forces 17 181 14 [1,3,13,12,0,0,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step66480 : Forces 17 181 14 [1,3,0,12,13,0,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step103516 : Forces 17 181 16 [1,3,0,12,0,13,8,10,0,6,0,11,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step103517 : Forces 17 181 16 [1,3,15,12,0,13,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step103518 : Forces 17 181 16 [1,3,0,12,15,13,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step103519 : Forces 17 181 16 [1,3,0,12,0,13,8,10,15,6,0,11,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step103520 : Forces 17 181 16 [1,3,0,12,0,13,8,10,0,6,15,11,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step103521 : Forces 17 181 16 [1,3,0,12,0,13,8,10,0,6,0,11,15,9,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step82539 : Forces 17 181 15 [1,3,0,12,0,13,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step103516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103517⟩, True.intro⟩, step103518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103519⟩, True.intro⟩, step103520⟩, True.intro⟩, step103521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66481 : Forces 17 181 14 [1,3,0,12,0,13,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step82539
  decide +kernel

theorem step66482 : Forces 17 181 14 [1,3,0,12,0,0,8,10,13,6,0,11,0,9,5,2] [] Required := by
  refine priced 10001 [(101,p 0x2141ac3a6ad4316918b40b59caa2414834518828c2),(202,p 0x2141ac3a6ad4316918b40b59caa2394834518828c2),(51,p 0x2141ac366ad4316918b40b59caa239482c518828c2),(101,p 0x10a0d61b356a18b48b5a0aa239482c518828c2),(202,p 0x10a0d61b356a18b48b5a09a239482c518828c2),(101,p 0x10a0d619316a18b48b5a09a239482c518828c2),(50,p 0x109cd619316a18b48b5a089e31482c518828c2),(404,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step66483 : Forces 17 181 14 [1,3,0,12,0,0,8,10,0,6,13,11,0,9,5,2] [] Required := by
  refine priced 10000 [(147,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(294,p 0x2141ac20d5906a8c98940c49caa241483c618830c2),(221,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(73,p 0x84d6b0b94940949c89a294824418820c2),(515,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step66484 : Forces 17 181 14 [1,3,0,12,0,0,8,10,0,6,0,11,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step45886 : Forces 17 181 13 [1,3,0,12,0,0,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step66478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66479⟩, True.intro⟩, step66480⟩, step66481⟩, True.intro⟩, True.intro⟩, step66482⟩, True.intro⟩, step66483⟩, True.intro⟩, step66484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45887 : Forces 17 181 13 [1,3,0,0,12,0,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 9996 [(123,p 0x4283588505a8d98940c49ca9462913c718838c2),(741,p 0x4283586cd5a8c96940a49c990628f2c518828c2),(494,p 0x35ad2e5ad425290e63091c318818c2)] ?_
  decide +kernel

theorem step45888 : Forces 17 181 13 [1,3,0,0,0,12,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 9996 [(360,p 0x4283588505a8c98940c49c5a4c5513c718838c2),(181,p 0x2139ac3262d45ca4a04a4e3cd24418820c2),(360,p 0x2139ac3262d454a4a04a4e3cb24418820c2),(180,p 0x2135ac3262d454a4a04a4e3cb24418820c2),(90,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step45889 : Forces 17 181 13 [1,3,0,0,0,0,8,10,12,6,0,11,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step45890 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step45891 : Forces 17 181 13 [1,3,0,0,0,0,8,10,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step24762 : Forces 17 181 12 [1,3,0,0,0,0,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step45884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45885⟩, step45886⟩, step45887⟩, step45888⟩, True.intro⟩, True.intro⟩, step45889⟩, True.intro⟩, step45890⟩, True.intro⟩, step45891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24763 : Forces 17 181 12 [1,3,0,0,0,0,8,10,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 9998 [(132,p 0x4309cb5192d281693954d12c518828c2),(657,p 0x42e9ab5172d2814939344f2c518828c2),(307,p 0x36c98b51729281293913cb24418820c2),(88,p 0x195cb5a8a9294113cb1c318818c2),(263,p 0x6572d6a12948f2c91c318818c2)] ?_
  decide +kernel

theorem step10138 : Forces 17 181 11 [1,3,0,0,0,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24756⟩, step24757⟩, step24758⟩, step24759⟩, True.intro⟩, True.intro⟩, step24760⟩, True.intro⟩, step24761⟩, step24762⟩, step24763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10139 : Forces 17 181 11 [1,3,0,0,0,0,8,0,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 8 10 13 16 16 ?_
  decide +kernel

theorem step10140 : Forces 17 181 11 [1,3,0,0,0,0,8,0,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 9 11 13 16 16 ?_
  decide +kernel

end Pure17L181
