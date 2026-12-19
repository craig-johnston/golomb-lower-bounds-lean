import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16381 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step16382 : Forces 17 181 12 [1,3,11,0,0,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step33814 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step33815 : Forces 17 181 13 [1,3,12,11,0,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step33816 : Forces 17 181 13 [1,3,0,11,12,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10005 [(69,p 0x4283588505a8db2620e5ca31441883c718838c2),(14,p 0x42835874d5a8cae520e54931441883c618830c2),(690,p 0x42835874d5a8cae520e4c8314398834518828c2),(15,p 0x42835864c5a8cae520e4c8314398834518828c2),(129,p 0x42735864c5a8cae520e44731431882c518828c2),(192,p 0x35ad325ad455121071e318a1c318818c2)] ?_
  decide +kernel

theorem step74585 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step74586 : Forces 17 181 15 [1,3,14,11,0,12,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3662d4655290710830f18a40a51852882942),(1,p 0xd6b4c96b51544841c314a)] ?_
  decide +kernel

theorem step74587 : Forces 17 181 15 [1,3,0,11,14,12,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(100,p 0x2141ac4282d46d9310716830a4144a083c718838c2),(85,p 0x10a0d61d356a32b94838a418420a34618830c2),(600,p 0x10a0d61d356a32b948389418420a34518828c2),(85,p 0x10a0d61b316a32b948389418420a34518828c2),(157,p 0x64b5a8aa2420e24318818c2)] ?_
  decide +kernel

theorem step118391 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,5,0,9,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118392 : Forces 17 181 17 [1,3,16,11,0,12,10,14,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(132,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(131,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(132,p 0x10a0d61b316a325a5029271293111ca40c51852882942),(526,p 0x109cd619316a2e525025271e3148),(921,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step118393 : Forces 17 181 17 [1,3,0,11,16,12,10,14,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118394 : Forces 17 181 17 [1,3,0,11,0,12,10,14,16,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(192,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(449,p 0x4283586cc5a862d22d681e39482c518828c2),(385,p 0x2139ac3262d42d691e314824418820c2),(128,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step118395 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,5,16,9,0,7,6,2] [] Required := by
  refine priced 9999 [(238,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(357,p 0x10a0d6106ac7b5464c4a05a4e292622414834618830c2),(595,p 0x1ad68a4a4294a1c318818c2),(120,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step118396 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,5,0,9,16,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step93810 : Forces 17 181 16 [1,3,0,11,0,12,10,14,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step118391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118392⟩, True.intro⟩, step118393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118394⟩, True.intro⟩, step118395⟩, True.intro⟩, step118396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74588 : Forces 17 181 15 [1,3,0,11,0,12,10,14,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93810
  decide +kernel

theorem step74589 : Forces 17 181 15 [1,3,0,11,0,12,10,0,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 10003 [(128,p 0x2141ac4282d4396932620e2d062a41483c718838c2),(768,p 0x2141ac3662d431692e520e25061e39482c518828c2),(21,p 0x2141ac3662d431692a520e21061e31482c418820c2),(42,p 0x2139ac3262d431692a520e21061e314824418820c2),(22,p 0x2139ac3262d431692a4a0e21061e314824418820c2),(213,p 0xd6b4c96b508420294a1c318818c2)] ?_
  decide +kernel

theorem step74590 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10000 [(220,p 0x2141ac20d5906a8db2620e2d062a41483c718838c2),(318,p 0x2141ac20d5906a8cb25a0e29062241483c618830c2),(195,p 0x84e6b0baa420e21061a294824418820c2),(465,p 0x548420294a1c318818c2)] ?_
  decide +kernel

theorem step74591 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,5,0,9,14,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step58008 : Forces 17 181 14 [1,3,0,11,0,12,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74586⟩, True.intro⟩, step74587⟩, True.intro⟩, True.intro⟩, step74588⟩, step74589⟩, True.intro⟩, step74590⟩, True.intro⟩, step74591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33817 : Forces 17 181 13 [1,3,0,11,0,12,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58008
  decide +kernel

theorem step74592 : Forces 17 181 15 [1,3,0,11,0,0,10,12,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step74593 : Forces 17 181 15 [1,3,14,11,0,0,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(357,p 0x2141ac3662d45ca4a0524e44f18a40a51852882942),(179,p 0x426b5864c5a8b94940949c89e2948),(535,p 0x2135ac3262d45494a089a2948),(1608,p 0xe6b4c96b50a4a47962948),(1607,p 0x25291a294a)] ?_
  decide +kernel

theorem step74594 : Forces 17 181 15 [1,3,0,11,14,0,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step118397 : Forces 17 181 17 [1,3,0,11,0,14,10,12,0,5,0,9,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118398 : Forces 17 181 17 [1,3,16,11,0,14,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(132,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(131,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(132,p 0x10a0d61b316a325a5029271293111ca40c51852882942),(526,p 0x109cd619316a2e525025271e3148),(921,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step118399 : Forces 17 181 17 [1,3,0,11,16,14,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118400 : Forces 17 181 17 [1,3,0,11,0,14,10,12,16,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(192,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(449,p 0x4283586cc5a862d22d681e39482c518828c2),(385,p 0x2139ac3262d42d691e314824418820c2),(128,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step118401 : Forces 17 181 17 [1,3,0,11,0,14,10,12,0,5,16,9,0,7,6,2] [] Required := by
  refine priced 9999 [(238,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(357,p 0x10a0d6106ac7b5464c4a05a4e292622414834618830c2),(595,p 0x1ad68a4a4294a1c318818c2),(120,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step118402 : Forces 17 181 17 [1,3,0,11,0,14,10,12,0,5,0,9,16,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step93811 : Forces 17 181 16 [1,3,0,11,0,14,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step118397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118398⟩, True.intro⟩, step118399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118400⟩, True.intro⟩, step118401⟩, True.intro⟩, step118402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74595 : Forces 17 181 15 [1,3,0,11,0,14,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93811
  decide +kernel

theorem step74596 : Forces 17 181 15 [1,3,0,11,0,0,10,12,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac3a6ad4316916b40b59caa2394834518828c2),(1,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(1,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step74597 : Forces 17 181 15 [1,3,0,11,0,0,10,12,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10003 [(127,p 0x2141ac20d5906a8c98940c49caa241483c618830c2),(506,p 0x2141ac20d58f6a8c98940c49caa2414834618830c2),(253,p 0x6b5a5494a079a294824418820c2),(127,p 0x6b5a5494a0796294824418820c2)] ?_
  decide +kernel

theorem step74598 : Forces 17 181 15 [1,3,0,11,0,0,10,12,0,5,0,9,14,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step58009 : Forces 17 181 14 [1,3,0,11,0,0,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74593⟩, True.intro⟩, step74594⟩, step74595⟩, True.intro⟩, True.intro⟩, step74596⟩, True.intro⟩, step74597⟩, True.intro⟩, step74598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33818 : Forces 17 181 13 [1,3,0,11,0,0,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58009
  decide +kernel

theorem step33819 : Forces 17 181 13 [1,3,0,11,0,0,10,0,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 9993 [(169,p 0x4283588505a872d264c41cbaa41483c718838c2),(170,p 0x4283586cc5a862d25ca41c89e39482c518828c2),(169,p 0x427b5864c5a862d254a41c89e39482c518828c2),(170,p 0x427b5864c5a862d254a41c89e31482c418820c2),(169,p 0x42735864c5a862d254a41c89e31482c418820c2),(339,p 0x42735864c5a862d254941c89e314824418820c2),(170,p 0x318c)] ?_
  decide +kernel

theorem step33820 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,5,12,9,0,7,6,2] [] Required := by
  refine priced 10002 [(44,p 0x42835841ab20d51d64c41cbaa41483c718838c2),(441,p 0x42835841ab1cd51964b41caa2394834618830c2),(220,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(220,p 0x1cd6974c841c79a294824418820c2),(176,p 0x6b5a55121071e314a1c318818c2)] ?_
  decide +kernel

theorem step33821 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,5,0,9,12,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step16383 : Forces 17 181 12 [1,3,0,11,0,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step33814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33815⟩, True.intro⟩, step33816⟩, step33817⟩, True.intro⟩, step33818⟩, step33819⟩, True.intro⟩, step33820⟩, True.intro⟩, step33821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16384 : Forces 17 181 12 [1,3,0,0,11,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b10a0b51b64c41ca9462913c718838c2),(278,p 0x8506b0d98b5195ca41c890628d2c518828c2),(277,p 0x8506b0d98b51954a41c890628d2c518828c2),(278,p 0xd6b4b96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33822 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step33823 : Forces 17 181 13 [1,3,12,0,0,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step74599 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step74600 : Forces 17 181 15 [1,3,14,12,0,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(588,p 0x2141ac3662d4655290712830f1ca40a51852882942),(588,p 0x42735864c5a8aaa420e21061e2948),(1177,p 0xd6b4c96b51544841c314a)] ?_
  decide +kernel

theorem step74601 : Forces 17 181 15 [1,3,0,12,14,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(100,p 0x2141ac4282d46d9310716830a4144a083c718838c2),(85,p 0x10a0d61d356a32b94838a418420a34618830c2),(600,p 0x10a0d61d356a32b948389418420a34518828c2),(85,p 0x10a0d61b316a32b948389418420a34518828c2),(157,p 0x64b5a8aa2420e24318818c2)] ?_
  decide +kernel

theorem step74602 : Forces 17 181 15 [1,3,0,12,0,11,10,14,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9996 [(60,p 0x2141ac4282d464c4a0624e2d262a41483c718838c2),(240,p 0x2141ac4282d464c4a0624e29262641483c718838c2),(30,p 0x2141ac3a6ad464b4a0524e292622394834618830c2),(811,p 0x109cd619316a2e525025271e314824418820c2),(90,p 0xb96b50a4a4294a1c318818c2)] ?_
  decide +kernel

theorem step74603 : Forces 17 181 15 [1,3,0,12,0,11,10,0,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 10003 [(128,p 0x2141ac4282d4396932620e2d062a41483c718838c2),(768,p 0x2141ac3662d431692e520e25061e39482c518828c2),(21,p 0x2141ac3662d431692a520e21061e31482c418820c2),(42,p 0x2139ac3262d431692a520e21061e314824418820c2),(22,p 0x2139ac3262d431692a4a0e21061e314824418820c2),(213,p 0xd6b4c96b508420294a1c318818c2)] ?_
  decide +kernel

theorem step74604 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10000 [(220,p 0x2141ac20d5906a8db2620e2d062a41483c718838c2),(318,p 0x2141ac20d5906a8cb25a0e29062241483c618830c2),(195,p 0x84e6b0baa420e21061a294824418820c2),(465,p 0x548420294a1c318818c2)] ?_
  decide +kernel

theorem step74605 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step58010 : Forces 17 181 14 [1,3,0,12,0,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74600⟩, True.intro⟩, step74601⟩, True.intro⟩, True.intro⟩, step74602⟩, step74603⟩, True.intro⟩, step74604⟩, True.intro⟩, step74605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33824 : Forces 17 181 13 [1,3,0,12,0,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58010
  decide +kernel

theorem step33825 : Forces 17 181 13 [1,3,0,0,12,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10004 [(172,p 0x4283588505a8eb2620e2d061482913c718838c2),(173,p 0x4283588505a8cb25a0e29061482913c718838c2),(172,p 0x42835874d5a8caa520e250610828f34518828c2),(173,p 0x4283586cd5a8caa520e250610828f2c518828c2),(517,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step74606 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step74607 : Forces 17 181 15 [1,3,14,0,0,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x84e6b0c98b51529281e58841842082102),(1428,p 0x35ad2e5ad429291a2108),(1429,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step118403 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,5,0,9,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118404 : Forces 17 181 17 [1,3,16,14,0,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step118405 : Forces 17 181 17 [1,3,0,14,16,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118406 : Forces 17 181 17 [1,3,0,14,0,11,10,12,16,5,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step118407 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,5,16,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step118408 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,5,0,9,16,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step93812 : Forces 17 181 16 [1,3,0,14,0,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step118403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118404⟩, True.intro⟩, step118405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118406⟩, True.intro⟩, step118407⟩, True.intro⟩, step118408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74608 : Forces 17 181 15 [1,3,0,14,0,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93812
  decide +kernel

theorem step74609 : Forces 17 181 15 [1,3,0,0,14,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9997 [(174,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(244,p 0x2141ac4282d464c4a0624e29261492913c718838c2),(70,p 0x10a0d61b316a325a50292714930f2c518828c2),(313,p 0x8506b0c98b517292814938d2c418820c2),(906,p 0x18c6)] ?_
  decide +kernel

theorem step74610 : Forces 17 181 15 [1,3,0,0,0,11,10,12,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step74611 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8d98940c49c5a4c4d134618830c2),(1282,p 0xd6b44a522c91c318818c2),(1538,p 0x2108)] ?_
  decide +kernel

theorem step74612 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step58011 : Forces 17 181 14 [1,3,0,0,0,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74607⟩, step74608⟩, step74609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74610⟩, True.intro⟩, step74611⟩, True.intro⟩, step74612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33826 : Forces 17 181 13 [1,3,0,0,0,11,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58011
  decide +kernel

theorem step33827 : Forces 17 181 13 [1,3,0,0,0,11,10,0,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 10003 [(167,p 0x4283588505a872d264c41c5a0c5513c718838c2),(500,p 0x42835874d5a862d25ca41c520c44f34518828c2),(166,p 0x42735864c5a862d254941c420c3cd24418820c2),(500,p 0x1ad68b5ac42102c91c318818c2),(167,p 0x2108)] ?_
  decide +kernel

theorem step33828 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step33829 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step16385 : Forces 17 181 12 [1,3,0,0,0,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step33822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33823⟩, step33824⟩, step33825⟩, True.intro⟩, True.intro⟩, step33826⟩, step33827⟩, True.intro⟩, step33828⟩, True.intro⟩, step33829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33830 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step33831 : Forces 17 181 13 [1,3,12,0,0,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step74613 : Forces 17 181 15 [1,3,0,12,0,0,10,11,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step74614 : Forces 17 181 15 [1,3,14,12,0,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(357,p 0x2141ac3662d45ca4a0524e44f18a40a51852882942),(179,p 0x426b5864c5a8b94940949c89e2948),(535,p 0x2135ac3262d45494a089a2948),(1608,p 0xe6b4c96b50a4a47962948),(1607,p 0x25291a294a)] ?_
  decide +kernel

theorem step74615 : Forces 17 181 15 [1,3,0,12,14,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step118409 : Forces 17 181 17 [1,3,0,12,0,14,10,11,0,5,0,9,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118410 : Forces 17 181 17 [1,3,16,12,0,14,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(588,p 0x8506b0c98b517292814938f18a40a51852882942),(588,p 0x74d6b0c98b51529281a2948),(1177,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step118411 : Forces 17 181 17 [1,3,0,12,16,14,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118412 : Forces 17 181 17 [1,3,0,12,0,14,10,11,16,5,0,9,0,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118413 : Forces 17 181 17 [1,3,0,12,0,14,10,11,0,5,16,9,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step118414 : Forces 17 181 17 [1,3,0,12,0,14,10,11,0,5,0,9,16,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step93813 : Forces 17 181 16 [1,3,0,12,0,14,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step118409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118410⟩, True.intro⟩, step118411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118412⟩, True.intro⟩, step118413⟩, True.intro⟩, step118414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74616 : Forces 17 181 15 [1,3,0,12,0,14,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93813
  decide +kernel

theorem step74617 : Forces 17 181 15 [1,3,0,12,0,0,10,11,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac3a6ad4316916b40b59caa2394834518828c2),(1,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(1,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step74618 : Forces 17 181 15 [1,3,0,12,0,0,10,11,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10003 [(127,p 0x2141ac20d5906a8c98940c49caa241483c618830c2),(506,p 0x2141ac20d58f6a8c98940c49caa2414834618830c2),(253,p 0x6b5a5494a079a294824418820c2),(127,p 0x6b5a5494a0796294824418820c2)] ?_
  decide +kernel

theorem step74619 : Forces 17 181 15 [1,3,0,12,0,0,10,11,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step58012 : Forces 17 181 14 [1,3,0,12,0,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74614⟩, True.intro⟩, step74615⟩, step74616⟩, True.intro⟩, True.intro⟩, step74617⟩, True.intro⟩, step74618⟩, True.intro⟩, step74619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33832 : Forces 17 181 13 [1,3,0,12,0,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58012
  decide +kernel

theorem step74620 : Forces 17 181 15 [1,3,0,0,12,0,10,11,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step74621 : Forces 17 181 15 [1,3,14,0,12,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3662d464a4a0524e44831468a41852082902),(1,p 0x6b5a64b5a852523c63142108)] ?_
  decide +kernel

theorem step74622 : Forces 17 181 15 [1,3,0,14,12,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step74623 : Forces 17 181 15 [1,3,0,0,12,14,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9997 [(174,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(244,p 0x2141ac4282d464c4a0624e29261492913c718838c2),(70,p 0x10a0d61b316a325a50292714930f2c518828c2),(313,p 0x8506b0c98b517292814938d2c418820c2),(906,p 0x18c6)] ?_
  decide +kernel

theorem step74624 : Forces 17 181 15 [1,3,0,0,12,0,10,11,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(149,p 0x2141ac3a6ad4316918b40b59ca92628f34518828c2),(150,p 0x2141ac3a6ad4316918b40b59ca92628f2c518828c2),(149,p 0x10a0d61d356a18b48b5a0a90628f2c518828c2),(149,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(746,p 0x84d6b0c98b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step74625 : Forces 17 181 15 [1,3,0,0,12,0,10,11,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d58f6a8c98940c49ca92629134618830c2),(3,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step74626 : Forces 17 181 15 [1,3,0,0,12,0,10,11,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step58013 : Forces 17 181 14 [1,3,0,0,12,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74621⟩, step74622⟩, True.intro⟩, step74623⟩, True.intro⟩, True.intro⟩, step74624⟩, True.intro⟩, step74625⟩, True.intro⟩, step74626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33833 : Forces 17 181 13 [1,3,0,0,12,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58013
  decide +kernel

theorem step74627 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step74628 : Forces 17 181 15 [1,3,14,0,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x84e6b0c98b51529281e58841842082102),(1428,p 0x35ad2e5ad429291a2108),(1429,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step118415 : Forces 17 181 17 [1,3,0,14,0,12,10,11,0,5,0,9,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118416 : Forces 17 181 17 [1,3,16,14,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step118417 : Forces 17 181 17 [1,3,0,14,16,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118418 : Forces 17 181 17 [1,3,0,14,0,12,10,11,16,5,0,9,0,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118419 : Forces 17 181 17 [1,3,0,14,0,12,10,11,0,5,16,9,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step118420 : Forces 17 181 17 [1,3,0,14,0,12,10,11,0,5,0,9,16,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step93814 : Forces 17 181 16 [1,3,0,14,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step118415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118416⟩, True.intro⟩, step118417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118418⟩, True.intro⟩, step118419⟩, True.intro⟩, step118420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74629 : Forces 17 181 15 [1,3,0,14,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93814
  decide +kernel

theorem step74630 : Forces 17 181 15 [1,3,0,0,14,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9997 [(174,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(244,p 0x2141ac4282d464c4a0624e29261492913c718838c2),(70,p 0x10a0d61b316a325a50292714930f2c518828c2),(313,p 0x8506b0c98b517292814938d2c418820c2),(906,p 0x18c6)] ?_
  decide +kernel

theorem step74631 : Forces 17 181 15 [1,3,0,0,0,12,10,11,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step74632 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8d98940c49c5a4c4d134618830c2),(1282,p 0xd6b44a522c91c318818c2),(1538,p 0x2108)] ?_
  decide +kernel

theorem step74633 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step58014 : Forces 17 181 14 [1,3,0,0,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74628⟩, step74629⟩, step74630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74631⟩, True.intro⟩, step74632⟩, True.intro⟩, step74633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33834 : Forces 17 181 13 [1,3,0,0,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58014
  decide +kernel

theorem step33835 : Forces 17 181 13 [1,3,0,0,0,0,10,11,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 34 [(1,p 0x42835884d5a862d2316816b3954cf34618830c2),(1,p 0x2141ac3a6ad4316916b41344f34518828c2),(2,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step33836 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step33837 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step16386 : Forces 17 181 12 [1,3,0,0,0,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step33830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33831⟩, step33832⟩, step33833⟩, step33834⟩, True.intro⟩, True.intro⟩, step33835⟩, True.intro⟩, step33836⟩, True.intro⟩, step33837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16387 : Forces 17 181 12 [1,3,0,0,0,0,10,0,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 10003 [(286,p 0x8506b10a0b50e5a4c9883975513c718838c2),(143,p 0x8506b0d98b50c5a4b9483933cd2c518828c2),(142,p 0x8506b0d98b50c5a4a9483933cd2c518828c2),(143,p 0x8506b0c98b50c5a4a9483933cd2c518828c2),(143,p 0x8506b0c98b50c5a4a9483913cd2c418820c2),(143,p 0x2d6b10840d2c91c318818c2),(143,p 0x10840d2c91c318818c2)] ?_
  decide +kernel

theorem step16388 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 10007 [(556,p 0x8506b0835641aa32c98839545134618830c2),(555,p 0x35ad2a890838f2cb1c318818c2),(556,p 0xd6b4a90840f2c91c318818c2)] ?_
  decide +kernel

theorem step16389 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step6299 : Forces 17 181 11 [1,3,0,0,0,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step16381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16382⟩, step16383⟩, step16384⟩, step16385⟩, True.intro⟩, step16386⟩, step16387⟩, True.intro⟩, step16388⟩, True.intro⟩, step16389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
