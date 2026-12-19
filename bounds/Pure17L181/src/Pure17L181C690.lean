import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25304 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931281693954cf34618830c2),(4,p 0x218506b109ab5192d2816939544f34618830c2),(12,p 0x218506b0e9ab5192d2814939344f34518828c2),(8,p 0x2184d6b0c98b51729281293913cb24418820c2),(4,p 0x109ad6992d6a14948f3491c318818c2),(2,p 0x426b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step46672 : Forces 17 181 13 [1,3,11,0,0,0,9,10,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step46673 : Forces 17 181 13 [1,3,11,12,0,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step46674 : Forces 17 181 13 [1,3,11,0,12,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0x86141ac4282d46cc4a0624e54a31488e41872083902),(541,p 0x86141ac366ad464b4a0524e4c831478a41852082902)] ?_
  decide +kernel

theorem step67241 : Forces 17 181 14 [1,3,11,0,0,12,9,10,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step67242 : Forces 17 181 14 [1,3,11,13,0,12,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step67243 : Forces 17 181 14 [1,3,11,0,13,12,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10005 [(335,p 0x430a0d621416a366250312716930a49489041872083902),(48,p 0x430a0d61b356a325a50292714930949478c41852082902),(48,p 0x430a0d61b356a325a50292714930949468a41852082902),(47,p 0x218506b0d9ab5192d2814938a49868a41852082902),(288,p 0x218506b0d9ab517292814938949868a41852082902)] ?_
  decide +kernel

theorem step67244 : Forces 17 181 14 [1,3,11,0,0,12,9,10,13,6,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step67245 : Forces 17 181 14 [1,3,11,0,0,12,9,10,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67246 : Forces 17 181 14 [1,3,11,0,0,12,9,10,0,6,0,8,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step67247 : Forces 17 181 14 [1,3,11,0,0,12,9,10,0,6,0,8,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step46675 : Forces 17 181 13 [1,3,11,0,0,12,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step67241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67242⟩, step67243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67244⟩, True.intro⟩, step67245⟩, True.intro⟩, step67246⟩, step67247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46676 : Forces 17 181 13 [1,3,11,0,0,0,9,10,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x86141ac427ad435691ab40c59cbaa88e41872083902),(3,p 0x430a0d61d356a18b48b5a09a278c41852082902),(6,p 0x2184d6b0c98b50b5a489e58841842082102)] ?_
  decide +kernel

theorem step46677 : Forces 17 181 13 [1,3,11,0,0,0,9,10,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 10002 [(395,p 0x86141ac20d5906a8d98940c49cba688e41872083902),(131,p 0x86141ac1cd58d6a8c98940b49c9a278c41852082902),(132,p 0x86141ac1ad58d6a8c96940a49c89e58a41852082902),(526,p 0x109ad6894a46962108)] ?_
  decide +kernel

theorem step46678 : Forces 17 181 13 [1,3,11,0,0,0,9,10,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 10001 [(32,p 0x85073483988505a8f9a940d49ccaa88e41872083902),(772,p 0x850734839874d5a8c96940a49c9a278c41852082902),(64,p 0x85073483986cd5a8c96940a49c8a258841842082102),(64,p 0x85073483986cd5a8b94940a49c8a258841842082102),(65,p 0x85073483986cd5a8b94940a49c89e58841842082102)] ?_
  decide +kernel

theorem step46679 : Forces 17 181 13 [1,3,11,0,0,0,9,10,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step25305 : Forces 17 181 12 [1,3,11,0,0,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46673⟩, step46674⟩, step46675⟩, True.intro⟩, True.intro⟩, step46676⟩, True.intro⟩, step46677⟩, True.intro⟩, step46678⟩, step46679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25306 : Forces 17 181 12 [1,3,0,11,0,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x10c2835884e5a8c98940b49caa2414834618830c2),(222,p 0x10c2835874d5a8c96940a49caa2394834518828c2),(112,p 0x10c2835874d5a8c96940a49c9a2394834518828c2),(222,p 0x10c283586cd5a8c96940a49c9a239482c518828c2),(333,p 0x85d35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step25307 : Forces 17 181 12 [1,3,0,0,11,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(145,p 0x10c283588505a8d98940c49cb94629144818840c2),(109,p 0x10c283588505a8c98940c49ca9462913c718838c2),(36,p 0x10c283586cd5a8c96940a49c990628f2c518828c2),(471,p 0x10c283586cd5a8c96940a49c990628d2c518828c2),(36,p 0x10c283586cd5a8c96940a49c890628d2c518828c2),(36,p 0x10c283586cd5a8b94940a49c890628d2c518828c2),(544,p 0xe73818c6)] ?_
  decide +kernel

theorem step46680 : Forces 17 181 13 [1,3,0,0,0,11,9,10,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67248 : Forces 17 181 14 [1,3,12,0,0,11,9,10,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step67249 : Forces 17 181 14 [1,3,12,13,0,11,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step67250 : Forces 17 181 14 [1,3,12,0,13,11,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10005 [(335,p 0x430a0d621416a366250312716930a49489041872083902),(48,p 0x430a0d61b356a325a50292714930949478c41852082902),(48,p 0x430a0d61b356a325a50292714930949468a41852082902),(47,p 0x218506b0d9ab5192d2814938a49868a41852082902),(288,p 0x218506b0d9ab517292814938949868a41852082902)] ?_
  decide +kernel

theorem step67251 : Forces 17 181 14 [1,3,12,0,0,11,9,10,13,6,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step67252 : Forces 17 181 14 [1,3,12,0,0,11,9,10,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step67253 : Forces 17 181 14 [1,3,12,0,0,11,9,10,0,6,0,8,13,0,5,2] [] Required := by
  refine priced 9995 [(223,p 0x42839a41cc4282d46cd4a0624e2d262a89041872083902),(56,p 0x42839a41cc366ad464b4a0524e29262268a41852082902),(336,p 0x42839a41cc366ad45ca4a0524e25262268a41852082902),(223,p 0x2141cd20e61b356a2e525029272268a41842082102),(223,p 0x84f734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step67254 : Forces 17 181 14 [1,3,12,0,0,11,9,10,0,6,0,8,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step46681 : Forces 17 181 13 [1,3,12,0,0,11,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step67248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67249⟩, step67250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67251⟩, True.intro⟩, step67252⟩, True.intro⟩, step67253⟩, step67254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46682 : Forces 17 181 13 [1,3,0,12,0,11,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(120,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(603,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(40,p 0x4309cd61b316a2e525025271e314824418820c2),(40,p 0x4309ad619316a2e525025271e294824418820c2),(281,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step46683 : Forces 17 181 13 [1,3,0,0,12,11,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10007 [(383,p 0x86141ac4282d46cc4a0624e2d2614929144718838c2),(109,p 0x430a0d61b356a2e5250292714930d2c518828c2),(146,p 0x430a0d61b316a2e5250292714930d2c518828c2),(109,p 0x218506b0d98b517292812938d2c418820c2),(54,p 0x42d9ad60b5aca9294091c318818c2),(656,p 0xe73818c6)] ?_
  decide +kernel

theorem step46684 : Forces 17 181 13 [1,3,0,0,0,11,9,10,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step46685 : Forces 17 181 13 [1,3,0,0,0,11,9,10,0,6,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step46686 : Forces 17 181 13 [1,3,0,0,0,11,9,10,0,6,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step46687 : Forces 17 181 13 [1,3,0,0,0,11,9,10,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step25308 : Forces 17 181 12 [1,3,0,0,0,11,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46681⟩, step46682⟩, step46683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46684⟩, True.intro⟩, step46685⟩, True.intro⟩, step46686⟩, step46687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25309 : Forces 17 181 12 [1,3,0,0,0,0,9,10,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x10c2835884d5a862d2316816b3954cf34618830c2),(1,p 0x86141ac3a6ad4316916b41344f34518828c2),(2,p 0x4309ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step25310 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step25311 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step46688 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step46689 : Forces 17 181 13 [1,3,12,0,0,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step46690 : Forces 17 181 13 [1,3,0,12,0,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(230,p 0x42835884e5a8c98940b49caa2414834618830c2),(575,p 0x4283586cd5a8c96940a49c9a239482c518828c2),(229,p 0x1d35ac3262d454a4a089a294824418820c2),(115,p 0x1d35ac3262d45494a089a294824418820c2)] ?_
  decide +kernel

theorem step46691 : Forces 17 181 13 [1,3,0,0,12,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10000 [(270,p 0x4283588505a8d98940c49ca9462913c718838c2),(541,p 0x4283586cd5a8c96940a49c990628f2c518828c2)] ?_
  decide +kernel

theorem step67255 : Forces 17 181 14 [1,3,0,0,0,12,9,10,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67256 : Forces 17 181 14 [1,3,13,0,0,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step82883 : Forces 17 181 15 [1,3,0,13,0,12,9,10,0,6,0,8,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82884 : Forces 17 181 15 [1,3,14,13,0,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step82885 : Forces 17 181 15 [1,3,0,13,14,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82886 : Forces 17 181 15 [1,3,0,13,0,12,9,10,14,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82887 : Forces 17 181 15 [1,3,0,13,0,12,9,10,0,6,14,8,0,11,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(400,p 0x2139ac2e525025271e314824418820c2),(267,p 0xe9ad61525281a294824418820c2)] ?_
  decide +kernel

theorem step82888 : Forces 17 181 15 [1,3,0,13,0,12,9,10,0,6,0,8,14,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step67257 : Forces 17 181 14 [1,3,0,13,0,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step82883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82884⟩, True.intro⟩, step82885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82886⟩, True.intro⟩, step82887⟩, True.intro⟩, step82888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67258 : Forces 17 181 14 [1,3,0,0,13,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(382,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(205,p 0x10a0d61b316a2e5250292712930f2c518828c2),(59,p 0x10a0d619316a2e5250292712930d2c418820c2),(29,p 0x8506b0c98b515292814938d2c418820c2),(59,p 0x8506b0c98b515292814938d24418820c2),(485,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step67259 : Forces 17 181 14 [1,3,0,0,0,12,9,10,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step67260 : Forces 17 181 14 [1,3,0,0,0,12,9,10,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67261 : Forces 17 181 14 [1,3,0,0,0,12,9,10,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step46692 : Forces 17 181 13 [1,3,0,0,0,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step67255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67256⟩, step67257⟩, step67258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67259⟩, True.intro⟩, step67260⟩, True.intro⟩, step67261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46693 : Forces 17 181 13 [1,3,0,0,0,0,9,10,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step46694 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step46695 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step25312 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step46688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46689⟩, step46690⟩, step46691⟩, step46692⟩, True.intro⟩, True.intro⟩, step46693⟩, True.intro⟩, step46694⟩, True.intro⟩, step46695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10308 : Forces 17 181 11 [1,3,0,0,0,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25305⟩, step25306⟩, step25307⟩, step25308⟩, True.intro⟩, True.intro⟩, step25309⟩, True.intro⟩, step25310⟩, True.intro⟩, step25311⟩, step25312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10309 : Forces 17 181 11 [1,3,0,0,0,0,9,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(185,p 0x218506b10a0b50e5a4c9883975513c718838c2),(10,p 0x218506b0d9ab50c5a4c96839544f3c618830c2),(268,p 0x218506b0d9ab50c5a4b94839544f2c518828c2),(298,p 0x218506b0d9ab50c5a4b9483933cf2c518828c2),(72,p 0x218506b0d98b50c5a4a9483913cd2c518828c2),(258,p 0x426b5a2d6b10840f2c91c318818c2),(144,p 0x839c2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10310 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 10001 [(36,p 0x218506b0835641aa42d9883974d144718838c2),(223,p 0x218506b0835641aa36c9883974d144718838c2),(36,p 0x218506b0835641aa36c9883974d13c718838c2),(52,p 0x218506b0835641aa36c98839544f34518828c2),(295,p 0x218506b0735635aa32b94839344f34518828c2),(98,p 0x85d35ac2e990838f2cb24418820c2),(300,p 0x2135ad2a890838d2c91c318818c2),(119,p 0x84d6b4990840d2c91c318818c2)] ?_
  decide +kernel

theorem step10311 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 10005 [(75,p 0x2141cd20e621416a36d9883975513c718838c2),(697,p 0x2141cd20e61d356a32b94839344f34518828c2),(50,p 0x2141cd20e61b356a32b94839344b24418820c2),(12,p 0x2141cd20e61b356a2ea94839344b24418820c2),(50,p 0x2141cd20e61b356a2ea9483933cb24418820c2),(38,p 0x2141cd20e61b356a2ea9283913cb24418820c2),(62,p 0x2141cd20e61b316a2aa9283913cb24418820c2),(299,p 0x631818c6)] ?_
  decide +kernel

theorem step25313 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step25314 : Forces 17 181 12 [1,3,11,0,0,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step46696 : Forces 17 181 13 [1,3,0,11,0,0,9,0,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step46697 : Forces 17 181 13 [1,3,12,11,0,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step46698 : Forces 17 181 13 [1,3,0,11,12,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(114,p 0x4283588505a8db2620e5ca31441883c718838c2),(418,p 0x42835874d5a8cae520e4c8314398834518828c2),(343,p 0x4283586cc5a8cae520e448314398834518828c2),(76,p 0x426b5864c5a8cae520e44731431882c518828c2)] ?_
  decide +kernel

theorem step67262 : Forces 17 181 14 [1,3,0,11,0,12,9,0,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67263 : Forces 17 181 14 [1,3,13,11,0,12,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step67264 : Forces 17 181 14 [1,3,0,11,13,12,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10005 [(74,p 0x2141ac427ad46d9310716830a4144a083c718838c2),(712,p 0x10a0d61d356a32b948389418420a34518828c2),(99,p 0x109ed619316a32a948389418420a2c518828c2),(294,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step82889 : Forces 17 181 15 [1,3,0,11,0,12,9,13,0,6,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82890 : Forces 17 181 15 [1,3,14,11,0,12,9,13,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82891 : Forces 17 181 15 [1,3,0,11,14,12,9,13,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82892 : Forces 17 181 15 [1,3,0,11,0,12,9,13,14,6,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82893 : Forces 17 181 15 [1,3,0,11,0,12,9,13,0,6,14,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step82894 : Forces 17 181 15 [1,3,0,11,0,12,9,13,0,6,0,8,14,10,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step67265 : Forces 17 181 14 [1,3,0,11,0,12,9,13,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step82889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82890⟩, True.intro⟩, step82891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82892⟩, True.intro⟩, step82893⟩, True.intro⟩, step82894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67266 : Forces 17 181 14 [1,3,0,11,0,12,9,0,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 10005 [(152,p 0x2141ac4282d4356932620e2d062a41483c718838c2),(151,p 0x2141ac366ad431692e520e29061e39482c518828c2),(455,p 0x2141ac366ad431692e520e25061e39482c518828c2),(151,p 0x2141ac3662d431692e520e25061e39482c518828c2),(303,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step67267 : Forces 17 181 14 [1,3,0,11,0,12,9,0,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67268 : Forces 17 181 14 [1,3,0,11,0,12,9,0,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step46699 : Forces 17 181 13 [1,3,0,11,0,12,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step67262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67263⟩, True.intro⟩, step67264⟩, True.intro⟩, True.intro⟩, step67265⟩, step67266⟩, True.intro⟩, step67267⟩, True.intro⟩, step67268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67269 : Forces 17 181 14 [1,3,0,11,0,0,9,12,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67270 : Forces 17 181 14 [1,3,13,11,0,0,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step67271 : Forces 17 181 14 [1,3,0,11,13,0,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step82895 : Forces 17 181 15 [1,3,0,11,0,13,9,12,0,6,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82896 : Forces 17 181 15 [1,3,14,11,0,13,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82897 : Forces 17 181 15 [1,3,0,11,14,13,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82898 : Forces 17 181 15 [1,3,0,11,0,13,9,12,14,6,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82899 : Forces 17 181 15 [1,3,0,11,0,13,9,12,0,6,14,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step82900 : Forces 17 181 15 [1,3,0,11,0,13,9,12,0,6,0,8,14,10,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step67272 : Forces 17 181 14 [1,3,0,11,0,13,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step82895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82896⟩, True.intro⟩, step82897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82898⟩, True.intro⟩, step82899⟩, True.intro⟩, step82900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67273 : Forces 17 181 14 [1,3,0,11,0,0,9,12,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 10001 [(101,p 0x2141ac3a6ad4316918b40b59caa2414834518828c2),(202,p 0x2141ac3a6ad4316918b40b59caa2394834518828c2),(51,p 0x2141ac366ad4316918b40b59caa239482c518828c2),(101,p 0x10a0d61b356a18b48b5a0aa239482c518828c2),(202,p 0x10a0d61b356a18b48b5a09a239482c518828c2),(101,p 0x10a0d619316a18b48b5a09a239482c518828c2),(50,p 0x109cd619316a18b48b5a089e31482c518828c2),(404,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step67274 : Forces 17 181 14 [1,3,0,11,0,0,9,12,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step67275 : Forces 17 181 14 [1,3,0,11,0,0,9,12,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step46700 : Forces 17 181 13 [1,3,0,11,0,0,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step67269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67270⟩, True.intro⟩, step67271⟩, step67272⟩, True.intro⟩, True.intro⟩, step67273⟩, True.intro⟩, step67274⟩, True.intro⟩, step67275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46701 : Forces 17 181 13 [1,3,0,11,0,0,9,0,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 9996 [(95,p 0x42835884f5a86ad264c41cbaa49483c718838c2),(95,p 0x4283586cd5a862d25ca41caa239482c518828c2),(667,p 0x4283586cd5a862d25ca41c99e39482c518828c2),(95,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(143,p 0x325ad421081e294a1c318818c2),(143,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step46702 : Forces 17 181 13 [1,3,0,11,0,0,9,0,0,6,12,8,0,10,5,2] [] Required := by
  refine priced 10007 [(354,p 0x42835841ab20d51b64c41cba641483c718838c2),(151,p 0x42835841ab1cd51964b41c9a2394834518828c2),(51,p 0x42835839ab1ad5195cb41c99e39482c518828c2),(50,p 0x42835835ab1ad5195cb41c99e39482c518828c2),(51,p 0x42835835ab1ad5195ca41c89e39482c518828c2),(303,p 0x1ad69544841c796294824418820c2)] ?_
  decide +kernel

theorem step46703 : Forces 17 181 13 [1,3,0,11,0,0,9,0,0,6,0,8,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step25315 : Forces 17 181 12 [1,3,0,11,0,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step46696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46697⟩, True.intro⟩, step46698⟩, step46699⟩, True.intro⟩, step46700⟩, step46701⟩, True.intro⟩, step46702⟩, True.intro⟩, step46703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25316 : Forces 17 181 12 [1,3,0,0,11,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9996 [(175,p 0x8506b10a0b51b64c41ca9462913c718838c2),(351,p 0x8506b0d9ab5195ca41c990628f2c518828c2),(351,p 0x8506b0d98b51954a41c890628d2c518828c2),(351,p 0xd6b4c96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step46704 : Forces 17 181 13 [1,3,0,0,0,11,9,0,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step46705 : Forces 17 181 13 [1,3,12,0,0,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step67276 : Forces 17 181 14 [1,3,0,12,0,11,9,0,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67277 : Forces 17 181 14 [1,3,13,12,0,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step67278 : Forces 17 181 14 [1,3,0,12,13,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10005 [(74,p 0x2141ac427ad46d9310716830a4144a083c718838c2),(712,p 0x10a0d61d356a32b948389418420a34518828c2),(99,p 0x109ed619316a32a948389418420a2c518828c2),(294,p 0x6b5a64b5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step82901 : Forces 17 181 15 [1,3,0,12,0,11,9,13,0,6,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82902 : Forces 17 181 15 [1,3,14,12,0,11,9,13,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82903 : Forces 17 181 15 [1,3,0,12,14,11,9,13,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82904 : Forces 17 181 15 [1,3,0,12,0,11,9,13,14,6,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step82905 : Forces 17 181 15 [1,3,0,12,0,11,9,13,0,6,14,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step82906 : Forces 17 181 15 [1,3,0,12,0,11,9,13,0,6,0,8,14,10,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step67279 : Forces 17 181 14 [1,3,0,12,0,11,9,13,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step82901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82902⟩, True.intro⟩, step82903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82904⟩, True.intro⟩, step82905⟩, True.intro⟩, step82906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82907 : Forces 17 181 15 [1,3,0,12,0,11,9,0,13,6,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step82908 : Forces 17 181 15 [1,3,14,12,0,11,9,0,13,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82909 : Forces 17 181 15 [1,3,0,12,14,11,9,0,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 51 [(1,p 0x10a0d621416a1cb499310716830a41442083c718838c2),(3,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step82910 : Forces 17 181 15 [1,3,0,12,0,11,9,14,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82911 : Forces 17 181 15 [1,3,0,12,0,11,9,0,13,6,14,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82912 : Forces 17 181 15 [1,3,0,12,0,11,9,0,13,6,0,8,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step67280 : Forces 17 181 14 [1,3,0,12,0,11,9,0,13,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step82907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82908⟩, True.intro⟩, step82909⟩, True.intro⟩, True.intro⟩, step82910⟩, True.intro⟩, True.intro⟩, step82911⟩, True.intro⟩, step82912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67281 : Forces 17 181 14 [1,3,0,12,0,11,9,0,0,6,13,8,0,10,5,2] [] Required := by
  refine priced 10002 [(510,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(117,p 0x84e6b0baa420e21061a294824418820c2),(98,p 0x3a6b585d321071a294824418820c2),(79,p 0xe9ad61544841c294a24418820c2),(98,p 0x1ad69544841c294a24418820c2)] ?_
  decide +kernel

theorem step67282 : Forces 17 181 14 [1,3,0,12,0,11,9,0,0,6,0,8,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step46706 : Forces 17 181 13 [1,3,0,12,0,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step67276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67277⟩, True.intro⟩, step67278⟩, True.intro⟩, True.intro⟩, step67279⟩, step67280⟩, True.intro⟩, step67281⟩, True.intro⟩, step67282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46707 : Forces 17 181 13 [1,3,0,0,12,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9996 [(43,p 0x4283588505a8db2620e2d061482913c718838c2),(384,p 0x4283588505a8db25a0e29061482913c718838c2),(171,p 0x42835874d5a8cae520e290612828f34618830c2),(342,p 0x366b582d6b2a89083891c318818c2),(171,p 0x1ad68b5aca9084091c318818c2)] ?_
  decide +kernel

theorem step67283 : Forces 17 181 14 [1,3,0,0,0,11,9,12,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67284 : Forces 17 181 14 [1,3,13,0,0,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step82913 : Forces 17 181 15 [1,3,0,13,0,11,9,12,0,6,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82914 : Forces 17 181 15 [1,3,14,13,0,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82915 : Forces 17 181 15 [1,3,0,13,14,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82916 : Forces 17 181 15 [1,3,0,13,0,11,9,12,14,6,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step82917 : Forces 17 181 15 [1,3,0,13,0,11,9,12,0,6,14,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82918 : Forces 17 181 15 [1,3,0,13,0,11,9,12,0,6,0,8,14,10,5,2] [] Required := by
  refine collision 5 8 11 14 32 ?_
  decide +kernel

theorem step67285 : Forces 17 181 14 [1,3,0,13,0,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step82913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82914⟩, True.intro⟩, step82915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82916⟩, True.intro⟩, step82917⟩, True.intro⟩, step82918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67286 : Forces 17 181 14 [1,3,0,0,13,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(444,p 0x2141ac4282d46cc4a05a4e29261492913c718838c2),(223,p 0x10a0d61b316a325250292712930d2c518828c2),(444,p 0x6b5a2d6b1494891c318818c2)] ?_
  decide +kernel

theorem step67287 : Forces 17 181 14 [1,3,0,0,0,11,9,12,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step67288 : Forces 17 181 14 [1,3,0,0,0,11,9,12,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step67289 : Forces 17 181 14 [1,3,0,0,0,11,9,12,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step46708 : Forces 17 181 13 [1,3,0,0,0,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step67283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67284⟩, step67285⟩, step67286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67287⟩, True.intro⟩, step67288⟩, True.intro⟩, step67289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46709 : Forces 17 181 13 [1,3,0,0,0,11,9,0,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(247,p 0x4283588505a872d264c41c5a0c5513c718838c2),(123,p 0x4283586cd5a862d25ca41c520c44f2c518828c2),(288,p 0x4283586cc5a862d254a41c4a0c3cf2c518828c2),(206,p 0x42835864c5a862d254a41c420c3cd24418820c2),(83,p 0x1ad68b5ac42102c91c318818c2),(370,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step46710 : Forces 17 181 13 [1,3,0,0,0,11,9,0,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step46711 : Forces 17 181 13 [1,3,0,0,0,11,9,0,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step25317 : Forces 17 181 12 [1,3,0,0,0,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step46704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46705⟩, step46706⟩, step46707⟩, True.intro⟩, True.intro⟩, step46708⟩, step46709⟩, True.intro⟩, step46710⟩, True.intro⟩, step46711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46712 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step46713 : Forces 17 181 13 [1,3,12,0,0,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step67290 : Forces 17 181 14 [1,3,0,12,0,0,9,11,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67291 : Forces 17 181 14 [1,3,13,12,0,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step67292 : Forces 17 181 14 [1,3,0,12,13,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step82919 : Forces 17 181 15 [1,3,0,12,0,13,9,11,0,6,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82920 : Forces 17 181 15 [1,3,14,12,0,13,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82921 : Forces 17 181 15 [1,3,0,12,14,13,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82922 : Forces 17 181 15 [1,3,0,12,0,13,9,11,14,6,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step82923 : Forces 17 181 15 [1,3,0,12,0,13,9,11,0,6,14,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step82924 : Forces 17 181 15 [1,3,0,12,0,13,9,11,0,6,0,8,14,10,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step67293 : Forces 17 181 14 [1,3,0,12,0,13,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step82919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82920⟩, True.intro⟩, step82921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82922⟩, True.intro⟩, step82923⟩, True.intro⟩, step82924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67294 : Forces 17 181 14 [1,3,0,12,0,0,9,11,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 10001 [(101,p 0x2141ac3a6ad4316918b40b59caa2414834518828c2),(202,p 0x2141ac3a6ad4316918b40b59caa2394834518828c2),(51,p 0x2141ac366ad4316918b40b59caa239482c518828c2),(101,p 0x10a0d61b356a18b48b5a0aa239482c518828c2),(202,p 0x10a0d61b356a18b48b5a09a239482c518828c2),(101,p 0x10a0d619316a18b48b5a09a239482c518828c2),(50,p 0x109cd619316a18b48b5a089e31482c518828c2),(404,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step67295 : Forces 17 181 14 [1,3,0,12,0,0,9,11,0,6,13,8,0,10,5,2] [] Required := by
  refine priced 10000 [(147,p 0x2141ac20d5906a8d98940c49cba641483c718838c2),(294,p 0x2141ac20d5906a8c98940c49caa241483c618830c2),(221,p 0x2141ac1cd58d6a8c96940b49c9a239482c518828c2),(73,p 0x84d6b0b94940949c89a294824418820c2),(515,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step67296 : Forces 17 181 14 [1,3,0,12,0,0,9,11,0,6,0,8,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step46714 : Forces 17 181 13 [1,3,0,12,0,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step67290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67291⟩, True.intro⟩, step67292⟩, step67293⟩, True.intro⟩, True.intro⟩, step67294⟩, True.intro⟩, step67295⟩, True.intro⟩, step67296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67297 : Forces 17 181 14 [1,3,0,0,12,0,9,11,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step67298 : Forces 17 181 14 [1,3,13,0,12,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step67299 : Forces 17 181 14 [1,3,0,13,12,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step67300 : Forces 17 181 14 [1,3,0,0,12,13,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(385,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(384,p 0x10a0d61b316a325250292712930d2c518828c2)] ?_
  decide +kernel

theorem step67301 : Forces 17 181 14 [1,3,0,0,12,0,9,11,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac366ad4316918b40b59ca92628f2c518828c2),(702,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(175,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step67302 : Forces 17 181 14 [1,3,0,0,12,0,9,11,0,6,13,8,0,10,5,2] [] Required := by
  refine priced 10000 [(300,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac1cd58d6a8c98940b49c890628f2c518828c2),(331,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(30,p 0x2141ac1ad58d6a8c96940a49c890628d2c518828c2),(60,p 0x109ed60d6acc96940a49c890628d2c518828c2),(480,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step67303 : Forces 17 181 14 [1,3,0,0,12,0,9,11,0,6,0,8,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step46715 : Forces 17 181 13 [1,3,0,0,12,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step67297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67298⟩, step67299⟩, True.intro⟩, step67300⟩, True.intro⟩, True.intro⟩, step67301⟩, True.intro⟩, step67302⟩, True.intro⟩, step67303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67304 : Forces 17 181 14 [1,3,0,0,0,12,9,11,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67305 : Forces 17 181 14 [1,3,13,0,0,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step82925 : Forces 17 181 15 [1,3,0,13,0,12,9,11,0,6,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82926 : Forces 17 181 15 [1,3,14,13,0,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82927 : Forces 17 181 15 [1,3,0,13,14,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82928 : Forces 17 181 15 [1,3,0,13,0,12,9,11,14,6,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step82929 : Forces 17 181 15 [1,3,0,13,0,12,9,11,0,6,14,8,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step82930 : Forces 17 181 15 [1,3,0,13,0,12,9,11,0,6,0,8,14,10,5,2] [] Required := by
  refine collision 5 8 11 14 32 ?_
  decide +kernel

theorem step67306 : Forces 17 181 14 [1,3,0,13,0,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step82925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82926⟩, True.intro⟩, step82927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82928⟩, True.intro⟩, step82929⟩, True.intro⟩, step82930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67307 : Forces 17 181 14 [1,3,0,0,13,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(382,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(205,p 0x10a0d61b316a2e5250292712930f2c518828c2),(59,p 0x10a0d619316a2e5250292712930d2c418820c2),(29,p 0x8506b0c98b515292814938d2c418820c2),(59,p 0x8506b0c98b515292814938d24418820c2),(485,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step67308 : Forces 17 181 14 [1,3,0,0,0,12,9,11,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step67309 : Forces 17 181 14 [1,3,0,0,0,12,9,11,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67310 : Forces 17 181 14 [1,3,0,0,0,12,9,11,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step46716 : Forces 17 181 13 [1,3,0,0,0,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step67304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67305⟩, step67306⟩, step67307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67308⟩, True.intro⟩, step67309⟩, True.intro⟩, step67310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46717 : Forces 17 181 13 [1,3,0,0,0,0,9,11,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 9998 [(217,p 0x42835874d5a862d2316818b3954cf34518828c2),(218,p 0x2141ac3a6ad4316916b41544f2c518828c2),(217,p 0x2141ac3662d4316916b41344f2c518828c2),(652,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step46718 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step46719 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step25318 : Forces 17 181 12 [1,3,0,0,0,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step46712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46713⟩, step46714⟩, step46715⟩, step46716⟩, True.intro⟩, True.intro⟩, step46717⟩, True.intro⟩, step46718⟩, True.intro⟩, step46719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25319 : Forces 17 181 12 [1,3,0,0,0,0,9,0,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 8 10 13 16 17 ?_
  decide +kernel

theorem step25320 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 9 11 13 16 17 ?_
  decide +kernel

theorem step25321 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step10312 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step25313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25314⟩, step25315⟩, step25316⟩, step25317⟩, True.intro⟩, step25318⟩, step25319⟩, True.intro⟩, step25320⟩, True.intro⟩, step25321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10313 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262505d54cf34618830c2),(4,p 0x430a0d621356a325a505d544f34618830c2),(12,p 0x430a0d61d356a325a5055344f34518828c2),(8,p 0x4309ad619316a2e52504d13cb24418820c2),(4,p 0x426b5a64b5a8525244f3491c318818c2),(2,p 0x109ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
