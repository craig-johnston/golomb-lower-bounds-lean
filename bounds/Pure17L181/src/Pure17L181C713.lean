import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47338 : Forces 17 181 13 [1,3,0,11,0,9,0,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step47339 : Forces 17 181 13 [1,3,12,11,0,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47340 : Forces 17 181 13 [1,3,0,11,12,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(192,p 0x42835884d5a8cb2b94730939439c834618830c2),(96,p 0x42835884d5a8caeb94730839439c834618830c2),(97,p 0x42835874d5a8caea92730839439c834618830c2),(384,p 0x42835874d5a8caea92730839439c834518828c2),(96,p 0x42835864c5a8caea92730839439c834518828c2),(193,p 0x1ad6992d6a2a8a239cc1c318818c2)] ?_
  decide +kernel

theorem step83403 : Forces 17 181 15 [1,3,0,11,0,9,12,0,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step83404 : Forces 17 181 15 [1,3,14,11,0,9,12,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step83405 : Forces 17 181 15 [1,3,0,11,14,9,12,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(32,p 0x2141ac4282d46d9310716830a4144a083c718838c2),(194,p 0x2141ac4272d46592d0714830a41442083c718838c2),(613,p 0x10a0d61d356a32b948389418420a34518828c2),(161,p 0x172d6a2a42101c318818c2)] ?_
  decide +kernel

theorem step131253 : Forces 17 181 17 [1,3,0,11,0,9,12,14,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131254 : Forces 17 181 17 [1,3,16,11,0,9,12,14,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(2,p 0x109ad619316a2e525025271e3148),(3,p 0x7cd6b0c98b51525281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step131255 : Forces 17 181 17 [1,3,0,11,16,9,12,14,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x8506b109ab519312816938a4984a4a34618830c2),(209,p 0x42835884d5a8c96940b49c524c34618830c2),(416,p 0x42835874d5a8c96940a49c524c34618830c2)] ?_
  decide +kernel

theorem step131256 : Forces 17 181 17 [1,3,0,11,0,9,12,14,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step131257 : Forces 17 181 17 [1,3,0,11,0,9,12,14,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step131258 : Forces 17 181 17 [1,3,0,11,0,9,12,14,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step104283 : Forces 17 181 16 [1,3,0,11,0,9,12,14,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131254⟩, True.intro⟩, step131255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131256⟩, True.intro⟩, step131257⟩, True.intro⟩, step131258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83406 : Forces 17 181 15 [1,3,0,11,0,9,12,14,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104283
  decide +kernel

theorem step131259 : Forces 17 181 17 [1,3,0,11,0,9,12,0,14,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131260 : Forces 17 181 17 [1,3,16,11,0,9,12,0,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step131261 : Forces 17 181 17 [1,3,0,11,16,9,12,0,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9994 [(120,p 0x10a0d621416a1ab499310716830a4144a083c718838c2),(482,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(241,p 0x8506b0e9ab50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step131262 : Forces 17 181 17 [1,3,0,11,0,9,12,16,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step157162 : Forces 17 181 18 [1,3,0,11,0,9,12,0,14,6,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step157163 : Forces 17 181 18 [1,3,17,11,0,9,12,0,14,6,16,10,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step157164 : Forces 17 181 18 [1,3,0,11,17,9,12,0,14,6,16,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step157165 : Forces 17 181 18 [1,3,0,11,0,9,12,17,14,6,16,10,0,8,5,2] [] Required := by
  refine priced 99 [(3,p 0x10a0d6106ac835435a92a41483c718838c2),(8,p 0x2139ac1e314824418820c2),(2,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step157166 : Forces 17 181 18 [1,3,0,11,0,9,12,0,14,6,16,10,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step131263 : Forces 17 181 17 [1,3,0,11,0,9,12,0,14,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157163⟩, True.intro⟩, step157164⟩, True.intro⟩, True.intro⟩, step157165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131264 : Forces 17 181 17 [1,3,0,11,0,9,12,0,14,6,0,10,16,8,5,2] [] Required := by
  refine priced 10002 [(235,p 0x4272d43169325a0e29062241483c618830c2),(176,p 0x426ad431692e5a0e290622394834618830c2),(58,p 0x3a6ad431692e520e250622394834518828c2),(30,p 0x3a62d431692e520e25061e394834518828c2),(146,p 0x3a62d431692e520e25061e39482c518828c2),(29,p 0x3262d431692e520e25061e39482c518828c2),(30,p 0x3262d431692a520e25061e39482c418820c2),(58,p 0x3262d42d692a4a0e21061e39482c418820c2),(88,p 0x3262d42d692a4a0e21061e314824418820c2),(59,p 0x3262d42d692a4a0e21061e294824418820c2),(88,p 0x3262d42d692a4a0e21061a294824418820c2),(59,p 0xc96b513210716294824418820c2)] ?_
  decide +kernel

theorem step104284 : Forces 17 181 16 [1,3,0,11,0,9,12,0,14,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131260⟩, True.intro⟩, step131261⟩, True.intro⟩, True.intro⟩, step131262⟩, True.intro⟩, True.intro⟩, step131263⟩, True.intro⟩, step131264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83407 : Forces 17 181 15 [1,3,0,11,0,9,12,0,14,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104284
  decide +kernel

theorem step83408 : Forces 17 181 15 [1,3,0,11,0,9,12,0,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 9995 [(426,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(55,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(297,p 0x84d6b0baa420e21061a294824418820c2),(166,p 0x735a55321071a294824418820c2)] ?_
  decide +kernel

theorem step83409 : Forces 17 181 15 [1,3,0,11,0,9,12,0,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67820 : Forces 17 181 14 [1,3,0,11,0,9,12,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83404⟩, True.intro⟩, step83405⟩, True.intro⟩, True.intro⟩, step83406⟩, step83407⟩, True.intro⟩, step83408⟩, True.intro⟩, step83409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47341 : Forces 17 181 13 [1,3,0,11,0,9,12,0,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67820
  decide +kernel

theorem step83410 : Forces 17 181 15 [1,3,0,11,0,9,0,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step83411 : Forces 17 181 15 [1,3,14,11,0,9,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x213dac3262d45ca4a0890730f18a40a51852882942),(476,p 0x426b5864c5a8a94941120e61a3148),(1429,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step83412 : Forces 17 181 15 [1,3,0,11,14,9,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131265 : Forces 17 181 17 [1,3,0,11,0,9,14,12,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131266 : Forces 17 181 17 [1,3,16,11,0,9,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x7cd6b0c98b51529281e3148),(1,p 0x7cd6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step131267 : Forces 17 181 17 [1,3,0,11,16,9,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x8506b109ab519312816938a4984a4a34618830c2),(209,p 0x42835884d5a8c96940b49c524c34618830c2),(416,p 0x42835874d5a8c96940a49c524c34618830c2)] ?_
  decide +kernel

theorem step157167 : Forces 17 181 18 [1,3,0,11,0,9,14,12,16,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157168 : Forces 17 181 18 [1,3,17,11,0,9,14,12,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 28 ?_
  decide +kernel

theorem step157169 : Forces 17 181 18 [1,3,0,11,17,9,14,12,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step157170 : Forces 17 181 18 [1,3,0,11,0,9,14,12,16,6,17,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157171 : Forces 17 181 18 [1,3,0,11,0,9,14,12,16,6,0,10,17,8,5,2] [] Required := by
  refine collision 6 9 11 16 42 ?_
  decide +kernel

theorem step131268 : Forces 17 181 17 [1,3,0,11,0,9,14,12,16,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157168⟩, True.intro⟩, step157169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157170⟩, True.intro⟩, step157171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131269 : Forces 17 181 17 [1,3,0,11,0,9,14,12,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step131270 : Forces 17 181 17 [1,3,0,11,0,9,14,12,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step104285 : Forces 17 181 16 [1,3,0,11,0,9,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131266⟩, True.intro⟩, step131267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131268⟩, True.intro⟩, step131269⟩, True.intro⟩, step131270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83413 : Forces 17 181 15 [1,3,0,11,0,9,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104285
  decide +kernel

theorem step83414 : Forces 17 181 15 [1,3,0,11,0,9,0,12,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(250,p 0x2141ac4272d4316918b41728e622394834618830c2),(417,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(250,p 0x109cd619316a16b49320e61a314824418820c2),(83,p 0x109ad619316a16b49120e61a314824418820c2),(833,p 0x39ce)] ?_
  decide +kernel

theorem step83415 : Forces 17 181 15 [1,3,0,11,0,9,0,12,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(104,p 0x84d6b0b94941120e61a294824418820c2),(104,p 0x74d6b0b94941120e61a294824418820c2),(105,p 0x74d6b0b9494111ce61a294824418820c2),(104,p 0xd6b4a9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step83416 : Forces 17 181 15 [1,3,0,11,0,9,0,12,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67821 : Forces 17 181 14 [1,3,0,11,0,9,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83411⟩, True.intro⟩, step83412⟩, True.intro⟩, step83413⟩, True.intro⟩, step83414⟩, True.intro⟩, step83415⟩, True.intro⟩, step83416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47342 : Forces 17 181 13 [1,3,0,11,0,9,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67821
  decide +kernel

theorem step83417 : Forces 17 181 15 [1,3,0,11,0,9,0,0,12,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step83418 : Forces 17 181 15 [1,3,14,11,0,9,0,0,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step83419 : Forces 17 181 15 [1,3,0,11,14,9,0,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(88,p 0x2141ac4272d4316932b94730939441c83c718838c2),(177,p 0x2141ac426ad4316932b94730939439c834618830c2),(177,p 0x2141ac3a6ad431692ea92730839439c834618830c2),(266,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(177,p 0x2141ac3662d431692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step131271 : Forces 17 181 17 [1,3,0,11,0,9,14,0,12,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131272 : Forces 17 181 17 [1,3,16,11,0,9,14,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step131273 : Forces 17 181 17 [1,3,0,11,16,9,14,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9994 [(120,p 0x10a0d621416a1ab499310716830a4144a083c718838c2),(482,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(241,p 0x8506b0e9ab50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step131274 : Forces 17 181 17 [1,3,0,11,0,9,14,16,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(51,p 0x10a0d621416a1cb48c5a062ce2d662a41483c718838c2),(308,p 0x42835874d5a862d2316822394834618830c2),(154,p 0x42835874d5a862d22d6822394834518828c2),(666,p 0x2139ac3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step157172 : Forces 17 181 18 [1,3,0,11,0,9,14,0,12,6,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step157173 : Forces 17 181 18 [1,3,17,11,0,9,14,0,12,6,16,10,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step157174 : Forces 17 181 18 [1,3,0,11,17,9,14,0,12,6,16,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step157175 : Forces 17 181 18 [1,3,0,11,0,9,14,17,12,6,16,10,0,8,5,2] [] Required := by
  refine priced 99 [(3,p 0x10a0d6106ac835435a92a41483c718838c2),(8,p 0x2139ac1e314824418820c2),(2,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step157176 : Forces 17 181 18 [1,3,0,11,0,9,14,0,12,6,16,10,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step131275 : Forces 17 181 17 [1,3,0,11,0,9,14,0,12,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157173⟩, True.intro⟩, step157174⟩, True.intro⟩, True.intro⟩, step157175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131276 : Forces 17 181 17 [1,3,0,11,0,9,14,0,12,6,0,10,16,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x4282d43569325a0e2d062a41483c718838c2),(14006,p 0x426ad43169325a0e290626394834618830c2),(16807,p 0x426ad4316932520e290622394834618830c2),(8403,p 0x426ad431692e520e290622394834618830c2),(11205,p 0x3e6ad431692e520e290622394834618830c2),(2801,p 0x3262d42d692a4a0e25061e314824418820c2),(1400,p 0x3262d42d692a4a0e21061e314824418820c2),(30813,p 0x3262d42d692a4a0e21061e294824418820c2),(4201,p 0x64b5a89908388418314a24318818c2),(4202,p 0x16b588420314a1c318818c2),(9804,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104286 : Forces 17 181 16 [1,3,0,11,0,9,14,0,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131272⟩, True.intro⟩, step131273⟩, True.intro⟩, True.intro⟩, step131274⟩, True.intro⟩, True.intro⟩, step131275⟩, True.intro⟩, step131276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83420 : Forces 17 181 15 [1,3,0,11,0,9,14,0,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104286
  decide +kernel

theorem step83421 : Forces 17 181 15 [1,3,0,11,0,9,0,14,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(250,p 0x2141ac4272d4316918b41728e622394834618830c2),(417,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(250,p 0x109cd619316a16b49320e61a314824418820c2),(83,p 0x109ad619316a16b49120e61a314824418820c2),(833,p 0x39ce)] ?_
  decide +kernel

theorem step83422 : Forces 17 181 15 [1,3,0,11,0,9,0,0,12,6,14,10,0,8,5,2] [] Required := by
  refine priced 9997 [(217,p 0x2141ac20d5906a873526592ce62641483c718838c2),(435,p 0x10a0d6106ac735465728e622394834618830c2),(435,p 0x44739c294a1c318818c2),(217,p 0x44739c18c6)] ?_
  decide +kernel

theorem step83423 : Forces 17 181 15 [1,3,0,11,0,9,0,0,12,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step67822 : Forces 17 181 14 [1,3,0,11,0,9,0,0,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83418⟩, True.intro⟩, step83419⟩, True.intro⟩, step83420⟩, step83421⟩, True.intro⟩, True.intro⟩, step83422⟩, True.intro⟩, step83423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47343 : Forces 17 181 13 [1,3,0,11,0,9,0,0,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67822
  decide +kernel

theorem step47344 : Forces 17 181 13 [1,3,0,11,0,9,0,0,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 9997 [(281,p 0x42835841ab20d51b6592ce62641483c718838c2),(35,p 0x42835841ab20d51b65728e62241483c718838c2),(210,p 0x42835841ab20d51b65728e622394834618830c2),(35,p 0x42835841ab20d51965728e622394834618830c2),(106,p 0x1cd6974d11ce61a294824418820c2),(175,p 0x1ad6974d11ce61a294824418820c2),(105,p 0x1ad6954511ce61a294824418820c2),(492,p 0x4210)] ?_
  decide +kernel

theorem step47345 : Forces 17 181 13 [1,3,0,11,0,9,0,0,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step25630 : Forces 17 181 12 [1,3,0,11,0,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47339⟩, True.intro⟩, step47340⟩, True.intro⟩, step47341⟩, step47342⟩, step47343⟩, True.intro⟩, step47344⟩, True.intro⟩, step47345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47346 : Forces 17 181 13 [1,3,0,0,11,9,0,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e612728f34618830c2),(4,p 0x8506b109ab5195d728e610728f34618830c2),(12,p 0x8506b0e9ab5195d524e610728f34518828c2),(8,p 0x84d6b0c98b51755320e60e728b24418820c2),(4,p 0x6b5a64b5a8aa288e73091c318818c2),(2,p 0x6b5a2d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step47347 : Forces 17 181 13 [1,3,12,0,11,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47348 : Forces 17 181 13 [1,3,0,12,11,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(192,p 0x42835884d5a8cb2b94730939439c834618830c2),(96,p 0x42835884d5a8caeb94730839439c834618830c2),(97,p 0x42835874d5a8caea92730839439c834618830c2),(384,p 0x42835874d5a8caea92730839439c834518828c2),(96,p 0x42835864c5a8caea92730839439c834518828c2),(193,p 0x1ad6992d6a2a8a239cc1c318818c2)] ?_
  decide +kernel

theorem step47349 : Forces 17 181 13 [1,3,0,0,11,9,12,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(444,p 0x4283588505a8db25a0e29061482913c718838c2),(223,p 0x4283586cc5a8caa520e250610828d2c518828c2),(444,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step83424 : Forces 17 181 15 [1,3,0,0,11,9,0,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step83425 : Forces 17 181 15 [1,3,14,0,11,9,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step83426 : Forces 17 181 15 [1,3,0,14,11,9,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131277 : Forces 17 181 17 [1,3,0,0,11,9,14,12,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step131278 : Forces 17 181 17 [1,3,16,0,11,9,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step131279 : Forces 17 181 17 [1,3,0,16,11,9,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x8506b109ab519312816938a4984a4a34618830c2),(209,p 0x42835884d5a8c96940b49c524c34618830c2),(416,p 0x42835874d5a8c96940a49c524c34618830c2)] ?_
  decide +kernel

theorem step131280 : Forces 17 181 17 [1,3,0,0,11,9,14,12,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step131281 : Forces 17 181 17 [1,3,0,0,11,9,14,12,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step131282 : Forces 17 181 17 [1,3,0,0,11,9,14,12,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 4 7 11 14 34 ?_
  decide +kernel

theorem step104287 : Forces 17 181 16 [1,3,0,0,11,9,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131278⟩, step131279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131280⟩, True.intro⟩, step131281⟩, True.intro⟩, step131282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83427 : Forces 17 181 15 [1,3,0,0,11,9,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104287
  decide +kernel

theorem step83428 : Forces 17 181 15 [1,3,0,0,11,9,0,12,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step83429 : Forces 17 181 15 [1,3,0,0,11,9,0,12,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step83430 : Forces 17 181 15 [1,3,0,0,11,9,0,12,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step67823 : Forces 17 181 14 [1,3,0,0,11,9,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83425⟩, step83426⟩, True.intro⟩, True.intro⟩, step83427⟩, True.intro⟩, step83428⟩, True.intro⟩, step83429⟩, True.intro⟩, step83430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47350 : Forces 17 181 13 [1,3,0,0,11,9,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67823
  decide +kernel

theorem step47351 : Forces 17 181 13 [1,3,0,0,11,9,0,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(67,p 0x4283588505a872d265928e61472913c718838c2),(252,p 0x42835884e5a86ad265528e612728f34618830c2),(285,p 0x42835874d5a862d265528e612728f34618830c2),(134,p 0x42835874d5a862d25d528e610728f34518828c2),(403,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step47352 : Forces 17 181 13 [1,3,0,0,11,9,0,0,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10003 [(247,p 0x42835841ab1ad51965728e612728f34618830c2),(494,p 0x42835841ab1ad5195d728e610728f34618830c2),(247,p 0xd6b4aa288e73091c318818c2),(123,p 0x35ad2688e73891c318818c2)] ?_
  decide +kernel

theorem step47353 : Forces 17 181 13 [1,3,0,0,11,9,0,0,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 12 14 20 ?_
  decide +kernel

theorem step25631 : Forces 17 181 12 [1,3,0,0,11,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47347⟩, step47348⟩, True.intro⟩, True.intro⟩, step47349⟩, step47350⟩, step47351⟩, True.intro⟩, step47352⟩, True.intro⟩, step47353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47354 : Forces 17 181 13 [1,3,0,0,0,9,11,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step47355 : Forces 17 181 13 [1,3,12,0,0,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step83431 : Forces 17 181 15 [1,3,0,12,0,9,11,0,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step83432 : Forces 17 181 15 [1,3,14,12,0,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step83433 : Forces 17 181 15 [1,3,0,12,14,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(32,p 0x2141ac4282d46d9310716830a4144a083c718838c2),(194,p 0x2141ac4272d46592d0714830a41442083c718838c2),(613,p 0x10a0d61d356a32b948389418420a34518828c2),(161,p 0x172d6a2a42101c318818c2)] ?_
  decide +kernel

theorem step131283 : Forces 17 181 17 [1,3,0,12,0,9,11,14,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131284 : Forces 17 181 17 [1,3,16,12,0,9,11,14,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step131285 : Forces 17 181 17 [1,3,0,12,16,9,11,14,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step131286 : Forces 17 181 17 [1,3,0,12,0,9,11,14,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step157177 : Forces 17 181 18 [1,3,0,12,0,9,11,14,0,6,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157178 : Forces 17 181 18 [1,3,17,12,0,9,11,14,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step157179 : Forces 17 181 18 [1,3,0,12,17,9,11,14,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step157180 : Forces 17 181 18 [1,3,0,12,0,9,11,14,17,6,16,10,0,8,5,2] [] Required := by
  refine priced 99 [(3,p 0x10a0d6106ac835435a92a41483c718838c2),(8,p 0x2139ac1e314824418820c2),(2,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step157181 : Forces 17 181 18 [1,3,0,12,0,9,11,14,0,6,16,10,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step131287 : Forces 17 181 17 [1,3,0,12,0,9,11,14,0,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157178⟩, True.intro⟩, step157179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131288 : Forces 17 181 17 [1,3,0,12,0,9,11,14,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step104288 : Forces 17 181 16 [1,3,0,12,0,9,11,14,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131284⟩, True.intro⟩, step131285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131286⟩, True.intro⟩, step131287⟩, True.intro⟩, step131288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83434 : Forces 17 181 15 [1,3,0,12,0,9,11,14,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104288
  decide +kernel

theorem step83435 : Forces 17 181 15 [1,3,0,12,0,9,11,0,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step83436 : Forces 17 181 15 [1,3,0,12,0,9,11,0,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step83437 : Forces 17 181 15 [1,3,0,12,0,9,11,0,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67824 : Forces 17 181 14 [1,3,0,12,0,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83432⟩, True.intro⟩, step83433⟩, True.intro⟩, True.intro⟩, step83434⟩, step83435⟩, True.intro⟩, step83436⟩, True.intro⟩, step83437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47356 : Forces 17 181 13 [1,3,0,12,0,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67824
  decide +kernel

theorem step47357 : Forces 17 181 13 [1,3,0,0,12,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(444,p 0x4283588505a8db25a0e29061482913c718838c2),(223,p 0x4283586cc5a8caa520e250610828d2c518828c2),(444,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step83438 : Forces 17 181 15 [1,3,0,0,0,9,11,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step83439 : Forces 17 181 15 [1,3,14,0,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step131289 : Forces 17 181 17 [1,3,0,14,0,9,11,12,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131290 : Forces 17 181 17 [1,3,16,14,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step131291 : Forces 17 181 17 [1,3,0,14,16,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(333,p 0x8506b109eb519312816938a498524a3c718838c2),(167,p 0x8506b109ab519312816938a4984a4a34618830c2),(167,p 0x42835874d5a8c96940a49c524c34618830c2),(166,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step131292 : Forces 17 181 17 [1,3,0,14,0,9,11,12,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step131293 : Forces 17 181 17 [1,3,0,14,0,9,11,12,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step131294 : Forces 17 181 17 [1,3,0,14,0,9,11,12,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d464c4a05a4e292626394834618830c2),(51,p 0x426ad464b4a05a4e292622394834618830c2),(100,p 0x3e62d464b4a05a4e252622394834518828c2),(244,p 0x3a62d464b4a0524e252622394834518828c2),(99,p 0x3a62d464b4a0524e25262239482c518828c2),(300,p 0x19316a2e525025271e314824418820c2),(191,p 0xc96b51525281a294824318818c2),(4,p 0xc96b51525281a29481c318818c2),(4,p 0x325ad429291a29481c318818c2),(144,p 0xc96b50a4a4314a1c318818c2),(78,p 0x16b5894a4294a1c318818c2),(27,p 0x2d6b12948529418c6)] ?_
  decide +kernel

theorem step104289 : Forces 17 181 16 [1,3,0,14,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131290⟩, True.intro⟩, step131291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131292⟩, True.intro⟩, step131293⟩, True.intro⟩, step131294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83440 : Forces 17 181 15 [1,3,0,14,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104289
  decide +kernel

theorem step83441 : Forces 17 181 15 [1,3,0,0,14,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step83442 : Forces 17 181 15 [1,3,0,0,0,9,11,12,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step83443 : Forces 17 181 15 [1,3,0,0,0,9,11,12,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step83444 : Forces 17 181 15 [1,3,0,0,0,9,11,12,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 11 14 32 ?_
  decide +kernel

theorem step67825 : Forces 17 181 14 [1,3,0,0,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83439⟩, step83440⟩, step83441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83442⟩, True.intro⟩, step83443⟩, True.intro⟩, step83444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47358 : Forces 17 181 13 [1,3,0,0,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67825
  decide +kernel

theorem step83445 : Forces 17 181 15 [1,3,0,0,0,9,11,0,12,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step83446 : Forces 17 181 15 [1,3,14,0,0,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step131295 : Forces 17 181 17 [1,3,0,14,0,9,11,0,12,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131296 : Forces 17 181 17 [1,3,16,14,0,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step131297 : Forces 17 181 17 [1,3,0,14,16,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 101 [(2,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(4,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step131298 : Forces 17 181 17 [1,3,0,14,0,9,11,16,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(51,p 0x10a0d621416a1cb48c5a062ce2d662a41483c718838c2),(308,p 0x42835874d5a862d2316822394834618830c2),(154,p 0x42835874d5a862d22d6822394834518828c2),(666,p 0x2139ac3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step131299 : Forces 17 181 17 [1,3,0,14,0,9,11,0,12,6,16,10,0,8,5,2] [] Required := by
  refine priced 9996 [(444,p 0x10a0d6106ac835441a932620e31062a41483c718838c2),(445,p 0x6b5a44841c314a1c318818c2),(667,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step131300 : Forces 17 181 17 [1,3,0,14,0,9,11,0,12,6,0,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104290 : Forces 17 181 16 [1,3,0,14,0,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131296⟩, True.intro⟩, step131297⟩, True.intro⟩, True.intro⟩, step131298⟩, True.intro⟩, True.intro⟩, step131299⟩, True.intro⟩, step131300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83447 : Forces 17 181 15 [1,3,0,14,0,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104290
  decide +kernel

theorem step83448 : Forces 17 181 15 [1,3,0,0,14,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x2141ac4282d4396932620e29061482913c718838c2),(129,p 0x2141ac3a6ad431692e520e250610828f2c518828c2),(384,p 0x2141ac3662d431692e520e250610828f2c518828c2),(513,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step83449 : Forces 17 181 15 [1,3,0,0,0,9,11,14,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step83450 : Forces 17 181 15 [1,3,0,0,0,9,11,0,12,6,14,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step83451 : Forces 17 181 15 [1,3,0,0,0,9,11,0,12,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step67826 : Forces 17 181 14 [1,3,0,0,0,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83446⟩, step83447⟩, step83448⟩, True.intro⟩, True.intro⟩, step83449⟩, True.intro⟩, True.intro⟩, step83450⟩, True.intro⟩, step83451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47359 : Forces 17 181 13 [1,3,0,0,0,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67826
  decide +kernel

theorem step47360 : Forces 17 181 13 [1,3,0,0,0,9,11,0,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10007 [(31,p 0x42835841ab20d51d64c41c5a0c4d13c718838c2),(309,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(30,p 0x42835841ab20d51b64c41c5a0c4513c618830c2),(155,p 0x42835841ab20d51964b41c520c4513c618830c2),(31,p 0x42835841ab20d51964b41c520c44f34618830c2),(123,p 0xd6b4aa2420e2c91c318818c2),(463,p 0x35ad2a42102c91c318818c2),(123,p 0x35ad2642102c91c318818c2),(340,p 0x84202108)] ?_
  decide +kernel

theorem step47361 : Forces 17 181 13 [1,3,0,0,0,9,11,0,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step25632 : Forces 17 181 12 [1,3,0,0,0,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47355⟩, step47356⟩, step47357⟩, True.intro⟩, True.intro⟩, step47358⟩, step47359⟩, True.intro⟩, step47360⟩, True.intro⟩, step47361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
