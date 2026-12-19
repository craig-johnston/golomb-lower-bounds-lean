import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47762 : Forces 17 181 13 [1,3,0,11,0,10,0,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step47763 : Forces 17 181 13 [1,3,12,11,0,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47764 : Forces 17 181 13 [1,3,0,11,12,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(192,p 0x42835884d5a8cb2b94730939439c834618830c2),(96,p 0x42835884d5a8caeb94730839439c834618830c2),(97,p 0x42835874d5a8caea92730839439c834618830c2),(384,p 0x42835874d5a8caea92730839439c834518828c2),(96,p 0x42835864c5a8caea92730839439c834518828c2),(193,p 0x1ad6992d6a2a8a239cc1c318818c2)] ?_
  decide +kernel

theorem step84061 : Forces 17 181 15 [1,3,0,11,0,10,12,0,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step84062 : Forces 17 181 15 [1,3,14,11,0,10,12,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x2139ac3262d455321071a2948),(1428,p 0xd6b4c96b51544841c314a),(2857,p 0x4c8420294a)] ?_
  decide +kernel

theorem step84063 : Forces 17 181 15 [1,3,0,11,14,10,12,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(32,p 0x2141ac4282d46d9310716830a4144a083c718838c2),(194,p 0x2141ac4272d46592d0714830a41442083c718838c2),(613,p 0x10a0d61d356a32b948389418420a34518828c2),(161,p 0x172d6a2a42101c318818c2)] ?_
  decide +kernel

theorem step131767 : Forces 17 181 17 [1,3,0,11,0,10,12,14,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131768 : Forces 17 181 17 [1,3,16,11,0,10,12,14,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(313,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(624,p 0x109cd619316a2e525025271e3148),(938,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step131769 : Forces 17 181 17 [1,3,0,11,16,10,12,14,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step131770 : Forces 17 181 17 [1,3,0,11,0,10,12,14,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131771 : Forces 17 181 17 [1,3,0,11,0,10,12,14,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step131772 : Forces 17 181 17 [1,3,0,11,0,10,12,14,0,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step104372 : Forces 17 181 16 [1,3,0,11,0,10,12,14,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131768⟩, True.intro⟩, step131769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131770⟩, True.intro⟩, step131771⟩, True.intro⟩, step131772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84064 : Forces 17 181 15 [1,3,0,11,0,10,12,14,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104372
  decide +kernel

theorem step131773 : Forces 17 181 17 [1,3,0,11,0,10,12,0,14,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131774 : Forces 17 181 17 [1,3,16,11,0,10,12,0,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step131775 : Forces 17 181 17 [1,3,0,11,16,10,12,0,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 101 [(2,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(4,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step157426 : Forces 17 181 18 [1,3,0,11,0,10,12,16,14,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157427 : Forces 17 181 18 [1,3,17,11,0,10,12,16,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step157428 : Forces 17 181 18 [1,3,0,11,17,10,12,16,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 28 ?_
  decide +kernel

theorem step172533 : Forces 17 181 19 [1,3,0,11,0,10,12,16,14,6,17,9,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step172534 : Forces 17 181 19 [1,3,18,11,0,10,12,16,14,6,17,9,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step172535 : Forces 17 181 19 [1,3,0,11,18,10,12,16,14,6,17,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 28 ?_
  decide +kernel

theorem step172536 : Forces 17 181 19 [1,3,0,11,0,10,12,16,14,6,17,9,18,8,5,2] [] Required := by
  refine collision 10 12 12 14 26 ?_
  decide +kernel

theorem step157429 : Forces 17 181 18 [1,3,0,11,0,10,12,16,14,6,17,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172534⟩, True.intro⟩, step172535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157430 : Forces 17 181 18 [1,3,0,11,0,10,12,16,14,6,0,9,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step131776 : Forces 17 181 17 [1,3,0,11,0,10,12,16,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157427⟩, True.intro⟩, step157428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157429⟩, True.intro⟩, step157430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131777 : Forces 17 181 17 [1,3,0,11,0,10,12,0,14,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step131778 : Forces 17 181 17 [1,3,0,11,0,10,12,0,14,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104373 : Forces 17 181 16 [1,3,0,11,0,10,12,0,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131774⟩, True.intro⟩, step131775⟩, True.intro⟩, True.intro⟩, step131776⟩, True.intro⟩, True.intro⟩, step131777⟩, True.intro⟩, step131778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84065 : Forces 17 181 15 [1,3,0,11,0,10,12,0,14,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104373
  decide +kernel

theorem step84066 : Forces 17 181 15 [1,3,0,11,0,10,12,0,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 9995 [(426,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(55,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(297,p 0x84d6b0baa420e21061a294824418820c2),(166,p 0x735a55321071a294824418820c2)] ?_
  decide +kernel

theorem step84067 : Forces 17 181 15 [1,3,0,11,0,10,12,0,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step67914 : Forces 17 181 14 [1,3,0,11,0,10,12,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84062⟩, True.intro⟩, step84063⟩, True.intro⟩, True.intro⟩, step84064⟩, step84065⟩, True.intro⟩, step84066⟩, True.intro⟩, step84067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47765 : Forces 17 181 13 [1,3,0,11,0,10,12,0,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67914
  decide +kernel

theorem step84068 : Forces 17 181 15 [1,3,0,11,0,10,0,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step84069 : Forces 17 181 15 [1,3,14,11,0,10,0,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x213dac3262d45ca4a0890730f18a40a51852882942),(476,p 0x426b5864c5a8a94941120e61a3148),(1429,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step84070 : Forces 17 181 15 [1,3,0,11,14,10,0,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131779 : Forces 17 181 17 [1,3,0,11,0,10,14,12,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131780 : Forces 17 181 17 [1,3,16,11,0,10,14,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(313,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(624,p 0x109cd619316a2e525025271e3148),(938,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step131781 : Forces 17 181 17 [1,3,0,11,16,10,14,12,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step157431 : Forces 17 181 18 [1,3,0,11,0,10,14,12,16,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157432 : Forces 17 181 18 [1,3,17,11,0,10,14,12,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 28 ?_
  decide +kernel

theorem step157433 : Forces 17 181 18 [1,3,0,11,17,10,14,12,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step157434 : Forces 17 181 18 [1,3,0,11,0,10,14,12,16,6,17,9,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step157435 : Forces 17 181 18 [1,3,0,11,0,10,14,12,16,6,0,9,17,8,5,2] [] Required := by
  refine collision 7 10 11 14 34 ?_
  decide +kernel

theorem step131782 : Forces 17 181 17 [1,3,0,11,0,10,14,12,16,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157432⟩, True.intro⟩, step157433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157434⟩, True.intro⟩, step157435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131783 : Forces 17 181 17 [1,3,0,11,0,10,14,12,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(417,p 0xe9ad61529281a294824418820c2)] ?_
  decide +kernel

theorem step131784 : Forces 17 181 17 [1,3,0,11,0,10,14,12,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104374 : Forces 17 181 16 [1,3,0,11,0,10,14,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131780⟩, True.intro⟩, step131781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131782⟩, True.intro⟩, step131783⟩, True.intro⟩, step131784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84071 : Forces 17 181 15 [1,3,0,11,0,10,14,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104374
  decide +kernel

theorem step84072 : Forces 17 181 15 [1,3,0,11,0,10,0,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(250,p 0x2141ac4272d4316918b41728e622394834618830c2),(417,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(250,p 0x109cd619316a16b49320e61a314824418820c2),(83,p 0x109ad619316a16b49120e61a314824418820c2),(833,p 0x39ce)] ?_
  decide +kernel

theorem step84073 : Forces 17 181 15 [1,3,0,11,0,10,0,12,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(104,p 0x84d6b0b94941120e61a294824418820c2),(104,p 0x74d6b0b94941120e61a294824418820c2),(105,p 0x74d6b0b9494111ce61a294824418820c2),(104,p 0xd6b4a9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step84074 : Forces 17 181 15 [1,3,0,11,0,10,0,12,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67915 : Forces 17 181 14 [1,3,0,11,0,10,0,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84069⟩, True.intro⟩, step84070⟩, True.intro⟩, step84071⟩, True.intro⟩, step84072⟩, True.intro⟩, step84073⟩, True.intro⟩, step84074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47766 : Forces 17 181 13 [1,3,0,11,0,10,0,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67915
  decide +kernel

theorem step84075 : Forces 17 181 15 [1,3,0,11,0,10,0,0,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step84076 : Forces 17 181 15 [1,3,14,11,0,10,0,0,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step84077 : Forces 17 181 15 [1,3,0,11,14,10,0,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(28,p 0x2141ac4282d4396932c96730a39449c83c718838c2),(86,p 0x2141ac4282d4356932c96730a39449c83c718838c2),(28,p 0x2141ac4282d4356932b94730a39441c83c718838c2),(285,p 0x2141ac4272d4316932a94730839439c834618830c2),(114,p 0x2141ac3a6ad431692ea94730839439c834618830c2),(143,p 0x2141ac3662d431692ea94730839439c834618830c2),(114,p 0x2141ac3662d431692ea92730839439c834618830c2)] ?_
  decide +kernel

theorem step131785 : Forces 17 181 17 [1,3,0,11,0,10,14,0,12,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131786 : Forces 17 181 17 [1,3,16,11,0,10,14,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(667,p 0x10a0d61b316a18b497290712830f1ca40c51852882942),(666,p 0x109cd619316a16b49521071a2948),(1334,p 0x16b588420294a)] ?_
  decide +kernel

theorem step131787 : Forces 17 181 17 [1,3,0,11,16,10,14,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 101 [(2,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(4,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step131788 : Forces 17 181 17 [1,3,0,11,0,10,14,16,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(83,p 0x10a0d621416a1cb48c5a062ce2d662a41483c718838c2),(250,p 0x42835874d5a862d2316822394834618830c2),(250,p 0x4283586cc5a862d22d681e39482c518828c2),(584,p 0x2139ac3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step131789 : Forces 17 181 17 [1,3,0,11,0,10,14,0,12,6,16,9,0,8,5,2] [] Required := by
  refine priced 9997 [(714,p 0x8506b0835639aa325a0e290622394834618830c2),(357,p 0x8420294a1c318818c2),(358,p 0x10840529418c6)] ?_
  decide +kernel

theorem step131790 : Forces 17 181 17 [1,3,0,11,0,10,14,0,12,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104375 : Forces 17 181 16 [1,3,0,11,0,10,14,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131786⟩, True.intro⟩, step131787⟩, True.intro⟩, True.intro⟩, step131788⟩, True.intro⟩, True.intro⟩, step131789⟩, True.intro⟩, step131790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84078 : Forces 17 181 15 [1,3,0,11,0,10,14,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104375
  decide +kernel

theorem step84079 : Forces 17 181 15 [1,3,0,11,0,10,0,14,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(250,p 0x2141ac4272d4316918b41728e622394834618830c2),(417,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(250,p 0x109cd619316a16b49320e61a314824418820c2),(83,p 0x109ad619316a16b49120e61a314824418820c2),(833,p 0x39ce)] ?_
  decide +kernel

theorem step84080 : Forces 17 181 15 [1,3,0,11,0,10,0,0,12,6,14,9,0,8,5,2] [] Required := by
  refine priced 9997 [(217,p 0x2141ac20d5906a873526592ce62641483c718838c2),(435,p 0x10a0d6106ac735465728e622394834618830c2),(435,p 0x44739c294a1c318818c2),(217,p 0x44739c18c6)] ?_
  decide +kernel

theorem step84081 : Forces 17 181 15 [1,3,0,11,0,10,0,0,12,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step67916 : Forces 17 181 14 [1,3,0,11,0,10,0,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84076⟩, True.intro⟩, step84077⟩, True.intro⟩, step84078⟩, step84079⟩, True.intro⟩, True.intro⟩, step84080⟩, True.intro⟩, step84081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47767 : Forces 17 181 13 [1,3,0,11,0,10,0,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67916
  decide +kernel

theorem step47768 : Forces 17 181 13 [1,3,0,11,0,10,0,0,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 9997 [(281,p 0x42835841ab20d51b6592ce62641483c718838c2),(35,p 0x42835841ab20d51b65728e62241483c718838c2),(210,p 0x42835841ab20d51b65728e622394834618830c2),(35,p 0x42835841ab20d51965728e622394834618830c2),(106,p 0x1cd6974d11ce61a294824418820c2),(175,p 0x1ad6974d11ce61a294824418820c2),(105,p 0x1ad6954511ce61a294824418820c2),(492,p 0x4210)] ?_
  decide +kernel

theorem step47769 : Forces 17 181 13 [1,3,0,11,0,10,0,0,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step25774 : Forces 17 181 12 [1,3,0,11,0,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47763⟩, True.intro⟩, step47764⟩, True.intro⟩, step47765⟩, step47766⟩, step47767⟩, True.intro⟩, step47768⟩, True.intro⟩, step47769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47770 : Forces 17 181 13 [1,3,0,0,11,10,0,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e612728f34618830c2),(4,p 0x8506b109ab5195d728e610728f34618830c2),(12,p 0x8506b0e9ab5195d524e610728f34518828c2),(8,p 0x84d6b0c98b51755320e60e728b24418820c2),(4,p 0x6b5a64b5a8aa288e73091c318818c2),(2,p 0x6b5a2d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step47771 : Forces 17 181 13 [1,3,12,0,11,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47772 : Forces 17 181 13 [1,3,0,12,11,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(192,p 0x42835884d5a8cb2b94730939439c834618830c2),(96,p 0x42835884d5a8caeb94730839439c834618830c2),(97,p 0x42835874d5a8caea92730839439c834618830c2),(384,p 0x42835874d5a8caea92730839439c834518828c2),(96,p 0x42835864c5a8caea92730839439c834518828c2),(193,p 0x1ad6992d6a2a8a239cc1c318818c2)] ?_
  decide +kernel

theorem step47773 : Forces 17 181 13 [1,3,0,0,11,10,12,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(444,p 0x4283588505a8db25a0e29061482913c718838c2),(223,p 0x4283586cc5a8caa520e250610828d2c518828c2),(444,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step84082 : Forces 17 181 15 [1,3,0,0,11,10,0,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step84083 : Forces 17 181 15 [1,3,14,0,11,10,0,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step84084 : Forces 17 181 15 [1,3,0,14,11,10,0,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131791 : Forces 17 181 17 [1,3,0,0,11,10,14,12,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157436 : Forces 17 181 18 [1,3,16,0,11,10,14,12,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157437 : Forces 17 181 18 [1,3,16,17,11,10,14,12,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step157438 : Forces 17 181 18 [1,3,16,0,11,10,14,12,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step157439 : Forces 17 181 18 [1,3,16,0,11,10,14,12,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step157440 : Forces 17 181 18 [1,3,16,0,11,10,14,12,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step131792 : Forces 17 181 17 [1,3,16,0,11,10,14,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157438⟩, True.intro⟩, step157439⟩, True.intro⟩, step157440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131793 : Forces 17 181 17 [1,3,0,16,11,10,14,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131794 : Forces 17 181 17 [1,3,0,0,11,10,14,12,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x42835884f5a862d2316816b39134618830c2),(416,p 0x2141ac3662d4316916b40f2c518828c2)] ?_
  decide +kernel

theorem step131795 : Forces 17 181 17 [1,3,0,0,11,10,14,12,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 10004 [(145,p 0x10a0d6106ac83546cc4a05a4e29261492913c718838c2),(290,p 0x10a0d6106ac835464c4a05a4e29261492913c718838c2),(145,p 0x10a0d6106ac835464c4a05a4e292614929134618830c2),(579,p 0x35ad1494891c318818c2)] ?_
  decide +kernel

theorem step131796 : Forces 17 181 17 [1,3,0,0,11,10,14,12,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104376 : Forces 17 181 16 [1,3,0,0,11,10,14,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131792⟩, step131793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131794⟩, True.intro⟩, step131795⟩, True.intro⟩, step131796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84085 : Forces 17 181 15 [1,3,0,0,11,10,14,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104376
  decide +kernel

theorem step84086 : Forces 17 181 15 [1,3,0,0,11,10,0,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(290,p 0x2141ac4272d4316918b41728e614729134618830c2),(193,p 0x2141ac4272d4316918b41528e612728f34618830c2),(97,p 0x2141ac3a6ad4316916b41528e612728f34618830c2),(193,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(435,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step84087 : Forces 17 181 15 [1,3,0,0,11,10,0,12,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10003 [(74,p 0x2141ac20d5906a8c98941728e61472913c718838c2),(355,p 0x2141ac20d5906a8c98941728e612729134618830c2),(24,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(197,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(24,p 0x2141ac1cd58d6a8c98941524e610728f34618830c2),(564,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step84088 : Forces 17 181 15 [1,3,0,0,11,10,0,12,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step67917 : Forces 17 181 14 [1,3,0,0,11,10,0,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84083⟩, step84084⟩, True.intro⟩, True.intro⟩, step84085⟩, True.intro⟩, step84086⟩, True.intro⟩, step84087⟩, True.intro⟩, step84088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47774 : Forces 17 181 13 [1,3,0,0,11,10,0,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67917
  decide +kernel

theorem step47775 : Forces 17 181 13 [1,3,0,0,11,10,0,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9997 [(25,p 0x4283588505a86ad265928e61472913c718838c2),(298,p 0x4283588505a86ad265728e61472913c618830c2),(50,p 0x42835874d5a862d265528e612728f34618830c2),(149,p 0x42835874d5a862d25d528e610728f34618830c2),(199,p 0x4283586cc5a862d25d524e610728f2c518828c2),(523,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step47776 : Forces 17 181 13 [1,3,0,0,11,10,0,0,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step47777 : Forces 17 181 13 [1,3,0,0,11,10,0,0,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step25775 : Forces 17 181 12 [1,3,0,0,11,10,0,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47771⟩, step47772⟩, True.intro⟩, True.intro⟩, step47773⟩, step47774⟩, step47775⟩, True.intro⟩, step47776⟩, True.intro⟩, step47777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47778 : Forces 17 181 13 [1,3,0,0,0,10,11,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step47779 : Forces 17 181 13 [1,3,12,0,0,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step84089 : Forces 17 181 15 [1,3,0,12,0,10,11,0,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step84090 : Forces 17 181 15 [1,3,14,12,0,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step84091 : Forces 17 181 15 [1,3,0,12,14,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(32,p 0x2141ac4282d46d9310716830a4144a083c718838c2),(194,p 0x2141ac4272d46592d0714830a41442083c718838c2),(613,p 0x10a0d61d356a32b948389418420a34518828c2),(161,p 0x172d6a2a42101c318818c2)] ?_
  decide +kernel

theorem step131797 : Forces 17 181 17 [1,3,0,12,0,10,11,14,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157441 : Forces 17 181 18 [1,3,16,12,0,10,11,14,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step157442 : Forces 17 181 18 [1,3,16,12,17,10,11,14,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b109cb519312816938a498524a),(1,p 0x42835874d5a8c96940a49c4a4c)] ?_
  decide +kernel

theorem step157443 : Forces 17 181 18 [1,3,16,12,0,10,11,14,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 31 ?_
  decide +kernel

theorem step157444 : Forces 17 181 18 [1,3,16,12,0,10,11,14,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step157445 : Forces 17 181 18 [1,3,16,12,0,10,11,14,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step131798 : Forces 17 181 17 [1,3,16,12,0,10,11,14,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157443⟩, True.intro⟩, step157444⟩, True.intro⟩, step157445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131799 : Forces 17 181 17 [1,3,0,12,16,10,11,14,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step157446 : Forces 17 181 18 [1,3,0,12,0,10,11,14,16,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157447 : Forces 17 181 18 [1,3,17,12,0,10,11,14,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step157448 : Forces 17 181 18 [1,3,0,12,17,10,11,14,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step172537 : Forces 17 181 19 [1,3,0,12,0,10,11,14,16,6,17,9,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step172538 : Forces 17 181 19 [1,3,18,12,0,10,11,14,16,6,17,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step172539 : Forces 17 181 19 [1,3,0,12,18,10,11,14,16,6,17,9,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step172540 : Forces 17 181 19 [1,3,0,12,0,10,11,14,16,6,17,9,18,8,5,2] [] Required := by
  refine collision 10 12 12 14 26 ?_
  decide +kernel

theorem step157449 : Forces 17 181 18 [1,3,0,12,0,10,11,14,16,6,17,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172538⟩, True.intro⟩, step172539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157450 : Forces 17 181 18 [1,3,0,12,0,10,11,14,16,6,0,9,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step131800 : Forces 17 181 17 [1,3,0,12,0,10,11,14,16,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157447⟩, True.intro⟩, step157448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157449⟩, True.intro⟩, step157450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131801 : Forces 17 181 17 [1,3,0,12,0,10,11,14,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step131802 : Forces 17 181 17 [1,3,0,12,0,10,11,14,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step104377 : Forces 17 181 16 [1,3,0,12,0,10,11,14,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131798⟩, True.intro⟩, step131799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131800⟩, True.intro⟩, step131801⟩, True.intro⟩, step131802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84092 : Forces 17 181 15 [1,3,0,12,0,10,11,14,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104377
  decide +kernel

theorem step131803 : Forces 17 181 17 [1,3,0,12,0,10,11,0,14,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131804 : Forces 17 181 17 [1,3,16,12,0,10,11,0,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step131805 : Forces 17 181 17 [1,3,0,12,16,10,11,0,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 101 [(2,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(4,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step157451 : Forces 17 181 18 [1,3,0,12,0,10,11,16,14,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157452 : Forces 17 181 18 [1,3,17,12,0,10,11,16,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step157453 : Forces 17 181 18 [1,3,0,12,17,10,11,16,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step157454 : Forces 17 181 18 [1,3,0,12,0,10,11,16,14,6,17,9,0,8,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step157455 : Forces 17 181 18 [1,3,0,12,0,10,11,16,14,6,0,9,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step131806 : Forces 17 181 17 [1,3,0,12,0,10,11,16,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157452⟩, True.intro⟩, step157453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157454⟩, True.intro⟩, step157455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131807 : Forces 17 181 17 [1,3,0,12,0,10,11,0,14,6,16,9,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0d6106ac83543da932620e2d062a41483c718838c2),(392,p 0x2139ac2a4a0e21061e314824418820c2),(196,p 0x1ad688420294a1c318818c2),(393,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step131808 : Forces 17 181 17 [1,3,0,12,0,10,11,0,14,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104378 : Forces 17 181 16 [1,3,0,12,0,10,11,0,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131804⟩, True.intro⟩, step131805⟩, True.intro⟩, True.intro⟩, step131806⟩, True.intro⟩, True.intro⟩, step131807⟩, True.intro⟩, step131808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84093 : Forces 17 181 15 [1,3,0,12,0,10,11,0,14,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104378
  decide +kernel

theorem step84094 : Forces 17 181 15 [1,3,0,12,0,10,11,0,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 9995 [(426,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(55,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(297,p 0x84d6b0baa420e21061a294824418820c2),(166,p 0x735a55321071a294824418820c2)] ?_
  decide +kernel

theorem step84095 : Forces 17 181 15 [1,3,0,12,0,10,11,0,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67918 : Forces 17 181 14 [1,3,0,12,0,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84090⟩, True.intro⟩, step84091⟩, True.intro⟩, True.intro⟩, step84092⟩, step84093⟩, True.intro⟩, step84094⟩, True.intro⟩, step84095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47780 : Forces 17 181 13 [1,3,0,12,0,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67918
  decide +kernel

theorem step47781 : Forces 17 181 13 [1,3,0,0,12,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(444,p 0x4283588505a8db25a0e29061482913c718838c2),(223,p 0x4283586cc5a8caa520e250610828d2c518828c2),(444,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step84096 : Forces 17 181 15 [1,3,0,0,0,10,11,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step84097 : Forces 17 181 15 [1,3,14,0,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step131809 : Forces 17 181 17 [1,3,0,14,0,10,11,12,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131810 : Forces 17 181 17 [1,3,16,14,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step131811 : Forces 17 181 17 [1,3,0,14,16,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131812 : Forces 17 181 17 [1,3,0,14,0,10,11,12,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(220,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(183,p 0x4283586cc5a862d22d682239482c518828c2),(769,p 0x2139ac3262d42d691e314824418820c2),(147,p 0x5cb5a8294a1c318818c2)] ?_
  decide +kernel

theorem step131813 : Forces 17 181 17 [1,3,0,14,0,10,11,12,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 50 [(1,p 0x10a0d6106ac83546cc4a0624e2d262a41483c718838c2),(2,p 0x10a0d6106ac7b5464c4a05a4e292622414834618830c2),(3,p 0x1ad68a4a4294a1c318818c2)] ?_
  decide +kernel

theorem step131814 : Forces 17 181 17 [1,3,0,14,0,10,11,12,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step104379 : Forces 17 181 16 [1,3,0,14,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131810⟩, True.intro⟩, step131811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131812⟩, True.intro⟩, step131813⟩, True.intro⟩, step131814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84098 : Forces 17 181 15 [1,3,0,14,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104379
  decide +kernel

theorem step131815 : Forces 17 181 17 [1,3,0,0,14,10,11,12,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157456 : Forces 17 181 18 [1,3,16,0,14,10,11,12,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157457 : Forces 17 181 18 [1,3,16,17,14,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step157458 : Forces 17 181 18 [1,3,16,0,14,10,11,12,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step157459 : Forces 17 181 18 [1,3,16,0,14,10,11,12,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step157460 : Forces 17 181 18 [1,3,16,0,14,10,11,12,0,6,0,9,17,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x3262d454a4a058841842082102),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step131816 : Forces 17 181 17 [1,3,16,0,14,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157458⟩, True.intro⟩, step157459⟩, True.intro⟩, step157460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131817 : Forces 17 181 17 [1,3,0,16,14,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131818 : Forces 17 181 17 [1,3,0,0,14,10,11,12,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x42835884f5a862d2316816b39134618830c2),(416,p 0x2141ac3662d4316916b40f2c518828c2)] ?_
  decide +kernel

theorem step131819 : Forces 17 181 17 [1,3,0,0,14,10,11,12,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 10004 [(145,p 0x10a0d6106ac83546cc4a05a4e29261492913c718838c2),(290,p 0x10a0d6106ac835464c4a05a4e29261492913c718838c2),(145,p 0x10a0d6106ac835464c4a05a4e292614929134618830c2),(579,p 0x35ad1494891c318818c2)] ?_
  decide +kernel

theorem step131820 : Forces 17 181 17 [1,3,0,0,14,10,11,12,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step104380 : Forces 17 181 16 [1,3,0,0,14,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131816⟩, step131817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131818⟩, True.intro⟩, step131819⟩, True.intro⟩, step131820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84099 : Forces 17 181 15 [1,3,0,0,14,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104380
  decide +kernel

theorem step84100 : Forces 17 181 15 [1,3,0,0,0,10,11,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step84101 : Forces 17 181 15 [1,3,0,0,0,10,11,12,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step84102 : Forces 17 181 15 [1,3,0,0,0,10,11,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step67919 : Forces 17 181 14 [1,3,0,0,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84097⟩, step84098⟩, step84099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84100⟩, True.intro⟩, step84101⟩, True.intro⟩, step84102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47782 : Forces 17 181 13 [1,3,0,0,0,10,11,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67919
  decide +kernel

theorem step84103 : Forces 17 181 15 [1,3,0,0,0,10,11,0,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step84104 : Forces 17 181 15 [1,3,14,0,0,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step131821 : Forces 17 181 17 [1,3,0,14,0,10,11,0,12,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131822 : Forces 17 181 17 [1,3,16,14,0,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step131823 : Forces 17 181 17 [1,3,0,14,16,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(297,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(21,p 0x8506b0d98b50c5a4b94838a418420a34518828c2),(529,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(191,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step131824 : Forces 17 181 17 [1,3,0,14,0,10,11,16,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(220,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(183,p 0x4283586cc5a862d22d682239482c518828c2),(769,p 0x2139ac3262d42d691e314824418820c2),(147,p 0x5cb5a8294a1c318818c2)] ?_
  decide +kernel

theorem step131825 : Forces 17 181 17 [1,3,0,14,0,10,11,0,12,6,16,9,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0d6106ac83543da932620e2d062a41483c718838c2),(392,p 0x2139ac2a4a0e21061e314824418820c2),(196,p 0x1ad688420294a1c318818c2),(393,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step131826 : Forces 17 181 17 [1,3,0,14,0,10,11,0,12,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104381 : Forces 17 181 16 [1,3,0,14,0,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131822⟩, True.intro⟩, step131823⟩, True.intro⟩, True.intro⟩, step131824⟩, True.intro⟩, True.intro⟩, step131825⟩, True.intro⟩, step131826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84105 : Forces 17 181 15 [1,3,0,14,0,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104381
  decide +kernel

theorem step84106 : Forces 17 181 15 [1,3,0,0,14,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(303,p 0x2141ac4282d4396932620e2d061482913c718838c2),(404,p 0x2141ac3662d431692a520e250610828f2c518828c2),(51,p 0x10a0d619316a18b495290712830d24418820c2),(505,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step84107 : Forces 17 181 15 [1,3,0,0,0,10,11,14,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step84108 : Forces 17 181 15 [1,3,0,0,0,10,11,0,12,6,14,9,0,8,5,2] [] Required := by
  refine priced 10007 [(417,p 0x2141ac20d5906a883526cc41c620c5513c718838c2),(416,p 0x35ad22420e3491c318818c2),(834,p 0xd6b442102c91c318818c2),(1666,p 0x2108)] ?_
  decide +kernel

theorem step84109 : Forces 17 181 15 [1,3,0,0,0,10,11,0,12,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step67920 : Forces 17 181 14 [1,3,0,0,0,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84104⟩, step84105⟩, step84106⟩, True.intro⟩, True.intro⟩, step84107⟩, True.intro⟩, True.intro⟩, step84108⟩, True.intro⟩, step84109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47783 : Forces 17 181 13 [1,3,0,0,0,10,11,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67920
  decide +kernel

theorem step47784 : Forces 17 181 13 [1,3,0,0,0,10,11,0,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step47785 : Forces 17 181 13 [1,3,0,0,0,10,11,0,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step25776 : Forces 17 181 12 [1,3,0,0,0,10,11,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47779⟩, step47780⟩, step47781⟩, True.intro⟩, True.intro⟩, step47782⟩, step47783⟩, True.intro⟩, step47784⟩, True.intro⟩, step47785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
