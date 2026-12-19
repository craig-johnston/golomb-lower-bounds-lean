import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25520 : Forces 17 181 12 [1,3,0,9,0,0,0,0,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32caeaa6394834618830c2),(4,p 0x10a0d621356a32baeaa2394834618830c2),(12,p 0x10a0d61d356a32baa9a2394834518828c2),(8,p 0x109ad619316a2eaa689e294824418820c2),(4,p 0x6b5a64b5a8aa289e314a1c318818c2),(2,p 0x1ad68b5ac9a279a294a1c318818c2)] ?_
  decide +kernel

theorem step25521 : Forces 17 181 12 [1,3,11,9,0,0,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step25522 : Forces 17 181 12 [1,3,0,9,11,0,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(110,p 0x8506b0e9ab519657548314418834618830c2),(659,p 0x8506b0e9ab5195d54c8314398834518828c2),(110,p 0x8506b0d9ab5195d54c8314398834518828c2),(110,p 0x7cd6b0c98b51955544731439882c518828c2)] ?_
  decide +kernel

theorem step47106 : Forces 17 181 13 [1,3,0,9,0,11,0,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step47107 : Forces 17 181 13 [1,3,12,9,0,11,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47108 : Forces 17 181 13 [1,3,0,9,12,11,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(192,p 0x42835884d5a8cb2b94730939439c834618830c2),(96,p 0x42835884d5a8caeb94730839439c834618830c2),(97,p 0x42835874d5a8caea92730839439c834618830c2),(384,p 0x42835874d5a8caea92730839439c834518828c2),(96,p 0x42835864c5a8caea92730839439c834518828c2),(193,p 0x1ad6992d6a2a8a239cc1c318818c2)] ?_
  decide +kernel

theorem step83144 : Forces 17 181 15 [1,3,0,9,0,11,12,0,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step83145 : Forces 17 181 15 [1,3,14,9,0,11,12,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step83146 : Forces 17 181 15 [1,3,0,9,14,11,12,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step131151 : Forces 17 181 17 [1,3,0,9,0,11,12,14,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131152 : Forces 17 181 17 [1,3,16,9,0,11,12,14,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(341,p 0x10a0d61b356a325a5029271493111ca40c51862883142),(682,p 0x84d6b0c98b51529281a2948),(113,p 0x84d6b0c98b51525281a2948),(682,p 0x74d6b0c96b51525281a2948),(568,p 0xd6b4c96b50a4a4314a)] ?_
  decide +kernel

theorem step131153 : Forces 17 181 17 [1,3,0,9,16,11,12,14,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step157112 : Forces 17 181 18 [1,3,0,9,0,11,12,14,16,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157113 : Forces 17 181 18 [1,3,17,9,0,11,12,14,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 4 7 9 30 ?_
  decide +kernel

theorem step157114 : Forces 17 181 18 [1,3,0,9,17,11,12,14,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step157115 : Forces 17 181 18 [1,3,0,9,0,11,12,14,16,6,17,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157116 : Forces 17 181 18 [1,3,0,9,0,11,12,14,16,6,0,10,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step131154 : Forces 17 181 17 [1,3,0,9,0,11,12,14,16,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157113⟩, True.intro⟩, step157114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157115⟩, True.intro⟩, step157116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131155 : Forces 17 181 17 [1,3,0,9,0,11,12,14,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step131156 : Forces 17 181 17 [1,3,0,9,0,11,12,14,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step104266 : Forces 17 181 16 [1,3,0,9,0,11,12,14,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131152⟩, True.intro⟩, step131153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131154⟩, True.intro⟩, step131155⟩, True.intro⟩, step131156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83147 : Forces 17 181 15 [1,3,0,9,0,11,12,14,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104266
  decide +kernel

theorem step131157 : Forces 17 181 17 [1,3,0,9,0,11,12,0,14,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131158 : Forces 17 181 17 [1,3,16,9,0,11,12,0,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step131159 : Forces 17 181 17 [1,3,0,9,16,11,12,0,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9994 [(120,p 0x10a0d621416a1ab499310716830a4144a083c718838c2),(482,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(241,p 0x8506b0e9ab50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step131160 : Forces 17 181 17 [1,3,0,9,0,11,12,16,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22d681e39482c518828c2)] ?_
  decide +kernel

theorem step157117 : Forces 17 181 18 [1,3,0,9,0,11,12,0,14,6,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step157118 : Forces 17 181 18 [1,3,17,9,0,11,12,0,14,6,16,10,0,8,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step157119 : Forces 17 181 18 [1,3,0,9,17,11,12,0,14,6,16,10,0,8,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step172499 : Forces 17 181 19 [1,3,0,9,0,11,12,17,14,6,16,10,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step172500 : Forces 17 181 19 [1,3,18,9,0,11,12,17,14,6,16,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step172501 : Forces 17 181 19 [1,3,0,9,18,11,12,17,14,6,16,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 29 ?_
  decide +kernel

theorem step172502 : Forces 17 181 19 [1,3,0,9,0,11,12,17,14,6,16,10,18,8,5,2] [] Required := by
  refine collision 7 9 12 15 31 ?_
  decide +kernel

theorem step157120 : Forces 17 181 18 [1,3,0,9,0,11,12,17,14,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172500⟩, True.intro⟩, step172501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157121 : Forces 17 181 18 [1,3,0,9,0,11,12,0,14,6,16,10,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step131161 : Forces 17 181 17 [1,3,0,9,0,11,12,0,14,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157118⟩, True.intro⟩, step157119⟩, True.intro⟩, True.intro⟩, step157120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131162 : Forces 17 181 17 [1,3,0,9,0,11,12,0,14,6,0,10,16,8,5,2] [] Required := by
  refine priced 10002 [(235,p 0x4272d43169325a0e29062241483c618830c2),(176,p 0x426ad431692e5a0e290622394834618830c2),(58,p 0x3a6ad431692e520e250622394834518828c2),(30,p 0x3a62d431692e520e25061e394834518828c2),(146,p 0x3a62d431692e520e25061e39482c518828c2),(29,p 0x3262d431692e520e25061e39482c518828c2),(30,p 0x3262d431692a520e25061e39482c418820c2),(58,p 0x3262d42d692a4a0e21061e39482c418820c2),(88,p 0x3262d42d692a4a0e21061e314824418820c2),(59,p 0x3262d42d692a4a0e21061e294824418820c2),(88,p 0x3262d42d692a4a0e21061a294824418820c2),(59,p 0xc96b513210716294824418820c2)] ?_
  decide +kernel

theorem step104267 : Forces 17 181 16 [1,3,0,9,0,11,12,0,14,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131158⟩, True.intro⟩, step131159⟩, True.intro⟩, True.intro⟩, step131160⟩, True.intro⟩, True.intro⟩, step131161⟩, True.intro⟩, step131162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83148 : Forces 17 181 15 [1,3,0,9,0,11,12,0,14,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104267
  decide +kernel

theorem step83149 : Forces 17 181 15 [1,3,0,9,0,11,12,0,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 9995 [(426,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(55,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(297,p 0x84d6b0baa420e21061a294824418820c2),(166,p 0x735a55321071a294824418820c2)] ?_
  decide +kernel

theorem step83150 : Forces 17 181 15 [1,3,0,9,0,11,12,0,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67783 : Forces 17 181 14 [1,3,0,9,0,11,12,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83145⟩, True.intro⟩, step83146⟩, True.intro⟩, True.intro⟩, step83147⟩, step83148⟩, True.intro⟩, step83149⟩, True.intro⟩, step83150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47109 : Forces 17 181 13 [1,3,0,9,0,11,12,0,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67783
  decide +kernel

theorem step83151 : Forces 17 181 15 [1,3,0,9,0,11,0,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step83152 : Forces 17 181 15 [1,3,14,9,0,11,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x3e6b5864c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step83153 : Forces 17 181 15 [1,3,0,9,14,11,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131163 : Forces 17 181 17 [1,3,0,9,0,11,14,12,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131164 : Forces 17 181 17 [1,3,16,9,0,11,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step131165 : Forces 17 181 17 [1,3,0,9,16,11,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step131166 : Forces 17 181 17 [1,3,0,9,0,11,14,12,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(263,p 0x8506b109cb50c5a462d02d6722414834618830c2),(351,p 0x42835874d5a862d2316822394834618830c2),(263,p 0x2139ac3262d42d691a314824418820c2),(176,p 0x2135ac3262d42d691a314824418820c2)] ?_
  decide +kernel

theorem step131167 : Forces 17 181 17 [1,3,0,9,0,11,14,12,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step131168 : Forces 17 181 17 [1,3,0,9,0,11,14,12,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step104268 : Forces 17 181 16 [1,3,0,9,0,11,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131164⟩, True.intro⟩, step131165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131166⟩, True.intro⟩, step131167⟩, True.intro⟩, step131168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83154 : Forces 17 181 15 [1,3,0,9,0,11,14,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104268
  decide +kernel

theorem step83155 : Forces 17 181 15 [1,3,0,9,0,11,0,12,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(250,p 0x2141ac4272d4316918b41728e622394834618830c2),(417,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(250,p 0x109cd619316a16b49320e61a314824418820c2),(83,p 0x109ad619316a16b49120e61a314824418820c2),(833,p 0x39ce)] ?_
  decide +kernel

theorem step83156 : Forces 17 181 15 [1,3,0,9,0,11,0,12,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(104,p 0x84d6b0b94941120e61a294824418820c2),(104,p 0x74d6b0b94941120e61a294824418820c2),(105,p 0x74d6b0b9494111ce61a294824418820c2),(104,p 0xd6b4a9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step83157 : Forces 17 181 15 [1,3,0,9,0,11,0,12,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67784 : Forces 17 181 14 [1,3,0,9,0,11,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83152⟩, True.intro⟩, step83153⟩, True.intro⟩, step83154⟩, True.intro⟩, step83155⟩, True.intro⟩, step83156⟩, True.intro⟩, step83157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47110 : Forces 17 181 13 [1,3,0,9,0,11,0,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67784
  decide +kernel

theorem step47111 : Forces 17 181 13 [1,3,0,9,0,11,0,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(152,p 0x42835884e5a862d265728e622394834618830c2),(151,p 0x42835874d5a862d265528e622394834618830c2),(606,p 0x4283586cc5a862d25d524e61e39482c518828c2),(152,p 0x426b5864c5a85ad255120e61a314824418820c2),(454,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step47112 : Forces 17 181 13 [1,3,0,9,0,11,0,0,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 9997 [(281,p 0x42835841ab20d51b6592ce62641483c718838c2),(35,p 0x42835841ab20d51b65728e62241483c718838c2),(210,p 0x42835841ab20d51b65728e622394834618830c2),(35,p 0x42835841ab20d51965728e622394834618830c2),(106,p 0x1cd6974d11ce61a294824418820c2),(175,p 0x1ad6974d11ce61a294824418820c2),(105,p 0x1ad6954511ce61a294824418820c2),(492,p 0x4210)] ?_
  decide +kernel

theorem step47113 : Forces 17 181 13 [1,3,0,9,0,11,0,0,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step25523 : Forces 17 181 12 [1,3,0,9,0,11,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47107⟩, True.intro⟩, step47108⟩, True.intro⟩, step47109⟩, step47110⟩, step47111⟩, True.intro⟩, step47112⟩, True.intro⟩, step47113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47114 : Forces 17 181 13 [1,3,0,9,0,0,11,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step47115 : Forces 17 181 13 [1,3,12,9,0,0,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47116 : Forces 17 181 13 [1,3,0,9,12,0,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(156,p 0x4283588505a8db2620e54a31441883c718838c2),(548,p 0x42835874d5a8cae520e4c8314398834518828c2),(89,p 0x427b5864c5a8cae520e44831439882c518828c2),(15,p 0x42735864c5a8cae520e44731431882c518828c2),(89,p 0x42735864c5a8caa520e44731431882c518828c2),(74,p 0x35ad3262d455321071e318a24418820c2)] ?_
  decide +kernel

theorem step83158 : Forces 17 181 15 [1,3,0,9,0,12,11,0,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step83159 : Forces 17 181 15 [1,3,14,9,0,12,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step83160 : Forces 17 181 15 [1,3,0,9,14,12,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step131169 : Forces 17 181 17 [1,3,0,9,0,12,11,14,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131170 : Forces 17 181 17 [1,3,16,9,0,12,11,14,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step131171 : Forces 17 181 17 [1,3,0,9,16,12,11,14,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step157122 : Forces 17 181 18 [1,3,0,9,0,12,11,14,16,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157123 : Forces 17 181 18 [1,3,17,9,0,12,11,14,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 4 7 9 30 ?_
  decide +kernel

theorem step157124 : Forces 17 181 18 [1,3,0,9,17,12,11,14,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step157125 : Forces 17 181 18 [1,3,0,9,0,12,11,14,16,6,17,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157126 : Forces 17 181 18 [1,3,0,9,0,12,11,14,16,6,0,10,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step131172 : Forces 17 181 17 [1,3,0,9,0,12,11,14,16,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157123⟩, True.intro⟩, step157124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157125⟩, True.intro⟩, step157126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157127 : Forces 17 181 18 [1,3,0,9,0,12,11,14,0,6,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157128 : Forces 17 181 18 [1,3,17,9,0,12,11,14,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step157129 : Forces 17 181 18 [1,3,0,9,17,12,11,14,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step157130 : Forces 17 181 18 [1,3,0,9,0,12,11,14,17,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157131 : Forces 17 181 18 [1,3,0,9,0,12,11,14,0,6,16,10,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step131173 : Forces 17 181 17 [1,3,0,9,0,12,11,14,0,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157128⟩, True.intro⟩, step157129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131174 : Forces 17 181 17 [1,3,0,9,0,12,11,14,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 10002 [(235,p 0x4272d464c4a05a4e29262241483c618830c2),(176,p 0x426ad464b4a05a4e292622394834618830c2),(58,p 0x3a6ad464b4a0524e252622394834518828c2),(30,p 0x3a62d464b4a0524e25261e394834518828c2),(146,p 0x3a62d464b4a0524e25261e39482c518828c2),(29,p 0x3262d464b4a0524e25261e39482c518828c2),(30,p 0x3262d464a4a0524e25261e39482c418820c2),(58,p 0x19316a2e525025271e39482c418820c2),(88,p 0x19316a2e525025271e314824418820c2),(59,p 0x19316a2e525025271e294824418820c2),(88,p 0x19316a2e525025271a294824418820c2),(59,p 0xc96b515252816294824418820c2)] ?_
  decide +kernel

theorem step104269 : Forces 17 181 16 [1,3,0,9,0,12,11,14,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131170⟩, True.intro⟩, step131171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131172⟩, True.intro⟩, step131173⟩, True.intro⟩, step131174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83161 : Forces 17 181 15 [1,3,0,9,0,12,11,14,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104269
  decide +kernel

theorem step83162 : Forces 17 181 15 [1,3,0,9,0,12,11,0,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692e520e25061e39482c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step83163 : Forces 17 181 15 [1,3,0,9,0,12,11,0,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 9995 [(426,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(55,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(297,p 0x84d6b0baa420e21061a294824418820c2),(166,p 0x735a55321071a294824418820c2)] ?_
  decide +kernel

theorem step83164 : Forces 17 181 15 [1,3,0,9,0,12,11,0,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67785 : Forces 17 181 14 [1,3,0,9,0,12,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83159⟩, True.intro⟩, step83160⟩, True.intro⟩, True.intro⟩, step83161⟩, step83162⟩, True.intro⟩, step83163⟩, True.intro⟩, step83164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47117 : Forces 17 181 13 [1,3,0,9,0,12,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67785
  decide +kernel

theorem step83165 : Forces 17 181 15 [1,3,0,9,0,0,11,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83166 : Forces 17 181 15 [1,3,14,9,0,0,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step83167 : Forces 17 181 15 [1,3,0,9,14,0,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step131175 : Forces 17 181 17 [1,3,0,9,0,14,11,12,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131176 : Forces 17 181 17 [1,3,16,9,0,14,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step131177 : Forces 17 181 17 [1,3,0,9,16,14,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step131178 : Forces 17 181 17 [1,3,0,9,0,14,11,12,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22d681e39482c518828c2)] ?_
  decide +kernel

theorem step157132 : Forces 17 181 18 [1,3,0,9,0,14,11,12,0,6,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157133 : Forces 17 181 18 [1,3,17,9,0,14,11,12,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step157134 : Forces 17 181 18 [1,3,0,9,17,14,11,12,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step157135 : Forces 17 181 18 [1,3,0,9,0,14,11,12,17,6,16,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step157136 : Forces 17 181 18 [1,3,0,9,0,14,11,12,0,6,16,10,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step131179 : Forces 17 181 17 [1,3,0,9,0,14,11,12,0,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157133⟩, True.intro⟩, step157134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131180 : Forces 17 181 17 [1,3,0,9,0,14,11,12,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 10002 [(235,p 0x4272d464c4a05a4e29262241483c618830c2),(176,p 0x426ad464b4a05a4e292622394834618830c2),(58,p 0x3a6ad464b4a0524e252622394834518828c2),(30,p 0x3a62d464b4a0524e25261e394834518828c2),(146,p 0x3a62d464b4a0524e25261e39482c518828c2),(29,p 0x3262d464b4a0524e25261e39482c518828c2),(30,p 0x3262d464a4a0524e25261e39482c418820c2),(58,p 0x19316a2e525025271e39482c418820c2),(88,p 0x19316a2e525025271e314824418820c2),(59,p 0x19316a2e525025271e294824418820c2),(88,p 0x19316a2e525025271a294824418820c2),(59,p 0xc96b515252816294824418820c2)] ?_
  decide +kernel

theorem step104270 : Forces 17 181 16 [1,3,0,9,0,14,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131176⟩, True.intro⟩, step131177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131178⟩, True.intro⟩, step131179⟩, True.intro⟩, step131180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83168 : Forces 17 181 15 [1,3,0,9,0,14,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104270
  decide +kernel

theorem step83169 : Forces 17 181 15 [1,3,0,9,0,0,11,12,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step83170 : Forces 17 181 15 [1,3,0,9,0,0,11,12,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 9999 [(569,p 0x2141ac20d58e6a8c98940b49caa2414834618830c2),(81,p 0x10a0d60d6acc96940a49c8a239482c518828c2),(163,p 0x84d6b0b94940949c89a294824418820c2),(81,p 0x735a5ca4a079a294824418820c2),(163,p 0x735a5494a079a294824418820c2)] ?_
  decide +kernel

theorem step83171 : Forces 17 181 15 [1,3,0,9,0,0,11,12,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67786 : Forces 17 181 14 [1,3,0,9,0,0,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83166⟩, True.intro⟩, step83167⟩, step83168⟩, True.intro⟩, True.intro⟩, step83169⟩, True.intro⟩, step83170⟩, True.intro⟩, step83171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47118 : Forces 17 181 13 [1,3,0,9,0,0,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67786
  decide +kernel

theorem step47119 : Forces 17 181 13 [1,3,0,9,0,0,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(556,p 0x4283586cd5a862d25ca41c99e39482c518828c2),(555,p 0x427b586cc5a862d25ca41c99e39482c518828c2),(556,p 0xb5ac318c),(555,p 0x318c)] ?_
  decide +kernel

theorem step47120 : Forces 17 181 13 [1,3,0,9,0,0,11,0,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10003 [(212,p 0x42835841ab20d51b64c41cba641483c718838c2),(63,p 0x42835841ab20d51b64c41caa641483c718838c2),(213,p 0x42835841ab20d51b64c41caa2394834618830c2),(12,p 0x42835839ab1ad51964b41c9a2394834518828c2),(100,p 0x42835835ab1ad5195ca41c8a239482c518828c2),(575,p 0x1ad69544841c796294824318818c2)] ?_
  decide +kernel

theorem step47121 : Forces 17 181 13 [1,3,0,9,0,0,11,0,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step25524 : Forces 17 181 12 [1,3,0,9,0,0,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47115⟩, True.intro⟩, step47116⟩, step47117⟩, True.intro⟩, step47118⟩, step47119⟩, True.intro⟩, step47120⟩, True.intro⟩, step47121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47122 : Forces 17 181 13 [1,3,0,9,0,0,0,11,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa6394834618830c2),(4,p 0x8506b109ab5192d282eaa2394834618830c2),(12,p 0x8506b0e9ab5192d282a9a2394834518828c2),(8,p 0x84d6b0c98b51729282689e294824418820c2),(4,p 0xd6b4c96b50a4a489e314a1c318818c2),(2,p 0x35ad16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step47123 : Forces 17 181 13 [1,3,12,9,0,0,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47124 : Forces 17 181 13 [1,3,0,9,12,0,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(182,p 0x42835874d5a8c989417548314418834618830c2),(727,p 0x42835874d5a8c9694154c8314398834518828c2),(182,p 0x325ad4292922318c1c318818c2)] ?_
  decide +kernel

theorem step83172 : Forces 17 181 15 [1,3,0,9,0,12,0,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step83173 : Forces 17 181 15 [1,3,14,9,0,12,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x3e6b5864c5a8a9294111ce61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step83174 : Forces 17 181 15 [1,3,0,9,14,12,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131181 : Forces 17 181 17 [1,3,0,9,0,12,14,11,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131182 : Forces 17 181 17 [1,3,16,9,0,12,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step131183 : Forces 17 181 17 [1,3,0,9,16,12,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step131184 : Forces 17 181 17 [1,3,0,9,0,12,14,11,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(263,p 0x8506b109cb50c5a462d02d6722414834618830c2),(351,p 0x42835874d5a862d2316822394834618830c2),(263,p 0x2139ac3262d42d691a314824418820c2),(176,p 0x2135ac3262d42d691a314824418820c2)] ?_
  decide +kernel

theorem step131185 : Forces 17 181 17 [1,3,0,9,0,12,14,11,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step131186 : Forces 17 181 17 [1,3,0,9,0,12,14,11,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step104271 : Forces 17 181 16 [1,3,0,9,0,12,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131182⟩, True.intro⟩, step131183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131184⟩, True.intro⟩, step131185⟩, True.intro⟩, step131186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83175 : Forces 17 181 15 [1,3,0,9,0,12,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104271
  decide +kernel

theorem step83176 : Forces 17 181 15 [1,3,0,9,0,12,0,11,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(250,p 0x2141ac4272d4316918b41728e622394834618830c2),(417,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(250,p 0x109cd619316a16b49320e61a314824418820c2),(83,p 0x109ad619316a16b49120e61a314824418820c2),(833,p 0x39ce)] ?_
  decide +kernel

theorem step83177 : Forces 17 181 15 [1,3,0,9,0,12,0,11,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(104,p 0x84d6b0b94941120e61a294824418820c2),(104,p 0x74d6b0b94941120e61a294824418820c2),(105,p 0x74d6b0b9494111ce61a294824418820c2),(104,p 0xd6b4a9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step83178 : Forces 17 181 15 [1,3,0,9,0,12,0,11,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67787 : Forces 17 181 14 [1,3,0,9,0,12,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83173⟩, True.intro⟩, step83174⟩, True.intro⟩, step83175⟩, True.intro⟩, step83176⟩, True.intro⟩, step83177⟩, True.intro⟩, step83178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47125 : Forces 17 181 13 [1,3,0,9,0,12,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67787
  decide +kernel

theorem step83179 : Forces 17 181 15 [1,3,0,9,0,0,12,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83180 : Forces 17 181 15 [1,3,14,9,0,0,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step83181 : Forces 17 181 15 [1,3,0,9,14,0,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step131187 : Forces 17 181 17 [1,3,0,9,0,14,12,11,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131188 : Forces 17 181 17 [1,3,16,9,0,14,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(667,p 0x84e6b0c98b517292814938f18a40a51852882942),(666,p 0x84d6b0c98b51529281a2948),(1334,p 0x39ad325ad42929162948)] ?_
  decide +kernel

theorem step131189 : Forces 17 181 17 [1,3,0,9,16,14,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step131190 : Forces 17 181 17 [1,3,0,9,0,14,12,11,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22d681e39482c518828c2)] ?_
  decide +kernel

theorem step131191 : Forces 17 181 17 [1,3,0,9,0,14,12,11,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step131192 : Forces 17 181 17 [1,3,0,9,0,14,12,11,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step104272 : Forces 17 181 16 [1,3,0,9,0,14,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131188⟩, True.intro⟩, step131189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131190⟩, True.intro⟩, step131191⟩, True.intro⟩, step131192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83182 : Forces 17 181 15 [1,3,0,9,0,14,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104272
  decide +kernel

theorem step83183 : Forces 17 181 15 [1,3,0,9,0,0,12,11,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step83184 : Forces 17 181 15 [1,3,0,9,0,0,12,11,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 9999 [(569,p 0x2141ac20d58e6a8c98940b49caa2414834618830c2),(81,p 0x10a0d60d6acc96940a49c8a239482c518828c2),(163,p 0x84d6b0b94940949c89a294824418820c2),(81,p 0x735a5ca4a079a294824418820c2),(163,p 0x735a5494a079a294824418820c2)] ?_
  decide +kernel

theorem step83185 : Forces 17 181 15 [1,3,0,9,0,0,12,11,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67788 : Forces 17 181 14 [1,3,0,9,0,0,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83180⟩, True.intro⟩, step83181⟩, step83182⟩, True.intro⟩, True.intro⟩, step83183⟩, True.intro⟩, step83184⟩, True.intro⟩, step83185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47126 : Forces 17 181 13 [1,3,0,9,0,0,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67788
  decide +kernel

theorem step47127 : Forces 17 181 13 [1,3,0,9,0,0,0,11,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(103,p 0x42835874d5a862d231682aaa2394834618830c2),(309,p 0x42835874d5a862d231682aaa2394834518828c2),(103,p 0x4283586cc5a862d231682aaa2394834518828c2),(413,p 0x4283586cc5a862d231682a99e31482c518828c2),(103,p 0x42835864c5a862d231682a99e31482c518828c2)] ?_
  decide +kernel

theorem step47128 : Forces 17 181 13 [1,3,0,9,0,0,0,11,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10000 [(565,p 0x42835841ab1cd51931282eaa2414834618830c2),(113,p 0x109cd6192d282a89e31482c518828c2),(226,p 0x109ad61729282689e294824418820c2),(282,p 0x1ad6894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step47129 : Forces 17 181 13 [1,3,0,9,0,0,0,11,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa6394834618830c2),(4,p 0x109ab5192d282eaa2394834618830c2),(12,p 0xe9ab5192d282a9a2394834518828c2),(8,p 0xc98b51729282689e294824418820c2),(4,p 0xc96b50a4a489e314a1c318818c2),(2,p 0x16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step25525 : Forces 17 181 12 [1,3,0,9,0,0,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47123⟩, True.intro⟩, step47124⟩, step47125⟩, step47126⟩, True.intro⟩, step47127⟩, True.intro⟩, step47128⟩, True.intro⟩, step47129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25526 : Forces 17 181 12 [1,3,0,9,0,0,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 714 [(7,p 0x8506b10a0b50e5a4cb2ba641483c718838c2),(3,p 0x8506b109cb50d5a4caeaa2394834618830c2),(4,p 0x8506b0e9ab50c5a4caea9e394834618830c2),(53,p 0x8506b0d98b50c5a4baa99e39482c518828c2),(7,p 0x74d6b0c98b50c5a4aa279a294824418820c2),(1,p 0xd6b4c98b50b5a49a279a294824418820c2)] ?_
  decide +kernel

theorem step25527 : Forces 17 181 12 [1,3,0,9,0,0,0,0,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x8506b0835641aa32cb2aa241483c618830c2),(1,p 0xaa279a294a1c318818c2)] ?_
  decide +kernel

theorem step25528 : Forces 17 181 12 [1,3,0,9,0,0,0,0,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32caeaa6394834618830c2),(4,p 0x21356a32baeaa2394834618830c2),(12,p 0x1d356a32baa9a2394834518828c2),(8,p 0x19316a2eaa689e294824418820c2),(4,p 0x64b5a8aa289e314a1c318818c2),(2,p 0xb5ac9a279a294a1c318818c2)] ?_
  decide +kernel

theorem step10381 : Forces 17 181 11 [1,3,0,9,0,0,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step25520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25521⟩, True.intro⟩, step25522⟩, step25523⟩, step25524⟩, step25525⟩, step25526⟩, True.intro⟩, step25527⟩, True.intro⟩, step25528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10382 : Forces 17 181 11 [1,3,0,9,0,0,0,0,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 10003 [(47,p 0x861416a36caebaa494834618830c2),(28,p 0x861416a36caeaa2394834618830c2),(392,p 0x85d356a32baa9a2394834518828c2),(121,p 0x85d356a2ebaa8a239482c518828c2),(280,p 0x759316a2eaa689e314824418820c2),(122,p 0x759316a2eaa289e314824418820c2),(280,p 0x6d9316a2eaa289e294824418820c2),(93,p 0x172d6a2a89e6962948)] ?_
  decide +kernel

theorem step10383 : Forces 17 181 11 [1,3,0,0,9,0,0,0,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a32caea92628f34618830c2),(4,p 0x21861356a32baea90628f34618830c2),(12,p 0x2185d356a32baa990628f34518828c2),(8,p 0x216d9316a2eaa688e628b24418820c2),(4,p 0x1b6592d6a2a8a278c62891c318818c2),(2,p 0x1b64b5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step10384 : Forces 17 181 11 [1,3,10,0,9,0,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

theorem step10385 : Forces 17 181 11 [1,3,0,10,9,0,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10004 [(12,p 0x10c30a0b51d6595ca31449883c718838c2),(13,p 0x10c309cb5196575ca31449883c718838c2),(50,p 0x10c309ab519657548314398834618830c2),(62,p 0x10c309ab5195d7548314398834618830c2),(50,p 0x10c2e9ab5195d74c8314398834618830c2),(611,p 0x10c2e9ab5195d54c8314398834518828c2),(87,p 0x10b6c98b5195d544831439882c518828c2),(88,p 0x10b6c98b5175d544731439882c518828c2)] ?_
  decide +kernel

end Pure17L181
