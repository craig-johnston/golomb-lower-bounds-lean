import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6114 : Forces 15 137 11 [1,3,0,8,0,0,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c9a2394834518828c2),(2,p 0x3ae96b51754941c89e314824418820c2),(2,p 0x3a5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step6115 : Forces 15 137 11 [1,3,10,8,0,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(71,p 0x1d74e5a8cae520e4d11ca40c51862883142),(638,p 0x1d74e5a8cae520e4d11ca40c51852882942),(71,p 0x1d74e5a8baa520e4d11ca40c51852882942),(142,p 0x3ac96b5154c941c7962948),(355,p 0x3ab96b5154c941c7962948),(71,p 0x3ab96b51544841c7962948),(70,p 0x3ab96b51521081e294a),(71,p 0x3ab96b51321081e294a)] ?_
  decide +kernel

theorem step6116 : Forces 15 137 11 [1,3,0,8,10,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d74e5a8cae520e4c8314398834518828c2),(527,p 0x1d74d5a8baa520e4c831439882c518828c2),(526,p 0xc6304a52)] ?_
  decide +kernel

theorem step14166 : Forces 15 137 12 [1,3,0,8,0,10,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14167 : Forces 15 137 12 [1,3,11,8,0,10,9,0,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step14168 : Forces 15 137 12 [1,3,0,8,11,10,9,0,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step25270 : Forces 15 137 13 [1,3,0,8,0,10,9,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25271 : Forces 15 137 13 [1,3,12,8,0,10,9,11,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step25272 : Forces 15 137 13 [1,3,0,8,12,10,9,11,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step25273 : Forces 15 137 13 [1,3,0,8,0,10,9,11,12,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25274 : Forces 15 137 13 [1,3,0,8,0,10,9,11,0,6,12,0,5,2] [] Required := by
  refine priced 5002 [(399,p 0x74e62c731464b4a0524e252622394834518828c2),(92,p 0x74e62c73145cb4a0524e25261e31482c418820c2),(61,p 0x73185494a0294a24418820c2)] ?_
  decide +kernel

theorem step25275 : Forces 15 137 13 [1,3,0,8,0,10,9,11,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14169 : Forces 15 137 12 [1,3,0,8,0,10,9,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25271⟩, True.intro⟩, step25272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25273⟩, True.intro⟩, step25274⟩, step25275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25276 : Forces 15 137 13 [1,3,0,8,0,10,9,0,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25277 : Forces 15 137 13 [1,3,12,8,0,10,9,0,11,6,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step25278 : Forces 15 137 13 [1,3,0,8,12,10,9,0,11,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25279 : Forces 15 137 13 [1,3,0,8,0,10,9,12,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25280 : Forces 15 137 13 [1,3,0,8,0,10,9,0,11,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25281 : Forces 15 137 13 [1,3,0,8,0,10,9,0,11,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14170 : Forces 15 137 12 [1,3,0,8,0,10,9,0,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25277⟩, True.intro⟩, step25278⟩, True.intro⟩, True.intro⟩, step25279⟩, True.intro⟩, True.intro⟩, step25280⟩, step25281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14171 : Forces 15 137 12 [1,3,0,8,0,10,9,0,0,6,11,0,5,2] [] Required := by
  refine priced 5000 [(45,p 0xe9cc58e628eae5a0e290622394834618830c2),(374,p 0xe9cc58e628cae520e250622394834518828c2),(90,p 0xe9cc58c628baa4a0e21061a294824418820c2),(30,p 0x1cc6154c841c294a24418820c2)] ?_
  decide +kernel

theorem step25282 : Forces 15 137 13 [1,3,0,8,0,10,9,0,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25283 : Forces 15 137 13 [1,3,12,8,0,10,9,0,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25284 : Forces 15 137 13 [1,3,0,8,12,10,9,0,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d46572907148308414420834618830c2),(454,p 0x1d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step33113 : Forces 15 137 14 [1,3,0,8,0,10,9,12,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33114 : Forces 15 137 14 [1,3,13,8,0,10,9,12,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33115 : Forces 15 137 14 [1,3,0,8,13,10,9,12,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33116 : Forces 15 137 14 [1,3,0,8,0,10,9,12,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33117 : Forces 15 137 14 [1,3,0,8,0,10,9,12,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step25285 : Forces 15 137 13 [1,3,0,8,0,10,9,12,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33114⟩, True.intro⟩, step33115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33116⟩, True.intro⟩, step33117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25286 : Forces 15 137 13 [1,3,0,8,0,10,9,0,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25287 : Forces 15 137 13 [1,3,0,8,0,10,9,0,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14172 : Forces 15 137 12 [1,3,0,8,0,10,9,0,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25283⟩, True.intro⟩, step25284⟩, True.intro⟩, True.intro⟩, step25285⟩, step25286⟩, True.intro⟩, step25287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6117 : Forces 15 137 11 [1,3,0,8,0,10,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14167⟩, True.intro⟩, step14168⟩, True.intro⟩, True.intro⟩, step14169⟩, step14170⟩, True.intro⟩, step14171⟩, step14172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6118 : Forces 15 137 11 [1,3,0,8,0,0,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(376,p 0x1d74e5a8c96940a49caa239482c518828c2),(516,p 0x1d74e5a8b94940a49c9a239482c518828c2),(47,p 0x1d74d5a8b94940a49c89e314824418820c2),(282,p 0x1d64b5a8a94940949c89a294824418820c2),(94,p 0xc630318c)] ?_
  decide +kernel

theorem step14173 : Forces 15 137 12 [1,3,0,8,0,0,9,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14174 : Forces 15 137 12 [1,3,11,8,0,0,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0xeba62d42d692a4a0e44f18a40a51852882942),(715,p 0x1d64b5a85ad254941c79a2948),(714,p 0x1d5cb5a85ad24c841c79a2948)] ?_
  decide +kernel

theorem step14175 : Forces 15 137 12 [1,3,0,8,11,0,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xeba72d439692e5a0e549314418834618830c2),(151,p 0xeba72d431692e520e4c831439882c518828c2),(303,p 0xeba72d431692a520e4c831439882c518828c2),(455,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step25288 : Forces 15 137 13 [1,3,0,8,0,11,9,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25289 : Forces 15 137 13 [1,3,12,8,0,11,9,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25290 : Forces 15 137 13 [1,3,0,8,12,11,9,0,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step25291 : Forces 15 137 13 [1,3,0,8,0,11,9,12,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25292 : Forces 15 137 13 [1,3,0,8,0,11,9,0,10,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step33118 : Forces 15 137 14 [1,3,0,8,0,11,9,0,10,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33119 : Forces 15 137 14 [1,3,13,8,0,11,9,0,10,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33120 : Forces 15 137 14 [1,3,0,8,13,11,9,0,10,6,0,12,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step37536 : Forces 15 137 15 [1,3,0,8,0,11,9,13,10,6,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37537 : Forces 15 137 15 [1,3,14,8,0,11,9,13,10,6,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step37538 : Forces 15 137 15 [1,3,0,8,14,11,9,13,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step37539 : Forces 15 137 15 [1,3,0,8,0,11,9,13,10,6,14,12,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step33121 : Forces 15 137 14 [1,3,0,8,0,11,9,13,10,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step37536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37537⟩, True.intro⟩, step37538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33122 : Forces 15 137 14 [1,3,0,8,0,11,9,0,10,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step25293 : Forces 15 137 13 [1,3,0,8,0,11,9,0,10,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33119⟩, True.intro⟩, step33120⟩, True.intro⟩, True.intro⟩, step33121⟩, True.intro⟩, True.intro⟩, step33122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14176 : Forces 15 137 12 [1,3,0,8,0,11,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25289⟩, True.intro⟩, step25290⟩, True.intro⟩, True.intro⟩, step25291⟩, True.intro⟩, True.intro⟩, step25292⟩, step25293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14177 : Forces 15 137 12 [1,3,0,8,0,0,9,11,10,6,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0x75d396a18b48b5a0aa239482c518828c2),(2,p 0x3ae9ab50b5a4aa239482c518828c2),(3,p 0x1d5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step14178 : Forces 15 137 12 [1,3,0,8,0,0,9,0,10,6,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0xe9cc58e62873125cb41caa2394834518828c2),(157,p 0xe9cc58e62873125ca41c9a2394834518828c2),(498,p 0xe9cc58e62863125ca41c9a2394834518828c2),(105,p 0xe9cc58e62863125ca41c99e394834518828c2),(52,p 0xe9cc58e62863125ca41c99e39482c518828c2),(235,p 0x3a631654941c89a294824418820c2)] ?_
  decide +kernel

theorem step14179 : Forces 15 137 12 [1,3,0,8,0,0,9,0,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6119 : Forces 15 137 11 [1,3,0,8,0,0,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14174⟩, True.intro⟩, step14175⟩, step14176⟩, True.intro⟩, step14177⟩, True.intro⟩, True.intro⟩, step14178⟩, step14179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6120 : Forces 15 137 11 [1,3,0,8,0,0,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 10001 [(159,p 0x1d398b1cc5195cb41caa2394834518828c2),(555,p 0x1d398b1cc5195ca41c9a2394834518828c2),(159,p 0x1d398b1cc5175ca41c99e39482c518828c2),(159,p 0x1d398b18c51754941c89e294824418820c2),(79,p 0x3a631655121071e294a24418820c2)] ?_
  decide +kernel

theorem step14180 : Forces 15 137 12 [1,3,0,8,0,0,9,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c9a2394834518828c2),(2,p 0xe96b51754941c89e314824418820c2),(2,p 0x5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14181 : Forces 15 137 12 [1,3,11,8,0,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step14182 : Forces 15 137 12 [1,3,0,8,11,0,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8cae520e4c8314398834518828c2),(1,p 0x74e5a8baa520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step25294 : Forces 15 137 13 [1,3,0,8,0,11,9,0,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25295 : Forces 15 137 13 [1,3,12,8,0,11,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25296 : Forces 15 137 13 [1,3,0,8,12,11,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step33123 : Forces 15 137 14 [1,3,0,8,0,11,9,12,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33124 : Forces 15 137 14 [1,3,13,8,0,11,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33125 : Forces 15 137 14 [1,3,0,8,13,11,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step37540 : Forces 15 137 15 [1,3,0,8,0,11,9,12,13,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37541 : Forces 15 137 15 [1,3,14,8,0,11,9,12,13,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37542 : Forces 15 137 15 [1,3,0,8,14,11,9,12,13,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step37543 : Forces 15 137 15 [1,3,0,8,0,11,9,12,13,6,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step33126 : Forces 15 137 14 [1,3,0,8,0,11,9,12,13,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37541⟩, True.intro⟩, step37542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33127 : Forces 15 137 14 [1,3,0,8,0,11,9,12,0,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25297 : Forces 15 137 13 [1,3,0,8,0,11,9,12,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33124⟩, True.intro⟩, step33125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33126⟩, True.intro⟩, step33127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33128 : Forces 15 137 14 [1,3,0,8,0,11,9,0,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33129 : Forces 15 137 14 [1,3,13,8,0,11,9,0,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33130 : Forces 15 137 14 [1,3,0,8,13,11,9,0,12,6,0,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step37544 : Forces 15 137 15 [1,3,0,8,0,11,9,13,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37545 : Forces 15 137 15 [1,3,14,8,0,11,9,13,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37546 : Forces 15 137 15 [1,3,0,8,14,11,9,13,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step37547 : Forces 15 137 15 [1,3,0,8,0,11,9,13,12,6,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step33131 : Forces 15 137 14 [1,3,0,8,0,11,9,13,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37545⟩, True.intro⟩, step37546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33132 : Forces 15 137 14 [1,3,0,8,0,11,9,0,12,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25298 : Forces 15 137 13 [1,3,0,8,0,11,9,0,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33129⟩, True.intro⟩, step33130⟩, True.intro⟩, True.intro⟩, step33131⟩, True.intro⟩, True.intro⟩, step33132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25299 : Forces 15 137 13 [1,3,0,8,0,11,9,0,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14183 : Forces 15 137 12 [1,3,0,8,0,11,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25295⟩, True.intro⟩, step25296⟩, True.intro⟩, True.intro⟩, step25297⟩, step25298⟩, True.intro⟩, step25299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25300 : Forces 15 137 13 [1,3,0,8,0,0,9,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step25301 : Forces 15 137 13 [1,3,12,8,0,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25302 : Forces 15 137 13 [1,3,0,8,12,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step33133 : Forces 15 137 14 [1,3,0,8,0,12,9,11,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33134 : Forces 15 137 14 [1,3,13,8,0,12,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33135 : Forces 15 137 14 [1,3,0,8,13,12,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step37548 : Forces 15 137 15 [1,3,0,8,0,12,9,11,13,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37549 : Forces 15 137 15 [1,3,14,8,0,12,9,11,13,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37550 : Forces 15 137 15 [1,3,0,8,14,12,9,11,13,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad22c518828c2)] ?_
  decide +kernel

theorem step37551 : Forces 15 137 15 [1,3,0,8,0,12,9,11,13,6,14,10,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step33136 : Forces 15 137 14 [1,3,0,8,0,12,9,11,13,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37549⟩, True.intro⟩, step37550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33137 : Forces 15 137 14 [1,3,0,8,0,12,9,11,0,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25303 : Forces 15 137 13 [1,3,0,8,0,12,9,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33134⟩, True.intro⟩, step33135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33136⟩, True.intro⟩, step33137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33138 : Forces 15 137 14 [1,3,0,8,0,0,9,11,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step33139 : Forces 15 137 14 [1,3,13,8,0,0,9,11,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33140 : Forces 15 137 14 [1,3,0,8,13,0,9,11,12,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step37552 : Forces 15 137 15 [1,3,0,8,0,13,9,11,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37553 : Forces 15 137 15 [1,3,14,8,0,13,9,11,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37554 : Forces 15 137 15 [1,3,0,8,14,13,9,11,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step37555 : Forces 15 137 15 [1,3,0,8,0,13,9,11,12,6,14,10,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step33141 : Forces 15 137 14 [1,3,0,8,0,13,9,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37553⟩, True.intro⟩, step37554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33142 : Forces 15 137 14 [1,3,0,8,0,0,9,11,12,6,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step25304 : Forces 15 137 13 [1,3,0,8,0,0,9,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33139⟩, True.intro⟩, step33140⟩, step33141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25305 : Forces 15 137 13 [1,3,0,8,0,0,9,11,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14184 : Forces 15 137 12 [1,3,0,8,0,0,9,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25301⟩, True.intro⟩, step25302⟩, step25303⟩, True.intro⟩, True.intro⟩, step25304⟩, True.intro⟩, step25305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14185 : Forces 15 137 12 [1,3,0,8,0,0,9,0,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14186 : Forces 15 137 12 [1,3,0,8,0,0,9,0,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6121 : Forces 15 137 11 [1,3,0,8,0,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14181⟩, True.intro⟩, step14182⟩, step14183⟩, True.intro⟩, step14184⟩, step14185⟩, True.intro⟩, step14186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2575 : Forces 15 137 10 [1,3,0,8,0,0,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6115⟩, True.intro⟩, step6116⟩, step6117⟩, True.intro⟩, step6118⟩, step6119⟩, True.intro⟩, step6120⟩, step6121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6122 : Forces 15 137 11 [1,3,0,8,0,0,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a9a2394834518828c2),(2,p 0x3ae96b51729282689e314824418820c2),(2,p 0x3a5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step6123 : Forces 15 137 11 [1,3,10,8,0,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(745,p 0x1d74e5a8c9694154d11ca40c51852882942),(106,p 0x1d74e5a8b94941344d18a40a51852882942),(213,p 0x3ab96b51529282279a2948),(106,p 0x3ab96b5152928227962948),(213,p 0x3a5ad65494a089e294a)] ?_
  decide +kernel

theorem step6124 : Forces 15 137 11 [1,3,0,8,10,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c8314398834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step14187 : Forces 15 137 12 [1,3,0,8,0,10,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14188 : Forces 15 137 12 [1,3,11,8,0,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(519,p 0xeba72d464b4a0a9473111ca40c51862883142),(130,p 0x1d74e5a8b94941120e61a3148),(909,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step14189 : Forces 15 137 12 [1,3,0,8,11,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(341,p 0xeba72d464b4a0a94730939441c834618830c2),(114,p 0xeba72d464b4a0a92730839439c834618830c2),(340,p 0xeba72d464b4a0a92730839439c834518828c2),(114,p 0x75d396a325a5054939841ca34518828c2)] ?_
  decide +kernel

theorem step25306 : Forces 15 137 13 [1,3,0,8,0,10,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25307 : Forces 15 137 13 [1,3,12,8,0,10,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step25308 : Forces 15 137 13 [1,3,0,8,12,10,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step25309 : Forces 15 137 13 [1,3,0,8,0,10,11,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step25310 : Forces 15 137 13 [1,3,0,8,0,10,11,9,0,6,12,0,5,2] [] Required := by
  refine priced 5002 [(399,p 0x74e62c731464b4a0524e252622394834518828c2),(92,p 0x74e62c73145cb4a0524e25261e31482c418820c2),(61,p 0x73185494a0294a24418820c2)] ?_
  decide +kernel

theorem step33143 : Forces 15 137 14 [1,3,0,8,0,10,11,9,0,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33144 : Forces 15 137 14 [1,3,13,8,0,10,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33145 : Forces 15 137 14 [1,3,0,8,13,10,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step33146 : Forces 15 137 14 [1,3,0,8,0,10,11,9,13,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step33147 : Forces 15 137 14 [1,3,0,8,0,10,11,9,0,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step25311 : Forces 15 137 13 [1,3,0,8,0,10,11,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33144⟩, True.intro⟩, step33145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33146⟩, True.intro⟩, step33147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14190 : Forces 15 137 12 [1,3,0,8,0,10,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25307⟩, True.intro⟩, step25308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25309⟩, True.intro⟩, step25310⟩, step25311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25312 : Forces 15 137 13 [1,3,0,8,0,10,0,9,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step25313 : Forces 15 137 13 [1,3,12,8,0,10,0,9,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step25314 : Forces 15 137 13 [1,3,0,8,12,10,0,9,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step25315 : Forces 15 137 13 [1,3,0,8,0,10,12,9,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25316 : Forces 15 137 13 [1,3,0,8,0,10,0,9,11,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step25317 : Forces 15 137 13 [1,3,0,8,0,10,0,9,11,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step14191 : Forces 15 137 12 [1,3,0,8,0,10,0,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25313⟩, True.intro⟩, step25314⟩, True.intro⟩, step25315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25316⟩, step25317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14192 : Forces 15 137 12 [1,3,0,8,0,10,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cc58e628c96941524e622394834518828c2),(527,p 0xe9cc58e628b96941524e61e31482c518828c2)] ?_
  decide +kernel

theorem step25318 : Forces 15 137 13 [1,3,0,8,0,10,0,9,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25319 : Forces 15 137 13 [1,3,12,8,0,10,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25320 : Forces 15 137 13 [1,3,0,8,12,10,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33148 : Forces 15 137 14 [1,3,0,8,0,10,12,9,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33149 : Forces 15 137 14 [1,3,13,8,0,10,12,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33150 : Forces 15 137 14 [1,3,0,8,13,10,12,9,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33151 : Forces 15 137 14 [1,3,0,8,0,10,12,9,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step33152 : Forces 15 137 14 [1,3,0,8,0,10,12,9,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step25321 : Forces 15 137 13 [1,3,0,8,0,10,12,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33149⟩, True.intro⟩, step33150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33151⟩, True.intro⟩, step33152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25322 : Forces 15 137 13 [1,3,0,8,0,10,0,9,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25323 : Forces 15 137 13 [1,3,0,8,0,10,0,9,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14193 : Forces 15 137 12 [1,3,0,8,0,10,0,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25319⟩, True.intro⟩, step25320⟩, True.intro⟩, step25321⟩, True.intro⟩, step25322⟩, True.intro⟩, step25323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6125 : Forces 15 137 11 [1,3,0,8,0,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14188⟩, True.intro⟩, step14189⟩, True.intro⟩, step14190⟩, True.intro⟩, step14191⟩, True.intro⟩, step14192⟩, step14193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6126 : Forces 15 137 11 [1,3,0,8,0,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d74e5a8c96940a49caa239482c518828c2),(1,p 0x1d74e5a8b96940a49c9a239482c518828c2),(1,p 0x1d74e5a8b94940a49c9a239482c518828c2),(1,p 0x1d64b5a8a94940949c89a294824418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step14194 : Forces 15 137 12 [1,3,0,8,0,0,0,9,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a9a2394834518828c2),(2,p 0xeba5ad42d692689e314824418820c2),(2,p 0x74b5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step14195 : Forces 15 137 12 [1,3,11,8,0,0,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step14196 : Forces 15 137 12 [1,3,0,8,11,0,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step14197 : Forces 15 137 12 [1,3,0,8,0,11,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 9999 [(286,p 0xeba72d4396918b41728e626414834618830c2),(47,p 0xeba72d4396918b41528e622394834618830c2),(381,p 0xeba72d4316916b41528e62239482c518828c2),(429,p 0x3ab96b5111ce61a294824418820c2)] ?_
  decide +kernel

theorem step14198 : Forces 15 137 12 [1,3,0,8,0,0,11,9,10,6,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0x75d396a18b48b5a0aa239482c518828c2),(2,p 0x3ae9ab50b5a4aa239482c518828c2),(3,p 0x1d5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step14199 : Forces 15 137 12 [1,3,0,8,0,0,0,9,10,6,11,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x74e62c731439892aaa6414834618830c2),(164,p 0x74e62c731431892a9a2394834518828c2),(164,p 0x74e62c731431892a99e394834518828c2),(164,p 0x3a7316398a2a99e39482c518828c2),(109,p 0x3a7316318a2a99e39482c518828c2),(55,p 0x3a7316318a2a99e394824418820c2),(328,p 0x1d398b2689a314824418820c2),(163,p 0x318c1e318c)] ?_
  decide +kernel

theorem step14200 : Forces 15 137 12 [1,3,0,8,0,0,0,9,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6127 : Forces 15 137 11 [1,3,0,8,0,0,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14195⟩, True.intro⟩, step14196⟩, step14197⟩, step14198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14199⟩, step14200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6128 : Forces 15 137 11 [1,3,0,8,0,0,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d398b1cc5192d282a9a2394834518828c2),(527,p 0x1d398b1cc5172d282a99e31482c518828c2)] ?_
  decide +kernel

theorem step14201 : Forces 15 137 12 [1,3,0,8,0,0,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step14202 : Forces 15 137 12 [1,3,11,8,0,0,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step14203 : Forces 15 137 12 [1,3,0,8,11,0,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10001 [(142,p 0x74e5a8c969415548314418834618830c2),(518,p 0x74e5a8c9694154c8314398834518828c2),(283,p 0x74e5a8b9494154c831439882c518828c2),(95,p 0x2e5ad454a4a089e318a24418820c2)] ?_
  decide +kernel

theorem step25324 : Forces 15 137 13 [1,3,0,8,0,11,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25325 : Forces 15 137 13 [1,3,12,8,0,11,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25326 : Forces 15 137 13 [1,3,0,8,12,11,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33153 : Forces 15 137 14 [1,3,0,8,0,11,12,9,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33154 : Forces 15 137 14 [1,3,13,8,0,11,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33155 : Forces 15 137 14 [1,3,0,8,13,11,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step37556 : Forces 15 137 15 [1,3,0,8,0,11,12,9,13,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37557 : Forces 15 137 15 [1,3,14,8,0,11,12,9,13,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37558 : Forces 15 137 15 [1,3,0,8,14,11,12,9,13,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step37559 : Forces 15 137 15 [1,3,0,8,0,11,12,9,13,6,14,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step33156 : Forces 15 137 14 [1,3,0,8,0,11,12,9,13,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37557⟩, True.intro⟩, step37558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33157 : Forces 15 137 14 [1,3,0,8,0,11,12,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step25327 : Forces 15 137 13 [1,3,0,8,0,11,12,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33154⟩, True.intro⟩, step33155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33156⟩, True.intro⟩, step33157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33158 : Forces 15 137 14 [1,3,0,8,0,11,0,9,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33159 : Forces 15 137 14 [1,3,13,8,0,11,0,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33160 : Forces 15 137 14 [1,3,0,8,13,11,0,9,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step37560 : Forces 15 137 15 [1,3,0,8,0,11,13,9,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37561 : Forces 15 137 15 [1,3,14,8,0,11,13,9,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37562 : Forces 15 137 15 [1,3,0,8,14,11,13,9,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step37563 : Forces 15 137 15 [1,3,0,8,0,11,13,9,12,6,14,10,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step33161 : Forces 15 137 14 [1,3,0,8,0,11,13,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37561⟩, True.intro⟩, step37562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33162 : Forces 15 137 14 [1,3,0,8,0,11,0,9,12,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step25328 : Forces 15 137 13 [1,3,0,8,0,11,0,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33159⟩, True.intro⟩, step33160⟩, True.intro⟩, step33161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25329 : Forces 15 137 13 [1,3,0,8,0,11,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14204 : Forces 15 137 12 [1,3,0,8,0,11,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25325⟩, True.intro⟩, step25326⟩, True.intro⟩, step25327⟩, True.intro⟩, step25328⟩, True.intro⟩, step25329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25330 : Forces 15 137 13 [1,3,0,8,0,0,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step25331 : Forces 15 137 13 [1,3,12,8,0,0,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25332 : Forces 15 137 13 [1,3,0,8,12,0,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step33163 : Forces 15 137 14 [1,3,0,8,0,12,11,9,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33164 : Forces 15 137 14 [1,3,13,8,0,12,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33165 : Forces 15 137 14 [1,3,0,8,13,12,11,9,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step37564 : Forces 15 137 15 [1,3,0,8,0,12,11,9,13,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37565 : Forces 15 137 15 [1,3,14,8,0,12,11,9,13,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37566 : Forces 15 137 15 [1,3,0,8,14,12,11,9,13,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step37567 : Forces 15 137 15 [1,3,0,8,0,12,11,9,13,6,14,10,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step33166 : Forces 15 137 14 [1,3,0,8,0,12,11,9,13,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37565⟩, True.intro⟩, step37566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33167 : Forces 15 137 14 [1,3,0,8,0,12,11,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step25333 : Forces 15 137 13 [1,3,0,8,0,12,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33164⟩, True.intro⟩, step33165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33166⟩, True.intro⟩, step33167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33168 : Forces 15 137 14 [1,3,0,8,0,0,11,9,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step33169 : Forces 15 137 14 [1,3,13,8,0,0,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33170 : Forces 15 137 14 [1,3,0,8,13,0,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step37568 : Forces 15 137 15 [1,3,0,8,0,13,11,9,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37569 : Forces 15 137 15 [1,3,14,8,0,13,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37570 : Forces 15 137 15 [1,3,0,8,14,13,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step37571 : Forces 15 137 15 [1,3,0,8,0,13,11,9,12,6,14,10,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step33171 : Forces 15 137 14 [1,3,0,8,0,13,11,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37569⟩, True.intro⟩, step37570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33172 : Forces 15 137 14 [1,3,0,8,0,0,11,9,12,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step25334 : Forces 15 137 13 [1,3,0,8,0,0,11,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33169⟩, True.intro⟩, step33170⟩, step33171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25335 : Forces 15 137 13 [1,3,0,8,0,0,11,9,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14205 : Forces 15 137 12 [1,3,0,8,0,0,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25331⟩, True.intro⟩, step25332⟩, step25333⟩, True.intro⟩, True.intro⟩, step25334⟩, True.intro⟩, step25335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14206 : Forces 15 137 12 [1,3,0,8,0,0,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14207 : Forces 15 137 12 [1,3,0,8,0,0,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6129 : Forces 15 137 11 [1,3,0,8,0,0,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14202⟩, True.intro⟩, step14203⟩, step14204⟩, step14205⟩, True.intro⟩, step14206⟩, True.intro⟩, step14207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2576 : Forces 15 137 10 [1,3,0,8,0,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6123⟩, True.intro⟩, step6124⟩, step6125⟩, step6126⟩, True.intro⟩, step6127⟩, True.intro⟩, step6128⟩, step6129⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
