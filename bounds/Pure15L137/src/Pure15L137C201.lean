import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6106 : Forces 15 137 11 [1,3,0,8,0,9,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e622394834518828c2),(2,p 0x3ae96b51755320e61e314824418820c2),(2,p 0x3a5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step6107 : Forces 15 137 11 [1,3,10,8,0,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x1d74e5a8caea9273111ca40c51852882942),(222,p 0x1d74e5a8baea92730f18a40a51852882942),(444,p 0x3a5ad6553447398314a)] ?_
  decide +kernel

theorem step6108 : Forces 15 137 11 [1,3,0,8,10,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(96,p 0x1d74e5a8eaea94730a39449c83c718838c2),(769,p 0x1d74e5a8caea92730839439c834518828c2),(145,p 0xeae5ad455544739839ca24418820c2)] ?_
  decide +kernel

theorem step14138 : Forces 15 137 12 [1,3,0,8,0,9,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14139 : Forces 15 137 12 [1,3,11,8,0,9,10,0,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step14140 : Forces 15 137 12 [1,3,0,8,11,9,10,0,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step25216 : Forces 15 137 13 [1,3,0,8,0,9,10,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25217 : Forces 15 137 13 [1,3,12,8,0,9,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0x75d396a325a5029271293111ca40c51852882942),(270,p 0x3ab96b51529281a2948),(270,p 0xeae5ad45494a0294a)] ?_
  decide +kernel

theorem step25218 : Forces 15 137 13 [1,3,0,8,12,9,10,11,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step25219 : Forces 15 137 13 [1,3,0,8,0,9,10,11,12,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25220 : Forces 15 137 13 [1,3,0,8,0,9,10,11,0,6,12,0,5,2] [] Required := by
  refine priced 5002 [(399,p 0x74e62c731464b4a0524e252622394834518828c2),(92,p 0x74e62c73145cb4a0524e25261e31482c418820c2),(61,p 0x73185494a0294a24418820c2)] ?_
  decide +kernel

theorem step25221 : Forces 15 137 13 [1,3,0,8,0,9,10,11,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14141 : Forces 15 137 12 [1,3,0,8,0,9,10,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25217⟩, True.intro⟩, step25218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25219⟩, True.intro⟩, step25220⟩, step25221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25222 : Forces 15 137 13 [1,3,0,8,0,9,10,0,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25223 : Forces 15 137 13 [1,3,12,8,0,9,10,0,11,6,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x75d396a1cb49729071483111ca40c51862883142),(323,p 0xeb25ad42d692a4a0e21061a2948),(322,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step25224 : Forces 15 137 13 [1,3,0,8,12,9,10,0,11,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25225 : Forces 15 137 13 [1,3,0,8,0,9,10,12,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25226 : Forces 15 137 13 [1,3,0,8,0,9,10,0,11,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25227 : Forces 15 137 13 [1,3,0,8,0,9,10,0,11,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14142 : Forces 15 137 12 [1,3,0,8,0,9,10,0,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25223⟩, True.intro⟩, step25224⟩, True.intro⟩, True.intro⟩, step25225⟩, True.intro⟩, True.intro⟩, step25226⟩, step25227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14143 : Forces 15 137 12 [1,3,0,8,0,9,10,0,0,6,11,0,5,2] [] Required := by
  refine priced 5000 [(45,p 0xe9cc58e628eae5a0e290622394834618830c2),(374,p 0xe9cc58e628cae520e250622394834518828c2),(90,p 0xe9cc58c628baa4a0e21061a294824418820c2),(30,p 0x1cc6154c841c294a24418820c2)] ?_
  decide +kernel

theorem step25228 : Forces 15 137 13 [1,3,0,8,0,9,10,0,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25229 : Forces 15 137 13 [1,3,12,8,0,9,10,0,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25230 : Forces 15 137 13 [1,3,0,8,12,9,10,0,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d46572907148308414420834618830c2),(454,p 0x1d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step33073 : Forces 15 137 14 [1,3,0,8,0,9,10,12,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33074 : Forces 15 137 14 [1,3,13,8,0,9,10,12,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33075 : Forces 15 137 14 [1,3,0,8,13,9,10,12,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step33076 : Forces 15 137 14 [1,3,0,8,0,9,10,12,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33077 : Forces 15 137 14 [1,3,0,8,0,9,10,12,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step25231 : Forces 15 137 13 [1,3,0,8,0,9,10,12,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33074⟩, True.intro⟩, step33075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33076⟩, True.intro⟩, step33077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25232 : Forces 15 137 13 [1,3,0,8,0,9,10,0,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25233 : Forces 15 137 13 [1,3,0,8,0,9,10,0,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14144 : Forces 15 137 12 [1,3,0,8,0,9,10,0,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25229⟩, True.intro⟩, step25230⟩, True.intro⟩, True.intro⟩, step25231⟩, step25232⟩, True.intro⟩, step25233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6109 : Forces 15 137 11 [1,3,0,8,0,9,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14139⟩, True.intro⟩, step14140⟩, True.intro⟩, True.intro⟩, step14141⟩, step14142⟩, True.intro⟩, step14143⟩, step14144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14145 : Forces 15 137 12 [1,3,0,8,0,9,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14146 : Forces 15 137 12 [1,3,11,8,0,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(519,p 0xeba72d464b4a0a9473111ca40c51862883142),(130,p 0x1d74e5a8b94941120e61a3148),(909,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step14147 : Forces 15 137 12 [1,3,0,8,11,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(341,p 0xeba72d464b4a0a94730939441c834618830c2),(114,p 0xeba72d464b4a0a92730839439c834618830c2),(340,p 0xeba72d464b4a0a92730839439c834518828c2),(114,p 0x75d396a325a5054939841ca34518828c2)] ?_
  decide +kernel

theorem step25234 : Forces 15 137 13 [1,3,0,8,0,9,11,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step25235 : Forces 15 137 13 [1,3,12,8,0,9,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step25236 : Forces 15 137 13 [1,3,0,8,12,9,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step25237 : Forces 15 137 13 [1,3,0,8,0,9,11,10,12,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25238 : Forces 15 137 13 [1,3,0,8,0,9,11,10,0,6,12,0,5,2] [] Required := by
  refine priced 5002 [(399,p 0x74e62c731464b4a0524e252622394834518828c2),(92,p 0x74e62c73145cb4a0524e25261e31482c418820c2),(61,p 0x73185494a0294a24418820c2)] ?_
  decide +kernel

theorem step33078 : Forces 15 137 14 [1,3,0,8,0,9,11,10,0,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33079 : Forces 15 137 14 [1,3,13,8,0,9,11,10,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33080 : Forces 15 137 14 [1,3,0,8,13,9,11,10,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33081 : Forces 15 137 14 [1,3,0,8,0,9,11,10,13,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step33082 : Forces 15 137 14 [1,3,0,8,0,9,11,10,0,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step25239 : Forces 15 137 13 [1,3,0,8,0,9,11,10,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33079⟩, True.intro⟩, step33080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33081⟩, True.intro⟩, step33082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14148 : Forces 15 137 12 [1,3,0,8,0,9,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25235⟩, True.intro⟩, step25236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25237⟩, True.intro⟩, step25238⟩, step25239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25240 : Forces 15 137 13 [1,3,0,8,0,9,0,10,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step25241 : Forces 15 137 13 [1,3,12,8,0,9,0,10,11,6,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb48b5a0b9473111ca40c51862883142),(666,p 0x3a5ad6447398314a)] ?_
  decide +kernel

theorem step25242 : Forces 15 137 13 [1,3,0,8,12,9,0,10,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step25243 : Forces 15 137 13 [1,3,0,8,0,9,12,10,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step25244 : Forces 15 137 13 [1,3,0,8,0,9,0,10,11,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step25245 : Forces 15 137 13 [1,3,0,8,0,9,0,10,11,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step14149 : Forces 15 137 12 [1,3,0,8,0,9,0,10,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25241⟩, True.intro⟩, step25242⟩, True.intro⟩, step25243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25244⟩, step25245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14150 : Forces 15 137 12 [1,3,0,8,0,9,0,10,0,6,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cc58e628c96941524e622394834518828c2),(527,p 0xe9cc58e628b96941524e61e31482c518828c2)] ?_
  decide +kernel

theorem step25246 : Forces 15 137 13 [1,3,0,8,0,9,0,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25247 : Forces 15 137 13 [1,3,12,8,0,9,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25248 : Forces 15 137 13 [1,3,0,8,12,9,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33083 : Forces 15 137 14 [1,3,0,8,0,9,12,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33084 : Forces 15 137 14 [1,3,13,8,0,9,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33085 : Forces 15 137 14 [1,3,0,8,13,9,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step37512 : Forces 15 137 15 [1,3,0,8,0,9,12,10,13,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37513 : Forces 15 137 15 [1,3,14,8,0,9,12,10,13,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37514 : Forces 15 137 15 [1,3,0,8,14,9,12,10,13,6,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step37515 : Forces 15 137 15 [1,3,0,8,0,9,12,10,13,6,14,11,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step33086 : Forces 15 137 14 [1,3,0,8,0,9,12,10,13,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step37512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37513⟩, True.intro⟩, step37514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33087 : Forces 15 137 14 [1,3,0,8,0,9,12,10,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step25249 : Forces 15 137 13 [1,3,0,8,0,9,12,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33084⟩, True.intro⟩, step33085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33086⟩, True.intro⟩, step33087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25250 : Forces 15 137 13 [1,3,0,8,0,9,0,10,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25251 : Forces 15 137 13 [1,3,0,8,0,9,0,10,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14151 : Forces 15 137 12 [1,3,0,8,0,9,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25247⟩, True.intro⟩, step25248⟩, True.intro⟩, step25249⟩, True.intro⟩, step25250⟩, True.intro⟩, step25251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6110 : Forces 15 137 11 [1,3,0,8,0,9,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14146⟩, True.intro⟩, step14147⟩, True.intro⟩, step14148⟩, True.intro⟩, step14149⟩, True.intro⟩, step14150⟩, step14151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14152 : Forces 15 137 12 [1,3,0,8,0,9,0,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step14153 : Forces 15 137 12 [1,3,11,8,0,9,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xeba72d435692ea94730f1ca40c51862883142),(92,p 0x1d74b5a85ad25511ce61a2948),(833,p 0x1d5cb5a85ad25511ce61a2948),(186,p 0xe96b593447398314a),(92,p 0xe96b5933c7398314a)] ?_
  decide +kernel

theorem step14154 : Forces 15 137 12 [1,3,0,8,11,9,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0xeba72d439692ea94730939441c834618830c2),(1,p 0xeba62d42d692a990730739439c834618830c2),(1,p 0x1d2d6b2639ce1c318818c2)] ?_
  decide +kernel

theorem step25252 : Forces 15 137 13 [1,3,0,8,0,9,11,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25253 : Forces 15 137 13 [1,3,12,8,0,9,11,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step25254 : Forces 15 137 13 [1,3,0,8,12,9,11,0,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step25255 : Forces 15 137 13 [1,3,0,8,0,9,11,12,10,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25256 : Forces 15 137 13 [1,3,0,8,0,9,11,0,10,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step33088 : Forces 15 137 14 [1,3,0,8,0,9,11,0,10,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33089 : Forces 15 137 14 [1,3,13,8,0,9,11,0,10,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33090 : Forces 15 137 14 [1,3,0,8,13,9,11,0,10,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step37516 : Forces 15 137 15 [1,3,0,8,0,9,11,13,10,6,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37517 : Forces 15 137 15 [1,3,14,8,0,9,11,13,10,6,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step37518 : Forces 15 137 15 [1,3,0,8,14,9,11,13,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step37519 : Forces 15 137 15 [1,3,0,8,0,9,11,13,10,6,14,12,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step33091 : Forces 15 137 14 [1,3,0,8,0,9,11,13,10,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step37516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37517⟩, True.intro⟩, step37518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33092 : Forces 15 137 14 [1,3,0,8,0,9,11,0,10,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step25257 : Forces 15 137 13 [1,3,0,8,0,9,11,0,10,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33089⟩, True.intro⟩, step33090⟩, True.intro⟩, True.intro⟩, step33091⟩, True.intro⟩, True.intro⟩, step33092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14155 : Forces 15 137 12 [1,3,0,8,0,9,11,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25253⟩, True.intro⟩, step25254⟩, True.intro⟩, True.intro⟩, step25255⟩, True.intro⟩, True.intro⟩, step25256⟩, step25257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14156 : Forces 15 137 12 [1,3,0,8,0,9,0,11,10,6,0,0,5,2] [] Required := by
  refine priced 40 [(2,p 0xeba72d4396916b41528e622394834618830c2),(1,p 0xeba72d4316916b41528e622394834518828c2),(1,p 0x3ac96b51320e61a294824418820c2),(2,p 0xc63039ce)] ?_
  decide +kernel

theorem step14157 : Forces 15 137 12 [1,3,0,8,0,9,0,0,10,6,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc58e62873125d728e622394834618830c2),(333,p 0x3a731655320e61a314824418820c2)] ?_
  decide +kernel

theorem step14158 : Forces 15 137 12 [1,3,0,8,0,9,0,0,10,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step6111 : Forces 15 137 11 [1,3,0,8,0,9,0,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14153⟩, True.intro⟩, step14154⟩, True.intro⟩, step14155⟩, step14156⟩, True.intro⟩, True.intro⟩, step14157⟩, step14158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6112 : Forces 15 137 11 [1,3,0,8,0,9,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x1d398b1cc5195d524e622394834518828c2),(370,p 0x1d398b18c51755320e61e314824418820c2),(370,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step14159 : Forces 15 137 12 [1,3,0,8,0,9,0,0,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step14160 : Forces 15 137 12 [1,3,11,8,0,9,0,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step14161 : Forces 15 137 12 [1,3,0,8,11,9,0,0,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(308,p 0x74e5a8caea94730939441c834618830c2),(77,p 0x74e5a8caea92730839439c834618830c2),(461,p 0x74e5a8caea92730839439c834518828c2),(77,p 0x74e5a8baaa90730739439c834518828c2)] ?_
  decide +kernel

theorem step25258 : Forces 15 137 13 [1,3,0,8,0,9,11,0,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25259 : Forces 15 137 13 [1,3,12,8,0,9,11,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25260 : Forces 15 137 13 [1,3,0,8,12,9,11,0,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step33093 : Forces 15 137 14 [1,3,0,8,0,9,11,12,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33094 : Forces 15 137 14 [1,3,13,8,0,9,11,12,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33095 : Forces 15 137 14 [1,3,0,8,13,9,11,12,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step37520 : Forces 15 137 15 [1,3,0,8,0,9,11,12,13,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37521 : Forces 15 137 15 [1,3,14,8,0,9,11,12,13,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37522 : Forces 15 137 15 [1,3,0,8,14,9,11,12,13,6,0,10,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step37523 : Forces 15 137 15 [1,3,0,8,0,9,11,12,13,6,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step33096 : Forces 15 137 14 [1,3,0,8,0,9,11,12,13,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37521⟩, True.intro⟩, step37522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33097 : Forces 15 137 14 [1,3,0,8,0,9,11,12,0,6,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step25261 : Forces 15 137 13 [1,3,0,8,0,9,11,12,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33094⟩, True.intro⟩, step33095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33096⟩, True.intro⟩, step33097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33098 : Forces 15 137 14 [1,3,0,8,0,9,11,0,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33099 : Forces 15 137 14 [1,3,13,8,0,9,11,0,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33100 : Forces 15 137 14 [1,3,0,8,13,9,11,0,12,6,0,10,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step37524 : Forces 15 137 15 [1,3,0,8,0,9,11,13,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37525 : Forces 15 137 15 [1,3,14,8,0,9,11,13,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37526 : Forces 15 137 15 [1,3,0,8,14,9,11,13,12,6,0,10,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step37527 : Forces 15 137 15 [1,3,0,8,0,9,11,13,12,6,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step33101 : Forces 15 137 14 [1,3,0,8,0,9,11,13,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37525⟩, True.intro⟩, step37526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33102 : Forces 15 137 14 [1,3,0,8,0,9,11,0,12,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25262 : Forces 15 137 13 [1,3,0,8,0,9,11,0,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33099⟩, True.intro⟩, step33100⟩, True.intro⟩, True.intro⟩, step33101⟩, True.intro⟩, True.intro⟩, step33102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25263 : Forces 15 137 13 [1,3,0,8,0,9,11,0,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14162 : Forces 15 137 12 [1,3,0,8,0,9,11,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25259⟩, True.intro⟩, step25260⟩, True.intro⟩, True.intro⟩, step25261⟩, step25262⟩, True.intro⟩, step25263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25264 : Forces 15 137 13 [1,3,0,8,0,9,0,11,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step25265 : Forces 15 137 13 [1,3,12,8,0,9,0,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25266 : Forces 15 137 13 [1,3,0,8,12,9,0,11,0,6,0,10,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33103 : Forces 15 137 14 [1,3,0,8,0,9,12,11,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33104 : Forces 15 137 14 [1,3,13,8,0,9,12,11,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33105 : Forces 15 137 14 [1,3,0,8,13,9,12,11,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step37528 : Forces 15 137 15 [1,3,0,8,0,9,12,11,13,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37529 : Forces 15 137 15 [1,3,14,8,0,9,12,11,13,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37530 : Forces 15 137 15 [1,3,0,8,14,9,12,11,13,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step37531 : Forces 15 137 15 [1,3,0,8,0,9,12,11,13,6,14,10,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step33106 : Forces 15 137 14 [1,3,0,8,0,9,12,11,13,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37529⟩, True.intro⟩, step37530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33107 : Forces 15 137 14 [1,3,0,8,0,9,12,11,0,6,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step25267 : Forces 15 137 13 [1,3,0,8,0,9,12,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33104⟩, True.intro⟩, step33105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33106⟩, True.intro⟩, step33107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33108 : Forces 15 137 14 [1,3,0,8,0,9,0,11,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33109 : Forces 15 137 14 [1,3,13,8,0,9,0,11,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33110 : Forces 15 137 14 [1,3,0,8,13,9,0,11,12,6,0,10,5,2] [] Required := by
  refine priced 9998 [(278,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(278,p 0x1d396a18b48b5a0a94730939441c834618830c2),(277,p 0x1d396a18b48b5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step37532 : Forces 15 137 15 [1,3,0,8,0,9,13,11,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37533 : Forces 15 137 15 [1,3,14,8,0,9,13,11,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37534 : Forces 15 137 15 [1,3,0,8,14,9,13,11,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step37535 : Forces 15 137 15 [1,3,0,8,0,9,13,11,12,6,14,10,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step33111 : Forces 15 137 14 [1,3,0,8,0,9,13,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37533⟩, True.intro⟩, step37534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33112 : Forces 15 137 14 [1,3,0,8,0,9,0,11,12,6,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step25268 : Forces 15 137 13 [1,3,0,8,0,9,0,11,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33109⟩, True.intro⟩, step33110⟩, True.intro⟩, step33111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25269 : Forces 15 137 13 [1,3,0,8,0,9,0,11,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14163 : Forces 15 137 12 [1,3,0,8,0,9,0,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25265⟩, True.intro⟩, step25266⟩, True.intro⟩, step25267⟩, True.intro⟩, step25268⟩, True.intro⟩, step25269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14164 : Forces 15 137 12 [1,3,0,8,0,9,0,0,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14165 : Forces 15 137 12 [1,3,0,8,0,9,0,0,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6113 : Forces 15 137 11 [1,3,0,8,0,9,0,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14160⟩, True.intro⟩, step14161⟩, True.intro⟩, step14162⟩, step14163⟩, step14164⟩, True.intro⟩, step14165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2574 : Forces 15 137 10 [1,3,0,8,0,9,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6107⟩, True.intro⟩, step6108⟩, True.intro⟩, step6109⟩, step6110⟩, step6111⟩, True.intro⟩, step6112⟩, step6113⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
