import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5314 : Forces 15 137 11 [1,3,0,0,0,8,6,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5315 : Forces 15 137 11 [1,3,10,0,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step12080 : Forces 15 137 12 [1,3,0,10,0,8,6,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step12081 : Forces 15 137 12 [1,3,11,10,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step12082 : Forces 15 137 12 [1,3,0,10,11,8,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0xeba72d4757290714830a4144a083c718838c2),(1,p 0xeba72d4657290714830941442083c618830c2),(4,p 0x75d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step12083 : Forces 15 137 12 [1,3,0,10,0,8,6,11,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0xeba72d45cb4a0524e29262239482c518828c2),(158,p 0xeba72d45ca4a0524e29262239482c518828c2),(477,p 0xeba72d45ca4a0524e25262239482c518828c2),(317,p 0xeba62d45ca4a0524e25261e314824418820c2),(159,p 0x7592d6a2a4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step22267 : Forces 15 137 13 [1,3,0,10,0,8,6,0,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22268 : Forces 15 137 13 [1,3,12,10,0,8,6,0,11,9,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x75d396a1cb4972d071483111ca40e51862883142),(1111,p 0xeae5ad44c841c314a)] ?_
  decide +kernel

theorem step22269 : Forces 15 137 13 [1,3,0,10,12,8,6,0,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step22270 : Forces 15 137 13 [1,3,0,10,0,8,6,12,11,9,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xeba72d42d692239482c518828c2),(666,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step22271 : Forces 15 137 13 [1,3,0,10,0,8,6,0,11,9,12,0,5,2] [] Required := by
  refine priced 10005 [(156,p 0x74e62c731439892e5a0e29062641483c718838c2),(157,p 0x74e62c731439892e5a0e29062641483c618830c2),(625,p 0x3a7316318a2a4a0e21061e314824418820c2),(312,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step31272 : Forces 15 137 14 [1,3,0,10,0,8,6,0,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31273 : Forces 15 137 14 [1,3,13,10,0,8,6,0,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step31274 : Forces 15 137 14 [1,3,0,10,13,8,6,0,11,9,0,12,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step31275 : Forces 15 137 14 [1,3,0,10,0,8,6,13,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step31276 : Forces 15 137 14 [1,3,0,10,0,8,6,0,11,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22272 : Forces 15 137 13 [1,3,0,10,0,8,6,0,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step31272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31273⟩, True.intro⟩, step31274⟩, True.intro⟩, True.intro⟩, step31275⟩, True.intro⟩, True.intro⟩, step31276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12084 : Forces 15 137 12 [1,3,0,10,0,8,6,0,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22268⟩, True.intro⟩, step22269⟩, True.intro⟩, True.intro⟩, step22270⟩, True.intro⟩, True.intro⟩, step22271⟩, step22272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12085 : Forces 15 137 12 [1,3,0,10,0,8,6,0,0,9,11,0,5,2] [] Required := by
  refine priced 9997 [(111,p 0xe9cc58e628eae5a0e2d062641483c718838c2),(111,p 0xe9cc58e628eae5a0e29062241483c718838c2),(222,p 0xe9cc58e628bae520e25062239482c518828c2),(667,p 0xe9cc58c628baa4a0e21061e314824418820c2),(111,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22273 : Forces 15 137 13 [1,3,0,10,0,8,6,0,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22274 : Forces 15 137 13 [1,3,12,10,0,8,6,0,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22275 : Forces 15 137 13 [1,3,0,10,12,8,6,0,0,9,0,11,5,2] [] Required := by
  refine priced 10005 [(435,p 0x3a72d4757290714830941442083c618830c2),(217,p 0x1d396a32b948389418420a34518828c2),(218,p 0x1d396a2ea948389418420a34518828c2)] ?_
  decide +kernel

theorem step22276 : Forces 15 137 13 [1,3,0,10,0,8,6,12,0,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step31277 : Forces 15 137 14 [1,3,0,10,0,8,6,0,12,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31278 : Forces 15 137 14 [1,3,13,10,0,8,6,0,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31279 : Forces 15 137 14 [1,3,0,10,13,8,6,0,12,9,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31280 : Forces 15 137 14 [1,3,0,10,0,8,6,13,12,9,0,11,5,2] [] Required := by
  refine priced 10002 [(119,p 0x74e5a86ad22d6826414834618830c2),(1071,p 0x3a62d42d691e394824418820c2),(358,p 0x192d6a1e314824418820c2)] ?_
  decide +kernel

theorem step31281 : Forces 15 137 14 [1,3,0,10,0,8,6,0,12,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22277 : Forces 15 137 13 [1,3,0,10,0,8,6,0,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step31277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31278⟩, True.intro⟩, step31279⟩, True.intro⟩, True.intro⟩, step31280⟩, True.intro⟩, True.intro⟩, step31281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22278 : Forces 15 137 13 [1,3,0,10,0,8,6,0,0,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step12086 : Forces 15 137 12 [1,3,0,10,0,8,6,0,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step22273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22274⟩, True.intro⟩, step22275⟩, True.intro⟩, True.intro⟩, step22276⟩, step22277⟩, True.intro⟩, step22278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5316 : Forces 15 137 11 [1,3,0,10,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12081⟩, True.intro⟩, step12082⟩, True.intro⟩, True.intro⟩, step12083⟩, step12084⟩, True.intro⟩, step12085⟩, step12086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5317 : Forces 15 137 11 [1,3,0,0,10,8,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d74e5a8eae5a0e29061482913c718838c2),(1,p 0x1d74e5a8baa520e250610828f2c518828c2),(3,p 0x7592d6a2a990838b1c318818c2)] ?_
  decide +kernel

theorem step5318 : Forces 15 137 11 [1,3,0,0,0,8,6,10,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c524c44f2c518828c2),(477,p 0x74b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step12087 : Forces 15 137 12 [1,3,0,0,0,8,6,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step12088 : Forces 15 137 12 [1,3,11,0,0,8,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step22279 : Forces 15 137 13 [1,3,0,11,0,8,6,0,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31282 : Forces 15 137 14 [1,3,12,11,0,8,6,0,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x75d396a18b49729071283111ca40c51852882942),(2,p 0xeba5ad42d692a4a0e21061e3148),(2,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step31283 : Forces 15 137 14 [1,3,12,11,13,8,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step31284 : Forces 15 137 14 [1,3,12,11,0,8,6,13,10,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31285 : Forces 15 137 14 [1,3,12,11,0,8,6,0,10,9,13,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3a7316398a1cc4972d071483111ca40e51862883142),(555,p 0x1d398b2a4a0e21061e2948)] ?_
  decide +kernel

theorem step31286 : Forces 15 137 14 [1,3,12,11,0,8,6,0,10,9,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step22280 : Forces 15 137 13 [1,3,12,11,0,8,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31283⟩, True.intro⟩, True.intro⟩, step31284⟩, True.intro⟩, True.intro⟩, step31285⟩, step31286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22281 : Forces 15 137 13 [1,3,0,11,12,8,6,0,10,9,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22282 : Forces 15 137 13 [1,3,0,11,0,8,6,12,10,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step22283 : Forces 15 137 13 [1,3,0,11,0,8,6,0,10,9,12,0,5,2] [] Required := by
  refine priced 10006 [(284,p 0x74e62c73143989325a0e2d062641483c718838c2),(71,p 0x74e62c731439892e520e29062239483c618830c2),(780,p 0x3a7316318a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22284 : Forces 15 137 13 [1,3,0,11,0,8,6,0,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12089 : Forces 15 137 12 [1,3,0,11,0,8,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22280⟩, True.intro⟩, step22281⟩, True.intro⟩, True.intro⟩, step22282⟩, True.intro⟩, True.intro⟩, step22283⟩, step22284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12090 : Forces 15 137 12 [1,3,0,0,11,8,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step12091 : Forces 15 137 12 [1,3,0,0,0,8,6,11,10,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step12092 : Forces 15 137 12 [1,3,0,0,0,8,6,0,10,9,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step22285 : Forces 15 137 13 [1,3,0,0,0,8,6,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step22286 : Forces 15 137 13 [1,3,12,0,0,8,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step31287 : Forces 15 137 14 [1,3,0,12,0,8,6,0,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31288 : Forces 15 137 14 [1,3,13,12,0,8,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31289 : Forces 15 137 14 [1,3,0,12,13,8,6,0,10,9,0,11,5,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step31290 : Forces 15 137 14 [1,3,0,12,0,8,6,13,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31291 : Forces 15 137 14 [1,3,0,12,0,8,6,0,10,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22287 : Forces 15 137 13 [1,3,0,12,0,8,6,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step31287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31288⟩, True.intro⟩, step31289⟩, True.intro⟩, True.intro⟩, step31290⟩, True.intro⟩, True.intro⟩, step31291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22288 : Forces 15 137 13 [1,3,0,0,12,8,6,0,10,9,0,11,5,2] [] Required := by
  refine priced 10000 [(339,p 0x3a72d43969325a0e29061482913c718838c2),(339,p 0x3a72d439692e520e290612828f34518828c2),(508,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step22289 : Forces 15 137 13 [1,3,0,0,0,8,6,12,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22290 : Forces 15 137 13 [1,3,0,0,0,8,6,0,10,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step12093 : Forces 15 137 12 [1,3,0,0,0,8,6,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step22285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22286⟩, step22287⟩, step22288⟩, True.intro⟩, True.intro⟩, step22289⟩, True.intro⟩, True.intro⟩, step22290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5319 : Forces 15 137 11 [1,3,0,0,0,8,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12088⟩, step12089⟩, step12090⟩, True.intro⟩, True.intro⟩, step12091⟩, True.intro⟩, True.intro⟩, step12092⟩, step12093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12094 : Forces 15 137 12 [1,3,0,0,0,8,6,0,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step12095 : Forces 15 137 12 [1,3,11,0,0,8,6,0,0,9,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step12096 : Forces 15 137 12 [1,3,0,11,0,8,6,0,0,9,10,0,5,2] [] Required := by
  refine priced 9997 [(111,p 0xe9cc58e628eae5a0e2d062641483c718838c2),(111,p 0xe9cc58e628eae5a0e29062241483c718838c2),(222,p 0xe9cc58e628bae520e25062239482c518828c2),(667,p 0xe9cc58c628baa4a0e21061e314824418820c2),(111,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12097 : Forces 15 137 12 [1,3,0,0,11,8,6,0,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step12098 : Forces 15 137 12 [1,3,0,0,0,8,6,11,0,9,10,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xe9cc58e628c96940b49c524c44f2c518828c2),(625,p 0xe9cc58e628b96940a49c4a4c44f2c518828c2),(89,p 0xe9cc58e628b94940a49c4a4c44d2c418820c2),(447,p 0xd6304a522c91c318818c2)] ?_
  decide +kernel

theorem step12099 : Forces 15 137 12 [1,3,0,0,0,8,6,0,11,9,10,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12100 : Forces 15 137 12 [1,3,0,0,0,8,6,0,0,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5320 : Forces 15 137 11 [1,3,0,0,0,8,6,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step12094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12095⟩, step12096⟩, step12097⟩, True.intro⟩, True.intro⟩, step12098⟩, step12099⟩, True.intro⟩, True.intro⟩, step12100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12101 : Forces 15 137 12 [1,3,0,0,0,8,6,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step12102 : Forces 15 137 12 [1,3,11,0,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step22291 : Forces 15 137 13 [1,3,0,11,0,8,6,0,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22292 : Forces 15 137 13 [1,3,12,11,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step22293 : Forces 15 137 13 [1,3,0,11,12,8,6,0,0,9,0,10,5,2] [] Required := by
  refine priced 10005 [(435,p 0x3a72d4757290714830941442083c618830c2),(217,p 0x1d396a32b948389418420a34518828c2),(218,p 0x1d396a2ea948389418420a34518828c2)] ?_
  decide +kernel

theorem step22294 : Forces 15 137 13 [1,3,0,11,0,8,6,12,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(526,p 0x3a72d45ca4a0524e29262239482c518828c2),(527,p 0x3a72d45ca4a0524e25262239482c418820c2),(526,p 0x16b58a4a4294a1c318818c2)] ?_
  decide +kernel

theorem step31292 : Forces 15 137 14 [1,3,0,11,0,8,6,0,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31293 : Forces 15 137 14 [1,3,13,11,0,8,6,0,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31294 : Forces 15 137 14 [1,3,0,11,13,8,6,0,12,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31295 : Forces 15 137 14 [1,3,0,11,0,8,6,13,12,9,0,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a72d42d692239482c518828c2),(476,p 0x3a62d42d691e394824418820c2),(477,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step31296 : Forces 15 137 14 [1,3,0,11,0,8,6,0,12,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22295 : Forces 15 137 13 [1,3,0,11,0,8,6,0,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step31292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31293⟩, True.intro⟩, step31294⟩, True.intro⟩, True.intro⟩, step31295⟩, True.intro⟩, True.intro⟩, step31296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22296 : Forces 15 137 13 [1,3,0,11,0,8,6,0,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step12103 : Forces 15 137 12 [1,3,0,11,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step22291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22292⟩, True.intro⟩, step22293⟩, True.intro⟩, True.intro⟩, step22294⟩, step22295⟩, True.intro⟩, step22296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12104 : Forces 15 137 12 [1,3,0,0,11,8,6,0,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(133,p 0x74e5a8eae520e29061282913c618830c2),(534,p 0x74e5a8caa520e250610828f2c518828c2),(266,p 0x74e5a8baa520e250610828f2c418820c2),(534,p 0x2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step12105 : Forces 15 137 12 [1,3,0,0,0,8,6,11,0,9,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step22297 : Forces 15 137 13 [1,3,0,0,0,8,6,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step22298 : Forces 15 137 13 [1,3,12,0,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step31297 : Forces 15 137 14 [1,3,0,12,0,8,6,0,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31298 : Forces 15 137 14 [1,3,13,12,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31299 : Forces 15 137 14 [1,3,0,12,13,8,6,0,11,9,0,10,5,2] [] Required := by
  refine priced 9999 [(208,p 0x1d396a1cb4992d0714830a4144a083c718838c2),(209,p 0x1d396a1cb497290714830941442083c718838c2),(416,p 0xe9cb50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step31300 : Forces 15 137 14 [1,3,0,12,0,8,6,13,11,9,0,10,5,2] [] Required := by
  refine priced 10002 [(119,p 0x74e5a86ad22d6826414834618830c2),(1071,p 0x3a62d42d691e394824418820c2),(358,p 0x192d6a1e314824418820c2)] ?_
  decide +kernel

theorem step31301 : Forces 15 137 14 [1,3,0,12,0,8,6,0,11,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22299 : Forces 15 137 13 [1,3,0,12,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step31297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31298⟩, True.intro⟩, step31299⟩, True.intro⟩, True.intro⟩, step31300⟩, True.intro⟩, True.intro⟩, step31301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22300 : Forces 15 137 13 [1,3,0,0,12,8,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step22301 : Forces 15 137 13 [1,3,0,0,0,8,6,12,11,9,0,10,5,2] [] Required := by
  refine priced 9996 [(175,p 0xe9cb50e5a462d04d134618830c2),(702,p 0x74e5a85ad244f24418820c2),(1228,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step22302 : Forces 15 137 13 [1,3,0,0,0,8,6,0,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step12106 : Forces 15 137 12 [1,3,0,0,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step22297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22298⟩, step22299⟩, step22300⟩, True.intro⟩, True.intro⟩, step22301⟩, True.intro⟩, True.intro⟩, step22302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12107 : Forces 15 137 12 [1,3,0,0,0,8,6,0,0,9,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5321 : Forces 15 137 11 [1,3,0,0,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step12101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12102⟩, step12103⟩, step12104⟩, True.intro⟩, True.intro⟩, step12105⟩, step12106⟩, True.intro⟩, step12107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2397 : Forces 15 137 10 [1,3,0,0,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step5314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5315⟩, step5316⟩, step5317⟩, True.intro⟩, True.intro⟩, step5318⟩, step5319⟩, True.intro⟩, step5320⟩, step5321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5322 : Forces 15 137 11 [1,3,0,0,0,8,6,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c4a0c44f34518828c2),(2,p 0x3a73165d754941c420c3cd24418820c2),(2,p 0x398c2aaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5323 : Forces 15 137 11 [1,3,10,0,0,8,6,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step5324 : Forces 15 137 11 [1,3,0,10,0,8,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d398b3aeae5a0e29062641483c718838c2),(3,p 0x1d398b32baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step5325 : Forces 15 137 11 [1,3,0,0,10,8,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 9998 [(424,p 0x1d398b3aeae5a0e29061282913c718838c2),(121,p 0x1d398b3aeae5a0e290612829134618830c2),(546,p 0xe9cc597553210710830b1c318818c2),(182,p 0xc630aa642101c318818c2)] ?_
  decide +kernel

theorem step5326 : Forces 15 137 11 [1,3,0,0,0,8,6,10,0,0,9,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x1d398b3ab96940a49c4a4c44f34518828c2),(1,p 0x1d398b3ab96940a49c4a4c44f2c518828c2),(3,p 0x1d398b32b94940949c4a4c44d24418820c2),(1,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step12108 : Forces 15 137 12 [1,3,0,0,0,8,6,0,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step12109 : Forces 15 137 12 [1,3,11,0,0,8,6,0,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step12110 : Forces 15 137 12 [1,3,0,11,0,8,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12111 : Forces 15 137 12 [1,3,0,0,11,8,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xe9cc59d39492e5a0e29061282913c718838c2),(1,p 0xe9cc59d39492e5a0e290612828f3c618830c2),(1,p 0x74e62cb96a493250710830b24418820c2),(2,p 0x74e62cb96a493250710830b24318818c2)] ?_
  decide +kernel

theorem step12112 : Forces 15 137 12 [1,3,0,0,0,8,6,11,10,0,9,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step12113 : Forces 15 137 12 [1,3,0,0,0,8,6,0,10,11,9,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12114 : Forces 15 137 12 [1,3,0,0,0,8,6,0,10,0,9,11,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step5327 : Forces 15 137 11 [1,3,0,0,0,8,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step12108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12109⟩, step12110⟩, step12111⟩, True.intro⟩, True.intro⟩, step12112⟩, True.intro⟩, step12113⟩, True.intro⟩, step12114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12115 : Forces 15 137 12 [1,3,0,0,0,8,6,0,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(2,p 0xe9cc59754941c420c3cd24418820c2),(2,p 0xe630aa6420e3491c318818c2)] ?_
  decide +kernel

theorem step12116 : Forces 15 137 12 [1,3,11,0,0,8,6,0,0,10,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step12117 : Forces 15 137 12 [1,3,0,11,0,8,6,0,0,10,9,0,5,2] [] Required := by
  refine priced 9997 [(111,p 0xe9cc58e628eae5a0e2d062641483c718838c2),(111,p 0xe9cc58e628eae5a0e29062241483c718838c2),(222,p 0xe9cc58e628bae520e25062239482c518828c2),(667,p 0xe9cc58c628baa4a0e21061e314824418820c2),(111,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12118 : Forces 15 137 12 [1,3,0,0,11,8,6,0,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step12119 : Forces 15 137 12 [1,3,0,0,0,8,6,11,0,10,9,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xe9cc58e628c96940b49c524c44f2c518828c2),(625,p 0xe9cc58e628b96940a49c4a4c44f2c518828c2),(89,p 0xe9cc58e628b94940a49c4a4c44d2c418820c2),(447,p 0xd6304a522c91c318818c2)] ?_
  decide +kernel

theorem step12120 : Forces 15 137 12 [1,3,0,0,0,8,6,0,11,10,9,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12121 : Forces 15 137 12 [1,3,0,0,0,8,6,0,0,10,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step5328 : Forces 15 137 11 [1,3,0,0,0,8,6,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step12115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12116⟩, step12117⟩, step12118⟩, True.intro⟩, True.intro⟩, step12119⟩, step12120⟩, True.intro⟩, True.intro⟩, step12121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5329 : Forces 15 137 11 [1,3,0,0,0,8,6,0,0,0,9,10,5,2] [] Required := by
  refine priced 10001 [(556,p 0x75754941c420c3cd24418820c2),(555,p 0x5d74c841c420c3cd24418820c2),(1111,p 0x5d54c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step2398 : Forces 15 137 10 [1,3,0,0,0,8,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5323⟩, step5324⟩, step5325⟩, True.intro⟩, True.intro⟩, step5326⟩, step5327⟩, step5328⟩, True.intro⟩, step5329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2399 : Forces 15 137 10 [1,3,0,0,0,8,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 11 13 14 ?_
  decide +kernel

theorem step1484 : Forces 15 137 9 [1,3,0,0,0,0,6,8,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x75d7572d2814939344f2c518828c2),(357,p 0x75d657292814939344d2c418820c2),(358,p 0x3abaa992940f2c91c318818c2)] ?_
  decide +kernel

theorem step2400 : Forces 15 137 10 [1,3,0,0,0,0,6,0,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

end Pure15L137
