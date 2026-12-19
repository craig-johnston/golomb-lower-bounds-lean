import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89754 : Forces 17 181 15 [1,3,0,0,0,12,9,0,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step89755 : Forces 17 181 15 [1,3,14,0,0,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step112384 : Forces 17 181 16 [1,3,0,14,0,12,9,0,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step112385 : Forces 17 181 16 [1,3,15,14,0,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step142115 : Forces 17 181 17 [1,3,0,14,15,12,9,0,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c96838a4184a0a34618830c2),(4,p 0x10a0d621356a32b96838a418420a34618830c2),(12,p 0x10a0d61d356a32b948389418420a34518828c2),(8,p 0x84d6b0c98b51754941c420c24418820c2),(4,p 0x6b5a64b5a8aa2420e1c318818c2),(2,p 0x6b5a2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step142116 : Forces 17 181 17 [1,3,16,14,15,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b264210)] ?_
  decide +kernel

theorem step142117 : Forces 17 181 17 [1,3,0,14,15,12,9,16,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step165259 : Forces 17 181 18 [1,3,0,14,15,12,9,0,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165260 : Forces 17 181 18 [1,3,17,14,15,12,9,0,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165261 : Forces 17 181 18 [1,3,0,14,15,12,9,17,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 41 ?_
  decide +kernel

theorem step165262 : Forces 17 181 18 [1,3,0,14,15,12,9,0,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165263 : Forces 17 181 18 [1,3,0,14,15,12,9,0,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step142118 : Forces 17 181 17 [1,3,0,14,15,12,9,0,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165261⟩, True.intro⟩, True.intro⟩, step165262⟩, True.intro⟩, step165263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142119 : Forces 17 181 17 [1,3,0,14,15,12,9,0,0,8,16,10,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step142120 : Forces 17 181 17 [1,3,0,14,15,12,9,0,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112386 : Forces 17 181 16 [1,3,0,14,15,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142117⟩, step142118⟩, True.intro⟩, step142119⟩, True.intro⟩, step142120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142121 : Forces 17 181 17 [1,3,0,14,0,12,9,15,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142122 : Forces 17 181 17 [1,3,16,14,0,12,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step165264 : Forces 17 181 18 [1,3,0,14,16,12,9,15,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165265 : Forces 17 181 18 [1,3,17,14,16,12,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165266 : Forces 17 181 18 [1,3,0,14,16,12,9,15,17,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step174929 : Forces 17 181 19 [1,3,0,14,16,12,9,15,0,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174930 : Forces 17 181 19 [1,3,18,14,16,12,9,15,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step174931 : Forces 17 181 19 [1,3,0,14,16,12,9,15,18,8,17,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step174932 : Forces 17 181 19 [1,3,0,14,16,12,9,15,0,8,17,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step165267 : Forces 17 181 18 [1,3,0,14,16,12,9,15,0,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165268 : Forces 17 181 18 [1,3,0,14,16,12,9,15,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142123 : Forces 17 181 17 [1,3,0,14,16,12,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165266⟩, True.intro⟩, step165267⟩, True.intro⟩, step165268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142124 : Forces 17 181 17 [1,3,0,14,0,12,9,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142125 : Forces 17 181 17 [1,3,0,14,0,12,9,15,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step142126 : Forces 17 181 17 [1,3,0,14,0,12,9,15,0,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step112387 : Forces 17 181 16 [1,3,0,14,0,12,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142122⟩, True.intro⟩, step142123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142124⟩, True.intro⟩, step142125⟩, True.intro⟩, step142126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142127 : Forces 17 181 17 [1,3,0,14,0,12,9,0,15,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step142128 : Forces 17 181 17 [1,3,16,14,0,12,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(143,p 0x10a0d61d316a18b49729071283111ca40c51862883142),(571,p 0x4283586cc5a862d254941c420c3c62902946),(429,p 0x2141ac3262d42d692a4a0e21061e3148),(2571,p 0x16b588420294a)] ?_
  decide +kernel

theorem step165269 : Forces 17 181 18 [1,3,0,14,16,12,9,0,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165270 : Forces 17 181 18 [1,3,17,14,16,12,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165271 : Forces 17 181 18 [1,3,0,14,16,12,9,17,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step174933 : Forces 17 181 19 [1,3,0,14,16,12,9,0,15,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174934 : Forces 17 181 19 [1,3,18,14,16,12,9,0,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step174935 : Forces 17 181 19 [1,3,0,14,16,12,9,18,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step174936 : Forces 17 181 19 [1,3,0,14,16,12,9,0,15,8,17,10,18,6,5,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step165272 : Forces 17 181 18 [1,3,0,14,16,12,9,0,15,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165273 : Forces 17 181 18 [1,3,0,14,16,12,9,0,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142129 : Forces 17 181 17 [1,3,0,14,16,12,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165271⟩, True.intro⟩, True.intro⟩, step165272⟩, True.intro⟩, step165273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165274 : Forces 17 181 18 [1,3,0,14,0,12,9,16,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165275 : Forces 17 181 18 [1,3,17,14,0,12,9,16,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step165276 : Forces 17 181 18 [1,3,0,14,17,12,9,16,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step165277 : Forces 17 181 18 [1,3,0,14,0,12,9,16,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step165278 : Forces 17 181 18 [1,3,0,14,0,12,9,16,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step142130 : Forces 17 181 17 [1,3,0,14,0,12,9,16,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165275⟩, True.intro⟩, step165276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165277⟩, True.intro⟩, step165278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165279 : Forces 17 181 18 [1,3,0,14,0,12,9,0,15,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step165280 : Forces 17 181 18 [1,3,17,14,0,12,9,0,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step174937 : Forces 17 181 19 [1,3,0,14,17,12,9,0,15,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174938 : Forces 17 181 19 [1,3,18,14,17,12,9,0,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step174939 : Forces 17 181 19 [1,3,0,14,17,12,9,18,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step174940 : Forces 17 181 19 [1,3,0,14,17,12,9,0,15,8,16,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step165281 : Forces 17 181 18 [1,3,0,14,17,12,9,0,15,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165282 : Forces 17 181 18 [1,3,0,14,0,12,9,17,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step165283 : Forces 17 181 18 [1,3,0,14,0,12,9,0,15,8,16,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step142131 : Forces 17 181 17 [1,3,0,14,0,12,9,0,15,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165280⟩, True.intro⟩, step165281⟩, True.intro⟩, True.intro⟩, step165282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142132 : Forces 17 181 17 [1,3,0,14,0,12,9,0,15,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step112388 : Forces 17 181 16 [1,3,0,14,0,12,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142128⟩, True.intro⟩, step142129⟩, True.intro⟩, True.intro⟩, step142130⟩, True.intro⟩, True.intro⟩, step142131⟩, True.intro⟩, step142132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142133 : Forces 17 181 17 [1,3,0,14,0,12,9,0,0,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step142134 : Forces 17 181 17 [1,3,16,14,0,12,9,0,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 33 ?_
  decide +kernel

theorem step142135 : Forces 17 181 17 [1,3,0,14,16,12,9,0,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step142136 : Forces 17 181 17 [1,3,0,14,0,12,9,16,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step165284 : Forces 17 181 18 [1,3,0,14,0,12,9,0,16,8,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step165285 : Forces 17 181 18 [1,3,17,14,0,12,9,0,16,8,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174941 : Forces 17 181 19 [1,3,0,14,17,12,9,0,16,8,15,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174942 : Forces 17 181 19 [1,3,18,14,17,12,9,0,16,8,15,10,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step174943 : Forces 17 181 19 [1,3,0,14,17,12,9,18,16,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step174944 : Forces 17 181 19 [1,3,0,14,17,12,9,0,16,8,15,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step165286 : Forces 17 181 18 [1,3,0,14,17,12,9,0,16,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165287 : Forces 17 181 18 [1,3,0,14,0,12,9,17,16,8,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 12 33 ?_
  decide +kernel

theorem step165288 : Forces 17 181 18 [1,3,0,14,0,12,9,0,16,8,15,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step142137 : Forces 17 181 17 [1,3,0,14,0,12,9,0,16,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165285⟩, True.intro⟩, step165286⟩, True.intro⟩, True.intro⟩, step165287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142138 : Forces 17 181 17 [1,3,0,14,0,12,9,0,0,8,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step112389 : Forces 17 181 16 [1,3,0,14,0,12,9,0,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142134⟩, True.intro⟩, step142135⟩, True.intro⟩, True.intro⟩, step142136⟩, step142137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112390 : Forces 17 181 16 [1,3,0,14,0,12,9,0,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89756 : Forces 17 181 15 [1,3,0,14,0,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112385⟩, True.intro⟩, step112386⟩, True.intro⟩, True.intro⟩, step112387⟩, step112388⟩, True.intro⟩, step112389⟩, True.intro⟩, step112390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112391 : Forces 17 181 16 [1,3,0,0,14,12,9,0,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step112392 : Forces 17 181 16 [1,3,15,0,14,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step112393 : Forces 17 181 16 [1,3,0,15,14,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x2141ac4282d46d92d0714830941442083c718838c2),(492,p 0x10a0d61b316a32a948389418420a2c518828c2),(655,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step142139 : Forces 17 181 17 [1,3,0,0,14,12,9,15,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142140 : Forces 17 181 17 [1,3,16,0,14,12,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165289 : Forces 17 181 18 [1,3,0,16,14,12,9,15,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165290 : Forces 17 181 18 [1,3,17,16,14,12,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step165291 : Forces 17 181 18 [1,3,0,16,14,12,9,15,17,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22c518828c2)] ?_
  decide +kernel

theorem step165292 : Forces 17 181 18 [1,3,0,16,14,12,9,15,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step165293 : Forces 17 181 18 [1,3,0,16,14,12,9,15,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142141 : Forces 17 181 17 [1,3,0,16,14,12,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165291⟩, True.intro⟩, step165292⟩, True.intro⟩, step165293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142142 : Forces 17 181 17 [1,3,0,0,14,12,9,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142143 : Forces 17 181 17 [1,3,0,0,14,12,9,15,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step142144 : Forces 17 181 17 [1,3,0,0,14,12,9,15,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step112394 : Forces 17 181 16 [1,3,0,0,14,12,9,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142140⟩, step142141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142142⟩, True.intro⟩, step142143⟩, True.intro⟩, step142144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142145 : Forces 17 181 17 [1,3,0,0,14,12,9,0,15,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step142146 : Forces 17 181 17 [1,3,16,0,14,12,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step165294 : Forces 17 181 18 [1,3,0,16,14,12,9,0,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165295 : Forces 17 181 18 [1,3,17,16,14,12,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165296 : Forces 17 181 18 [1,3,0,16,14,12,9,17,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step165297 : Forces 17 181 18 [1,3,0,16,14,12,9,0,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step165298 : Forces 17 181 18 [1,3,0,16,14,12,9,0,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142147 : Forces 17 181 17 [1,3,0,16,14,12,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165296⟩, True.intro⟩, True.intro⟩, step165297⟩, True.intro⟩, step165298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165299 : Forces 17 181 18 [1,3,0,0,14,12,9,16,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step165300 : Forces 17 181 18 [1,3,17,0,14,12,9,16,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165301 : Forces 17 181 18 [1,3,0,17,14,12,9,16,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step165302 : Forces 17 181 18 [1,3,0,0,14,12,9,16,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step165303 : Forces 17 181 18 [1,3,0,0,14,12,9,16,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step142148 : Forces 17 181 17 [1,3,0,0,14,12,9,16,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165300⟩, step165301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165302⟩, True.intro⟩, step165303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142149 : Forces 17 181 17 [1,3,0,0,14,12,9,0,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step142150 : Forces 17 181 17 [1,3,0,0,14,12,9,0,15,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step112395 : Forces 17 181 16 [1,3,0,0,14,12,9,0,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142146⟩, step142147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142148⟩, True.intro⟩, True.intro⟩, step142149⟩, True.intro⟩, step142150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112396 : Forces 17 181 16 [1,3,0,0,14,12,9,0,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 10007 [(185,p 0x2141ac20d5906a8db2620e2d061482913c718838c2),(371,p 0x2141ac20d5906a8db25a0e29061282913c718838c2),(555,p 0x35ad2a89083891c318818c2)] ?_
  decide +kernel

theorem step112397 : Forces 17 181 16 [1,3,0,0,14,12,9,0,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89757 : Forces 17 181 15 [1,3,0,0,14,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112392⟩, step112393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112394⟩, step112395⟩, True.intro⟩, step112396⟩, True.intro⟩, step112397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112398 : Forces 17 181 16 [1,3,0,0,0,12,9,14,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step112399 : Forces 17 181 16 [1,3,15,0,0,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step142151 : Forces 17 181 17 [1,3,0,15,0,12,9,14,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142152 : Forces 17 181 17 [1,3,16,15,0,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step165304 : Forces 17 181 18 [1,3,0,15,16,12,9,14,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165305 : Forces 17 181 18 [1,3,17,15,16,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step165306 : Forces 17 181 18 [1,3,0,15,16,12,9,14,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step165307 : Forces 17 181 18 [1,3,0,15,16,12,9,14,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step165308 : Forces 17 181 18 [1,3,0,15,16,12,9,14,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step142153 : Forces 17 181 17 [1,3,0,15,16,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165306⟩, True.intro⟩, step165307⟩, True.intro⟩, step165308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165309 : Forces 17 181 18 [1,3,0,15,0,12,9,14,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165310 : Forces 17 181 18 [1,3,17,15,0,12,9,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step165311 : Forces 17 181 18 [1,3,0,15,17,12,9,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step165312 : Forces 17 181 18 [1,3,0,15,0,12,9,14,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step165313 : Forces 17 181 18 [1,3,0,15,0,12,9,14,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step142154 : Forces 17 181 17 [1,3,0,15,0,12,9,14,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165310⟩, True.intro⟩, step165311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165312⟩, True.intro⟩, step165313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165314 : Forces 17 181 18 [1,3,0,15,0,12,9,14,0,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step165315 : Forces 17 181 18 [1,3,17,15,0,12,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step174945 : Forces 17 181 19 [1,3,0,15,17,12,9,14,0,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174946 : Forces 17 181 19 [1,3,18,15,17,12,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step174947 : Forces 17 181 19 [1,3,0,15,17,12,9,14,18,8,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step174948 : Forces 17 181 19 [1,3,0,15,17,12,9,14,0,8,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step165316 : Forces 17 181 18 [1,3,0,15,17,12,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174949 : Forces 17 181 19 [1,3,0,15,0,12,9,14,17,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174950 : Forces 17 181 19 [1,3,18,15,0,12,9,14,17,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step174951 : Forces 17 181 19 [1,3,0,15,18,12,9,14,17,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step174952 : Forces 17 181 19 [1,3,0,15,0,12,9,14,17,8,16,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165317 : Forces 17 181 18 [1,3,0,15,0,12,9,14,17,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174950⟩, True.intro⟩, step174951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165318 : Forces 17 181 18 [1,3,0,15,0,12,9,14,0,8,16,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142155 : Forces 17 181 17 [1,3,0,15,0,12,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165315⟩, True.intro⟩, step165316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142156 : Forces 17 181 17 [1,3,0,15,0,12,9,14,0,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step112400 : Forces 17 181 16 [1,3,0,15,0,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142152⟩, True.intro⟩, step142153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142154⟩, True.intro⟩, step142155⟩, True.intro⟩, step142156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142157 : Forces 17 181 17 [1,3,0,0,15,12,9,14,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142158 : Forces 17 181 17 [1,3,16,0,15,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165319 : Forces 17 181 18 [1,3,0,16,15,12,9,14,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165320 : Forces 17 181 18 [1,3,17,16,15,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165321 : Forces 17 181 18 [1,3,0,16,15,12,9,14,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step165322 : Forces 17 181 18 [1,3,0,16,15,12,9,14,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165323 : Forces 17 181 18 [1,3,0,16,15,12,9,14,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142159 : Forces 17 181 17 [1,3,0,16,15,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165321⟩, True.intro⟩, step165322⟩, True.intro⟩, step165323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165324 : Forces 17 181 18 [1,3,0,0,15,12,9,14,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step165325 : Forces 17 181 18 [1,3,17,0,15,12,9,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174953 : Forces 17 181 19 [1,3,0,17,15,12,9,14,16,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174954 : Forces 17 181 19 [1,3,18,17,15,12,9,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 38 ?_
  decide +kernel

theorem step174955 : Forces 17 181 19 [1,3,0,17,15,12,9,14,16,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step174956 : Forces 17 181 19 [1,3,0,17,15,12,9,14,16,8,0,10,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step165326 : Forces 17 181 18 [1,3,0,17,15,12,9,14,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174955⟩, True.intro⟩, step174956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165327 : Forces 17 181 18 [1,3,0,0,15,12,9,14,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165328 : Forces 17 181 18 [1,3,0,0,15,12,9,14,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step142160 : Forces 17 181 17 [1,3,0,0,15,12,9,14,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165325⟩, step165326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165327⟩, True.intro⟩, step165328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165329 : Forces 17 181 18 [1,3,0,0,15,12,9,14,0,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165330 : Forces 17 181 18 [1,3,17,0,15,12,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174957 : Forces 17 181 19 [1,3,0,17,15,12,9,14,0,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174958 : Forces 17 181 19 [1,3,18,17,15,12,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 35 ?_
  decide +kernel

theorem step174959 : Forces 17 181 19 [1,3,0,17,15,12,9,14,18,8,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step174960 : Forces 17 181 19 [1,3,0,17,15,12,9,14,0,8,16,10,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step165331 : Forces 17 181 18 [1,3,0,17,15,12,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165332 : Forces 17 181 18 [1,3,0,0,15,12,9,14,17,8,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(526,p 0x8506b0835641aa1cd4913c718838c2),(527,p 0x1ad6891c318818c2),(526,p 0x1218c6)] ?_
  decide +kernel

theorem step165333 : Forces 17 181 18 [1,3,0,0,15,12,9,14,0,8,16,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142161 : Forces 17 181 17 [1,3,0,0,15,12,9,14,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165330⟩, step165331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142162 : Forces 17 181 17 [1,3,0,0,15,12,9,14,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112401 : Forces 17 181 16 [1,3,0,0,15,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142158⟩, step142159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142160⟩, True.intro⟩, step142161⟩, True.intro⟩, step142162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112402 : Forces 17 181 16 [1,3,0,0,0,12,9,14,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112403 : Forces 17 181 16 [1,3,0,0,0,12,9,14,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112404 : Forces 17 181 16 [1,3,0,0,0,12,9,14,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89758 : Forces 17 181 15 [1,3,0,0,0,12,9,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112399⟩, step112400⟩, step112401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112402⟩, True.intro⟩, step112403⟩, True.intro⟩, step112404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112405 : Forces 17 181 16 [1,3,0,0,0,12,9,0,14,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step112406 : Forces 17 181 16 [1,3,15,0,0,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step142163 : Forces 17 181 17 [1,3,0,15,0,12,9,0,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step142164 : Forces 17 181 17 [1,3,16,15,0,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(143,p 0x10a0d61d316a18b49729071283111ca40c51862883142),(571,p 0x4283586cc5a862d254941c420c3c62902946),(429,p 0x2141ac3262d42d692a4a0e21061e3148),(2571,p 0x16b588420294a)] ?_
  decide +kernel

theorem step165334 : Forces 17 181 18 [1,3,0,15,16,12,9,0,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165335 : Forces 17 181 18 [1,3,17,15,16,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165336 : Forces 17 181 18 [1,3,0,15,16,12,9,17,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step174961 : Forces 17 181 19 [1,3,0,15,16,12,9,0,14,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174962 : Forces 17 181 19 [1,3,18,15,16,12,9,0,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step174963 : Forces 17 181 19 [1,3,0,15,16,12,9,18,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step174964 : Forces 17 181 19 [1,3,0,15,16,12,9,0,14,8,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step165337 : Forces 17 181 18 [1,3,0,15,16,12,9,0,14,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165338 : Forces 17 181 18 [1,3,0,15,16,12,9,0,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step142165 : Forces 17 181 17 [1,3,0,15,16,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165336⟩, True.intro⟩, True.intro⟩, step165337⟩, True.intro⟩, step165338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165339 : Forces 17 181 18 [1,3,0,15,0,12,9,16,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165340 : Forces 17 181 18 [1,3,17,15,0,12,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165341 : Forces 17 181 18 [1,3,0,15,17,12,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step165342 : Forces 17 181 18 [1,3,0,15,0,12,9,16,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step165343 : Forces 17 181 18 [1,3,0,15,0,12,9,16,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step142166 : Forces 17 181 17 [1,3,0,15,0,12,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165340⟩, True.intro⟩, step165341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165342⟩, True.intro⟩, step165343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165344 : Forces 17 181 18 [1,3,0,15,0,12,9,0,14,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step165345 : Forces 17 181 18 [1,3,17,15,0,12,9,0,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165346 : Forces 17 181 18 [1,3,0,15,17,12,9,0,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step165347 : Forces 17 181 18 [1,3,0,15,0,12,9,17,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step165348 : Forces 17 181 18 [1,3,0,15,0,12,9,0,14,8,16,10,17,6,5,2] [] Required := by
  refine collision 8 11 11 15 38 ?_
  decide +kernel

theorem step142167 : Forces 17 181 17 [1,3,0,15,0,12,9,0,14,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165345⟩, True.intro⟩, step165346⟩, True.intro⟩, True.intro⟩, step165347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142168 : Forces 17 181 17 [1,3,0,15,0,12,9,0,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step112407 : Forces 17 181 16 [1,3,0,15,0,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142164⟩, True.intro⟩, step142165⟩, True.intro⟩, True.intro⟩, step142166⟩, True.intro⟩, True.intro⟩, step142167⟩, True.intro⟩, step142168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142169 : Forces 17 181 17 [1,3,0,0,15,12,9,0,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step142170 : Forces 17 181 17 [1,3,16,0,15,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step165349 : Forces 17 181 18 [1,3,0,16,15,12,9,0,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165350 : Forces 17 181 18 [1,3,17,16,15,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step165351 : Forces 17 181 18 [1,3,0,16,15,12,9,17,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step165352 : Forces 17 181 18 [1,3,0,16,15,12,9,0,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165353 : Forces 17 181 18 [1,3,0,16,15,12,9,0,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step142171 : Forces 17 181 17 [1,3,0,16,15,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165351⟩, True.intro⟩, True.intro⟩, step165352⟩, True.intro⟩, step165353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165354 : Forces 17 181 18 [1,3,0,0,15,12,9,16,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step165355 : Forces 17 181 18 [1,3,17,0,15,12,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174965 : Forces 17 181 19 [1,3,0,17,15,12,9,16,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174966 : Forces 17 181 19 [1,3,18,17,15,12,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174967 : Forces 17 181 19 [1,3,0,17,15,12,9,16,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step174968 : Forces 17 181 19 [1,3,0,17,15,12,9,16,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 6 9 11 15 39 ?_
  decide +kernel

theorem step165356 : Forces 17 181 18 [1,3,0,17,15,12,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174967⟩, True.intro⟩, step174968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165357 : Forces 17 181 18 [1,3,0,0,15,12,9,16,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165358 : Forces 17 181 18 [1,3,0,0,15,12,9,16,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step142172 : Forces 17 181 17 [1,3,0,0,15,12,9,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165355⟩, step165356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165357⟩, True.intro⟩, step165358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142173 : Forces 17 181 17 [1,3,0,0,15,12,9,0,14,8,16,10,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step142174 : Forces 17 181 17 [1,3,0,0,15,12,9,0,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112408 : Forces 17 181 16 [1,3,0,0,15,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142170⟩, step142171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142172⟩, True.intro⟩, True.intro⟩, step142173⟩, True.intro⟩, step142174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142175 : Forces 17 181 17 [1,3,0,0,0,12,9,15,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step142176 : Forces 17 181 17 [1,3,16,0,0,12,9,15,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x213dac3262d42d691e68841842082102),(667,p 0x1ad6992d6a1a2108),(1333,p 0x2d6b162108)] ?_
  decide +kernel

theorem step142177 : Forces 17 181 17 [1,3,0,16,0,12,9,15,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 4999 [(96,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(481,p 0x213dac3262d42d691e314824418820c2),(673,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step142178 : Forces 17 181 17 [1,3,0,0,16,12,9,15,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step142179 : Forces 17 181 17 [1,3,0,0,0,12,9,15,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step142180 : Forces 17 181 17 [1,3,0,0,0,12,9,15,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step112409 : Forces 17 181 16 [1,3,0,0,0,12,9,15,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142176⟩, step142177⟩, step142178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142179⟩, True.intro⟩, step142180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112410 : Forces 17 181 16 [1,3,0,0,0,12,9,0,14,8,15,10,0,6,5,2] [] Required := by
  refine priced 9999 [(430,p 0x2141ac20d5906a8735264c41c5a0c5513c718838c2),(215,p 0x427b5854941c420c3cd24418820c2),(753,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step112411 : Forces 17 181 16 [1,3,0,0,0,12,9,0,14,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89759 : Forces 17 181 15 [1,3,0,0,0,12,9,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112406⟩, step112407⟩, step112408⟩, True.intro⟩, True.intro⟩, step112409⟩, True.intro⟩, True.intro⟩, step112410⟩, True.intro⟩, step112411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89760 : Forces 17 181 15 [1,3,0,0,0,12,9,0,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 10006 [(185,p 0x42835841ab20d51d64c41c5a0c5513c718838c2),(185,p 0x42835841ab20d51964b41c520c4d13c718838c2),(186,p 0x42835841ab20d51964b41c520c44f34618830c2),(740,p 0xd6b4aa2420e2c91c318818c2)] ?_
  decide +kernel

theorem step89761 : Forces 17 181 15 [1,3,0,0,0,12,9,0,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step71598 : Forces 17 181 14 [1,3,0,0,0,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89755⟩, step89756⟩, step89757⟩, True.intro⟩, True.intro⟩, step89758⟩, step89759⟩, True.intro⟩, step89760⟩, True.intro⟩, step89761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53337 : Forces 17 181 13 [1,3,0,0,0,12,9,0,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71598
  decide +kernel

end Pure17L181
