import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90098 : Forces 17 181 15 [1,3,0,0,0,12,10,0,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step90099 : Forces 17 181 15 [1,3,14,0,0,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step113126 : Forces 17 181 16 [1,3,0,14,0,12,10,0,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step113127 : Forces 17 181 16 [1,3,15,14,0,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step143267 : Forces 17 181 17 [1,3,0,14,15,12,10,0,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c96838a4184a0a34618830c2),(4,p 0x10a0d621356a32b96838a418420a34618830c2),(12,p 0x10a0d61d356a32b948389418420a34518828c2),(8,p 0x84d6b0c98b51754941c420c24418820c2),(4,p 0x6b5a64b5a8aa2420e1c318818c2),(2,p 0x6b5a2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step143268 : Forces 17 181 17 [1,3,16,14,15,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d61d356a32b948389418420a),(1,p 0x2d6b264210)] ?_
  decide +kernel

theorem step143269 : Forces 17 181 17 [1,3,0,14,15,12,10,16,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(508,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(339,p 0x16b5894a418c6),(339,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step166134 : Forces 17 181 18 [1,3,0,14,15,12,10,0,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step166135 : Forces 17 181 18 [1,3,17,14,15,12,10,0,16,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step166136 : Forces 17 181 18 [1,3,0,14,15,12,10,17,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 41 ?_
  decide +kernel

theorem step166137 : Forces 17 181 18 [1,3,0,14,15,12,10,0,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 41 ?_
  decide +kernel

theorem step166138 : Forces 17 181 18 [1,3,0,14,15,12,10,0,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 37 ?_
  decide +kernel

theorem step143270 : Forces 17 181 17 [1,3,0,14,15,12,10,0,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166136⟩, True.intro⟩, True.intro⟩, step166137⟩, True.intro⟩, step166138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143271 : Forces 17 181 17 [1,3,0,14,15,12,10,0,0,8,16,9,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0d6106ac83546d92d0714830941442083c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step143272 : Forces 17 181 17 [1,3,0,14,15,12,10,0,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113128 : Forces 17 181 16 [1,3,0,14,15,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143269⟩, step143270⟩, True.intro⟩, step143271⟩, True.intro⟩, step143272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143273 : Forces 17 181 17 [1,3,0,14,0,12,10,15,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143274 : Forces 17 181 17 [1,3,16,14,0,12,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step166139 : Forces 17 181 18 [1,3,0,14,16,12,10,15,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step175417 : Forces 17 181 19 [1,3,17,14,16,12,10,15,0,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step175418 : Forces 17 181 19 [1,3,17,14,16,12,10,15,18,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 51 ?_
  decide +kernel

theorem step175419 : Forces 17 181 19 [1,3,17,14,16,12,10,15,0,8,18,9,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step175420 : Forces 17 181 19 [1,3,17,14,16,12,10,15,0,8,0,9,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step166140 : Forces 17 181 18 [1,3,17,14,16,12,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175418⟩, True.intro⟩, step175419⟩, True.intro⟩, step175420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166141 : Forces 17 181 18 [1,3,0,14,16,12,10,15,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step166142 : Forces 17 181 18 [1,3,0,14,16,12,10,15,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step166143 : Forces 17 181 18 [1,3,0,14,16,12,10,15,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143275 : Forces 17 181 17 [1,3,0,14,16,12,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166141⟩, True.intro⟩, step166142⟩, True.intro⟩, step166143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166144 : Forces 17 181 18 [1,3,0,14,0,12,10,15,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step166145 : Forces 17 181 18 [1,3,17,14,0,12,10,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step166146 : Forces 17 181 18 [1,3,0,14,17,12,10,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step166147 : Forces 17 181 18 [1,3,0,14,0,12,10,15,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step166148 : Forces 17 181 18 [1,3,0,14,0,12,10,15,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 10 11 16 39 ?_
  decide +kernel

theorem step143276 : Forces 17 181 17 [1,3,0,14,0,12,10,15,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166145⟩, True.intro⟩, step166146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166147⟩, True.intro⟩, step166148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143277 : Forces 17 181 17 [1,3,0,14,0,12,10,15,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step143278 : Forces 17 181 17 [1,3,0,14,0,12,10,15,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113129 : Forces 17 181 16 [1,3,0,14,0,12,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143274⟩, True.intro⟩, step143275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143276⟩, True.intro⟩, step143277⟩, True.intro⟩, step143278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143279 : Forces 17 181 17 [1,3,0,14,0,12,10,0,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step143280 : Forces 17 181 17 [1,3,16,14,0,12,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(143,p 0x10a0d61d316a18b49729071283111ca40c51862883142),(571,p 0x4283586cc5a862d254941c420c3c62902946),(429,p 0x2141ac3262d42d692a4a0e21061e3148),(2571,p 0x16b588420294a)] ?_
  decide +kernel

theorem step166149 : Forces 17 181 18 [1,3,0,14,16,12,10,0,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step166150 : Forces 17 181 18 [1,3,17,14,16,12,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d254a41c420c),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step166151 : Forces 17 181 18 [1,3,0,14,16,12,10,17,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step175421 : Forces 17 181 19 [1,3,0,14,16,12,10,0,15,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175422 : Forces 17 181 19 [1,3,18,14,16,12,10,0,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step175423 : Forces 17 181 19 [1,3,0,14,16,12,10,18,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 40 ?_
  decide +kernel

theorem step175424 : Forces 17 181 19 [1,3,0,14,16,12,10,0,15,8,17,9,18,6,5,2] [] Required := by
  refine collision 8 11 11 16 40 ?_
  decide +kernel

theorem step166152 : Forces 17 181 18 [1,3,0,14,16,12,10,0,15,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166153 : Forces 17 181 18 [1,3,0,14,16,12,10,0,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143281 : Forces 17 181 17 [1,3,0,14,16,12,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166151⟩, True.intro⟩, True.intro⟩, step166152⟩, True.intro⟩, step166153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166154 : Forces 17 181 18 [1,3,0,14,0,12,10,16,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step166155 : Forces 17 181 18 [1,3,17,14,0,12,10,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step166156 : Forces 17 181 18 [1,3,0,14,17,12,10,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step166157 : Forces 17 181 18 [1,3,0,14,0,12,10,16,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step166158 : Forces 17 181 18 [1,3,0,14,0,12,10,16,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step143282 : Forces 17 181 17 [1,3,0,14,0,12,10,16,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166155⟩, True.intro⟩, step166156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166157⟩, True.intro⟩, step166158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166159 : Forces 17 181 18 [1,3,0,14,0,12,10,0,15,8,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166160 : Forces 17 181 18 [1,3,17,14,0,12,10,0,15,8,16,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step166161 : Forces 17 181 18 [1,3,0,14,17,12,10,0,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step166162 : Forces 17 181 18 [1,3,0,14,0,12,10,17,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step166163 : Forces 17 181 18 [1,3,0,14,0,12,10,0,15,8,16,9,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step143283 : Forces 17 181 17 [1,3,0,14,0,12,10,0,15,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166160⟩, True.intro⟩, step166161⟩, True.intro⟩, True.intro⟩, step166162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143284 : Forces 17 181 17 [1,3,0,14,0,12,10,0,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113130 : Forces 17 181 16 [1,3,0,14,0,12,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143280⟩, True.intro⟩, step143281⟩, True.intro⟩, True.intro⟩, step143282⟩, True.intro⟩, True.intro⟩, step143283⟩, True.intro⟩, step143284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143285 : Forces 17 181 17 [1,3,0,14,0,12,10,0,0,8,15,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step143286 : Forces 17 181 17 [1,3,16,14,0,12,10,0,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c8420294a)] ?_
  decide +kernel

theorem step143287 : Forces 17 181 17 [1,3,0,14,16,12,10,0,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0d6106ac83546d92d0714830941442083c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step166164 : Forces 17 181 18 [1,3,0,14,0,12,10,16,0,8,15,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step175425 : Forces 17 181 19 [1,3,17,14,0,12,10,16,0,8,15,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d271493131ca40c51862883142),(4,p 0x8506b0835635aa325a502d271493111ca40c51862883142),(12,p 0x8506b0735635aa325a5029271293111ca40c51852882942),(8,p 0x2135ac2e525025271e2948),(4,p 0x1ad68a4a4314a),(2,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step175426 : Forces 17 181 19 [1,3,17,14,18,12,10,16,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 32 ?_
  decide +kernel

theorem step175427 : Forces 17 181 19 [1,3,17,14,0,12,10,16,18,8,15,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step175428 : Forces 17 181 19 [1,3,17,14,0,12,10,16,0,8,15,9,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step166165 : Forces 17 181 18 [1,3,17,14,0,12,10,16,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166166 : Forces 17 181 18 [1,3,0,14,17,12,10,16,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step175429 : Forces 17 181 19 [1,3,0,14,0,12,10,16,17,8,15,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175430 : Forces 17 181 19 [1,3,18,14,0,12,10,16,17,8,15,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 32 ?_
  decide +kernel

theorem step175431 : Forces 17 181 19 [1,3,0,14,18,12,10,16,17,8,15,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 32 ?_
  decide +kernel

theorem step175432 : Forces 17 181 19 [1,3,0,14,0,12,10,16,17,8,15,9,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step166167 : Forces 17 181 18 [1,3,0,14,0,12,10,16,17,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175430⟩, True.intro⟩, step175431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166168 : Forces 17 181 18 [1,3,0,14,0,12,10,16,0,8,15,9,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step143288 : Forces 17 181 17 [1,3,0,14,0,12,10,16,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166165⟩, True.intro⟩, step166166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143289 : Forces 17 181 17 [1,3,0,14,0,12,10,0,16,8,15,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step143290 : Forces 17 181 17 [1,3,0,14,0,12,10,0,0,8,15,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113131 : Forces 17 181 16 [1,3,0,14,0,12,10,0,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143286⟩, True.intro⟩, step143287⟩, True.intro⟩, True.intro⟩, step143288⟩, step143289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113132 : Forces 17 181 16 [1,3,0,14,0,12,10,0,0,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step90100 : Forces 17 181 15 [1,3,0,14,0,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113127⟩, True.intro⟩, step113128⟩, True.intro⟩, True.intro⟩, step113129⟩, step113130⟩, True.intro⟩, step113131⟩, True.intro⟩, step113132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113133 : Forces 17 181 16 [1,3,0,0,14,12,10,0,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step113134 : Forces 17 181 16 [1,3,15,0,14,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step113135 : Forces 17 181 16 [1,3,0,15,14,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x2141ac4282d46d92d0714830941442083c718838c2),(492,p 0x10a0d61b316a32a948389418420a2c518828c2),(655,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step143291 : Forces 17 181 17 [1,3,0,0,14,12,10,15,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step166169 : Forces 17 181 18 [1,3,16,0,14,12,10,15,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step166170 : Forces 17 181 18 [1,3,16,17,14,12,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step166171 : Forces 17 181 18 [1,3,16,0,14,12,10,15,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step166172 : Forces 17 181 18 [1,3,16,0,14,12,10,15,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166173 : Forces 17 181 18 [1,3,16,0,14,12,10,15,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 37 ?_
  decide +kernel

theorem step143292 : Forces 17 181 17 [1,3,16,0,14,12,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166171⟩, True.intro⟩, step166172⟩, True.intro⟩, step166173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166174 : Forces 17 181 18 [1,3,0,16,14,12,10,15,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166175 : Forces 17 181 18 [1,3,17,16,14,12,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step166176 : Forces 17 181 18 [1,3,0,16,14,12,10,15,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step166177 : Forces 17 181 18 [1,3,0,16,14,12,10,15,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166178 : Forces 17 181 18 [1,3,0,16,14,12,10,15,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143293 : Forces 17 181 17 [1,3,0,16,14,12,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166176⟩, True.intro⟩, step166177⟩, True.intro⟩, step166178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166179 : Forces 17 181 18 [1,3,0,0,14,12,10,15,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step175433 : Forces 17 181 19 [1,3,17,0,14,12,10,15,16,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175434 : Forces 17 181 19 [1,3,17,18,14,12,10,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step175435 : Forces 17 181 19 [1,3,17,0,14,12,10,15,16,8,18,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step175436 : Forces 17 181 19 [1,3,17,0,14,12,10,15,16,8,0,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step166180 : Forces 17 181 18 [1,3,17,0,14,12,10,15,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175435⟩, True.intro⟩, step175436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166181 : Forces 17 181 18 [1,3,0,17,14,12,10,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step166182 : Forces 17 181 18 [1,3,0,0,14,12,10,15,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166183 : Forces 17 181 18 [1,3,0,0,14,12,10,15,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 10 11 16 39 ?_
  decide +kernel

theorem step143294 : Forces 17 181 17 [1,3,0,0,14,12,10,15,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166180⟩, step166181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166182⟩, True.intro⟩, step166183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143295 : Forces 17 181 17 [1,3,0,0,14,12,10,15,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step143296 : Forces 17 181 17 [1,3,0,0,14,12,10,15,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113136 : Forces 17 181 16 [1,3,0,0,14,12,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143292⟩, step143293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143294⟩, True.intro⟩, step143295⟩, True.intro⟩, step143296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143297 : Forces 17 181 17 [1,3,0,0,14,12,10,0,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step143298 : Forces 17 181 17 [1,3,16,0,14,12,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step166184 : Forces 17 181 18 [1,3,0,16,14,12,10,0,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step166185 : Forces 17 181 18 [1,3,17,16,14,12,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step166186 : Forces 17 181 18 [1,3,0,16,14,12,10,17,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step166187 : Forces 17 181 18 [1,3,0,16,14,12,10,0,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166188 : Forces 17 181 18 [1,3,0,16,14,12,10,0,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143299 : Forces 17 181 17 [1,3,0,16,14,12,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166186⟩, True.intro⟩, True.intro⟩, step166187⟩, True.intro⟩, step166188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143300 : Forces 17 181 17 [1,3,0,0,14,12,10,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step143301 : Forces 17 181 17 [1,3,0,0,14,12,10,0,15,8,16,9,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step143302 : Forces 17 181 17 [1,3,0,0,14,12,10,0,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113137 : Forces 17 181 16 [1,3,0,0,14,12,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143298⟩, step143299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143300⟩, True.intro⟩, True.intro⟩, step143301⟩, True.intro⟩, step143302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113138 : Forces 17 181 16 [1,3,0,0,14,12,10,0,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 10007 [(185,p 0x2141ac20d5906a8db2620e2d061482913c718838c2),(371,p 0x2141ac20d5906a8db25a0e29061282913c718838c2),(555,p 0x35ad2a89083891c318818c2)] ?_
  decide +kernel

theorem step113139 : Forces 17 181 16 [1,3,0,0,14,12,10,0,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90101 : Forces 17 181 15 [1,3,0,0,14,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113134⟩, step113135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113136⟩, step113137⟩, True.intro⟩, step113138⟩, True.intro⟩, step113139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113140 : Forces 17 181 16 [1,3,0,0,0,12,10,14,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step113141 : Forces 17 181 16 [1,3,15,0,0,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step143303 : Forces 17 181 17 [1,3,0,15,0,12,10,14,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143304 : Forces 17 181 17 [1,3,16,15,0,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step166189 : Forces 17 181 18 [1,3,0,15,16,12,10,14,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166190 : Forces 17 181 18 [1,3,17,15,16,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step166191 : Forces 17 181 18 [1,3,0,15,16,12,10,14,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step175437 : Forces 17 181 19 [1,3,0,15,16,12,10,14,0,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175438 : Forces 17 181 19 [1,3,18,15,16,12,10,14,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step175439 : Forces 17 181 19 [1,3,0,15,16,12,10,14,18,8,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step175440 : Forces 17 181 19 [1,3,0,15,16,12,10,14,0,8,17,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166192 : Forces 17 181 18 [1,3,0,15,16,12,10,14,0,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166193 : Forces 17 181 18 [1,3,0,15,16,12,10,14,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step143305 : Forces 17 181 17 [1,3,0,15,16,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166191⟩, True.intro⟩, step166192⟩, True.intro⟩, step166193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143306 : Forces 17 181 17 [1,3,0,15,0,12,10,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step143307 : Forces 17 181 17 [1,3,0,15,0,12,10,14,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step143308 : Forces 17 181 17 [1,3,0,15,0,12,10,14,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113142 : Forces 17 181 16 [1,3,0,15,0,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143304⟩, True.intro⟩, step143305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143306⟩, True.intro⟩, step143307⟩, True.intro⟩, step143308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143309 : Forces 17 181 17 [1,3,0,0,15,12,10,14,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143310 : Forces 17 181 17 [1,3,16,0,15,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step166194 : Forces 17 181 18 [1,3,0,16,15,12,10,14,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166195 : Forces 17 181 18 [1,3,17,16,15,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step166196 : Forces 17 181 18 [1,3,0,16,15,12,10,14,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step175441 : Forces 17 181 19 [1,3,0,16,15,12,10,14,0,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175442 : Forces 17 181 19 [1,3,18,16,15,12,10,14,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step175443 : Forces 17 181 19 [1,3,0,16,15,12,10,14,18,8,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step175444 : Forces 17 181 19 [1,3,0,16,15,12,10,14,0,8,17,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166197 : Forces 17 181 18 [1,3,0,16,15,12,10,14,0,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166198 : Forces 17 181 18 [1,3,0,16,15,12,10,14,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 37 ?_
  decide +kernel

theorem step143311 : Forces 17 181 17 [1,3,0,16,15,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166196⟩, True.intro⟩, step166197⟩, True.intro⟩, step166198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143312 : Forces 17 181 17 [1,3,0,0,15,12,10,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step143313 : Forces 17 181 17 [1,3,0,0,15,12,10,14,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step143314 : Forces 17 181 17 [1,3,0,0,15,12,10,14,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step113143 : Forces 17 181 16 [1,3,0,0,15,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143310⟩, step143311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143312⟩, True.intro⟩, step143313⟩, True.intro⟩, step143314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143315 : Forces 17 181 17 [1,3,0,0,0,12,10,14,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step143316 : Forces 17 181 17 [1,3,16,0,0,12,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x213dac3262d42d691e68841842082102),(667,p 0x1ad6992d6a1a2108),(1333,p 0x2d6b162108)] ?_
  decide +kernel

theorem step143317 : Forces 17 181 17 [1,3,0,16,0,12,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step166199 : Forces 17 181 18 [1,3,0,0,16,12,10,14,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step175445 : Forces 17 181 19 [1,3,17,0,16,12,10,14,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175446 : Forces 17 181 19 [1,3,17,18,16,12,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 39 ?_
  decide +kernel

theorem step177479 : Forces 17 181 20 [1,3,17,0,16,12,10,14,15,8,18,9,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177480 : Forces 17 181 20 [1,3,17,19,16,12,10,14,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 35 ?_
  decide +kernel

theorem step177481 : Forces 17 181 20 [1,3,17,0,16,12,10,14,15,8,18,9,19,6,5,2] [] Required := by
  refine collision 8 11 11 16 41 ?_
  decide +kernel

theorem step175447 : Forces 17 181 19 [1,3,17,0,16,12,10,14,15,8,18,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step177479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175448 : Forces 17 181 19 [1,3,17,0,16,12,10,14,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166200 : Forces 17 181 18 [1,3,17,0,16,12,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175447⟩, True.intro⟩, step175448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175449 : Forces 17 181 19 [1,3,0,17,16,12,10,14,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175450 : Forces 17 181 19 [1,3,18,17,16,12,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 39 ?_
  decide +kernel

theorem step175451 : Forces 17 181 19 [1,3,0,17,16,12,10,14,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 55 ?_
  decide +kernel

theorem step175452 : Forces 17 181 19 [1,3,0,17,16,12,10,14,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166201 : Forces 17 181 18 [1,3,0,17,16,12,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175451⟩, True.intro⟩, step175452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175453 : Forces 17 181 19 [1,3,0,0,16,12,10,14,15,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(8,p 0x42835841ab1ad50f34618830c2),(12,p 0x42835839ab1ad50f34518828c2),(8,p 0x109ad60b24418820c2),(6,p 0x1ad6891c318818c2)] ?_
  decide +kernel

theorem step175454 : Forces 17 181 19 [1,3,18,0,16,12,10,14,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step175455 : Forces 17 181 19 [1,3,0,18,16,12,10,14,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 34 ?_
  decide +kernel

theorem step175456 : Forces 17 181 19 [1,3,0,0,16,12,10,14,15,8,17,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166202 : Forces 17 181 18 [1,3,0,0,16,12,10,14,15,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175454⟩, step175455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166203 : Forces 17 181 18 [1,3,0,0,16,12,10,14,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step143318 : Forces 17 181 17 [1,3,0,0,16,12,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166200⟩, step166201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166202⟩, True.intro⟩, step166203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143319 : Forces 17 181 17 [1,3,0,0,0,12,10,14,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step143320 : Forces 17 181 17 [1,3,0,0,0,12,10,14,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113144 : Forces 17 181 16 [1,3,0,0,0,12,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143316⟩, step143317⟩, step143318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143319⟩, True.intro⟩, step143320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113145 : Forces 17 181 16 [1,3,0,0,0,12,10,14,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step113146 : Forces 17 181 16 [1,3,0,0,0,12,10,14,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step90102 : Forces 17 181 15 [1,3,0,0,0,12,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113141⟩, step113142⟩, step113143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113144⟩, True.intro⟩, step113145⟩, True.intro⟩, step113146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90103 : Forces 17 181 15 [1,3,0,0,0,12,10,0,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step90104 : Forces 17 181 15 [1,3,0,0,0,12,10,0,0,8,14,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step90105 : Forces 17 181 15 [1,3,0,0,0,12,10,0,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step71641 : Forces 17 181 14 [1,3,0,0,0,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90099⟩, step90100⟩, step90101⟩, True.intro⟩, True.intro⟩, step90102⟩, step90103⟩, True.intro⟩, step90104⟩, True.intro⟩, step90105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53472 : Forces 17 181 13 [1,3,0,0,0,12,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71641
  decide +kernel

end Pure17L181
