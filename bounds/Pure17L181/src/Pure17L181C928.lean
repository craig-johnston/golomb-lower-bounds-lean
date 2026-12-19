import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87642 : Forces 17 181 15 [1,3,0,0,0,8,0,0,9,10,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step87643 : Forces 17 181 15 [1,3,14,0,0,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step107897 : Forces 17 181 16 [1,3,0,14,0,8,0,0,9,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step107898 : Forces 17 181 16 [1,3,15,14,0,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step135935 : Forces 17 181 17 [1,3,0,14,15,8,0,0,9,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step135936 : Forces 17 181 17 [1,3,16,14,15,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step160244 : Forces 17 181 18 [1,3,0,14,15,8,16,0,9,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160245 : Forces 17 181 18 [1,3,17,14,15,8,16,0,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab50c5a4b948389418420a),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step160246 : Forces 17 181 18 [1,3,0,14,15,8,16,17,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x8506b109ab50c5a462d034618830c2),(277,p 0x8506b0e98b50c5a45ad034618830c2)] ?_
  decide +kernel

theorem step160247 : Forces 17 181 18 [1,3,0,14,15,8,16,0,9,10,17,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step160248 : Forces 17 181 18 [1,3,0,14,15,8,16,0,9,10,0,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step135937 : Forces 17 181 17 [1,3,0,14,15,8,16,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160246⟩, True.intro⟩, True.intro⟩, step160247⟩, True.intro⟩, step160248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135938 : Forces 17 181 17 [1,3,0,14,15,8,0,16,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x10a0d621356a18b48c5a0a94730939439c834618830c2),(277,p 0x10a0d61d316a18b48b5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step135939 : Forces 17 181 17 [1,3,0,14,15,8,0,0,9,10,16,12,0,6,5,2] [] Required := by
  refine priced 9998 [(385,p 0x8506b0835639aa32a94730939439c834618830c2),(384,p 0x8506b07b5635aa2ea94730839439c834618830c2),(769,p 0x44739c18c6)] ?_
  decide +kernel

theorem step135940 : Forces 17 181 17 [1,3,0,14,15,8,0,0,9,10,0,12,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step107899 : Forces 17 181 16 [1,3,0,14,15,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135937⟩, step135938⟩, True.intro⟩, True.intro⟩, step135939⟩, True.intro⟩, step135940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135941 : Forces 17 181 17 [1,3,0,14,0,8,15,0,9,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step135942 : Forces 17 181 17 [1,3,16,14,0,8,15,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step160249 : Forces 17 181 18 [1,3,0,14,16,8,15,0,9,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160250 : Forces 17 181 18 [1,3,17,14,16,8,15,0,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab50c5a4b948389418420a),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step160251 : Forces 17 181 18 [1,3,0,14,16,8,15,17,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x42735864c5a85ad224418820c2)] ?_
  decide +kernel

theorem step160252 : Forces 17 181 18 [1,3,0,14,16,8,15,0,9,10,17,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step160253 : Forces 17 181 18 [1,3,0,14,16,8,15,0,9,10,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step135943 : Forces 17 181 17 [1,3,0,14,16,8,15,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160251⟩, True.intro⟩, True.intro⟩, step160252⟩, True.intro⟩, step160253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135944 : Forces 17 181 17 [1,3,0,14,0,8,15,16,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step160254 : Forces 17 181 18 [1,3,0,14,0,8,15,0,9,10,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160255 : Forces 17 181 18 [1,3,17,14,0,8,15,0,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step173221 : Forces 17 181 19 [1,3,0,14,17,8,15,0,9,10,16,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173222 : Forces 17 181 19 [1,3,18,14,17,8,15,0,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step177888 : Forces 17 181 21 [1,3,0,14,17,8,15,18,9,10,16,12,0,6,5,2] [20] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177889 : Forces 17 181 21 [1,3,20,14,17,8,15,18,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step177890 : Forces 17 181 21 [1,3,0,14,17,8,15,18,9,10,16,12,20,6,5,2] [] Required := by
  refine collision 6 8 12 16 33 ?_
  decide +kernel

theorem step177069 : Forces 17 181 20 [1,3,0,14,17,8,15,18,9,10,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173223 : Forces 17 181 19 [1,3,0,14,17,8,15,18,9,10,16,12,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step177069
  decide +kernel

theorem step173224 : Forces 17 181 19 [1,3,0,14,17,8,15,0,9,10,16,12,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step160256 : Forces 17 181 18 [1,3,0,14,17,8,15,0,9,10,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160257 : Forces 17 181 18 [1,3,0,14,0,8,15,17,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160258 : Forces 17 181 18 [1,3,0,14,0,8,15,0,9,10,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step135945 : Forces 17 181 17 [1,3,0,14,0,8,15,0,9,10,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160255⟩, True.intro⟩, step160256⟩, True.intro⟩, True.intro⟩, step160257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135946 : Forces 17 181 17 [1,3,0,14,0,8,15,0,9,10,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step107900 : Forces 17 181 16 [1,3,0,14,0,8,15,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135942⟩, True.intro⟩, step135943⟩, True.intro⟩, True.intro⟩, step135944⟩, True.intro⟩, True.intro⟩, step135945⟩, True.intro⟩, step135946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107901 : Forces 17 181 16 [1,3,0,14,0,8,0,15,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 10004 [(143,p 0x2141ac4272d4316918b41728e626394834618830c2),(143,p 0x2141ac426ad4316918b41528e626394834618830c2),(143,p 0x2141ac426ad4316918b41528e622394834618830c2),(714,p 0x109cd619316a16b49320e61e314824418820c2),(571,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step135947 : Forces 17 181 17 [1,3,0,14,0,8,0,0,9,10,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step135948 : Forces 17 181 17 [1,3,16,14,0,8,0,0,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step135949 : Forces 17 181 17 [1,3,0,14,16,8,0,0,9,10,15,12,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b0835635aa32a94730839439c834618830c2),(1,p 0x44739c18c6)] ?_
  decide +kernel

theorem step160259 : Forces 17 181 18 [1,3,0,14,0,8,16,0,9,10,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160260 : Forces 17 181 18 [1,3,17,14,0,8,16,0,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step160261 : Forces 17 181 18 [1,3,0,14,17,8,16,0,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step173225 : Forces 17 181 19 [1,3,0,14,0,8,16,17,9,10,15,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173226 : Forces 17 181 19 [1,3,18,14,0,8,16,17,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 36 ?_
  decide +kernel

theorem step173227 : Forces 17 181 19 [1,3,0,14,18,8,16,17,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step173228 : Forces 17 181 19 [1,3,0,14,0,8,16,17,9,10,15,12,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step160262 : Forces 17 181 18 [1,3,0,14,0,8,16,17,9,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173226⟩, True.intro⟩, step173227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160263 : Forces 17 181 18 [1,3,0,14,0,8,16,0,9,10,15,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step135950 : Forces 17 181 17 [1,3,0,14,0,8,16,0,9,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160260⟩, True.intro⟩, step160261⟩, True.intro⟩, True.intro⟩, step160262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135951 : Forces 17 181 17 [1,3,0,14,0,8,0,16,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step135952 : Forces 17 181 17 [1,3,0,14,0,8,0,0,9,10,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step107902 : Forces 17 181 16 [1,3,0,14,0,8,0,0,9,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135948⟩, True.intro⟩, step135949⟩, True.intro⟩, step135950⟩, step135951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107903 : Forces 17 181 16 [1,3,0,14,0,8,0,0,9,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step87644 : Forces 17 181 15 [1,3,0,14,0,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step107897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107898⟩, True.intro⟩, step107899⟩, True.intro⟩, step107900⟩, step107901⟩, True.intro⟩, True.intro⟩, step107902⟩, True.intro⟩, step107903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107904 : Forces 17 181 16 [1,3,0,0,14,8,0,0,9,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step107905 : Forces 17 181 16 [1,3,15,0,14,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step107906 : Forces 17 181 16 [1,3,0,15,14,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac426ad4316932a94730939439c834618830c2),(208,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(208,p 0x2141ac3a62d431692ea94730839439c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step135953 : Forces 17 181 17 [1,3,0,0,14,8,15,0,9,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step135954 : Forces 17 181 17 [1,3,16,0,14,8,15,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step160264 : Forces 17 181 18 [1,3,0,16,14,8,15,0,9,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160265 : Forces 17 181 18 [1,3,17,16,14,8,15,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step173229 : Forces 17 181 19 [1,3,0,16,14,8,15,17,9,10,0,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step173230 : Forces 17 181 19 [1,3,18,16,14,8,15,17,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 1 5 6 10 51 ?_
  decide +kernel

theorem step173231 : Forces 17 181 19 [1,3,0,16,14,8,15,17,9,10,18,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 30 ?_
  decide +kernel

theorem step173232 : Forces 17 181 19 [1,3,0,16,14,8,15,17,9,10,0,12,18,6,5,2] [] Required := by
  refine collision 6 9 11 15 41 ?_
  decide +kernel

theorem step160266 : Forces 17 181 18 [1,3,0,16,14,8,15,17,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173231⟩, True.intro⟩, step173232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173233 : Forces 17 181 19 [1,3,0,16,14,8,15,0,9,10,17,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173234 : Forces 17 181 19 [1,3,18,16,14,8,15,0,9,10,17,12,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 48 ?_
  decide +kernel

theorem step173235 : Forces 17 181 19 [1,3,0,16,14,8,15,18,9,10,17,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step173236 : Forces 17 181 19 [1,3,0,16,14,8,15,0,9,10,17,12,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step160267 : Forces 17 181 18 [1,3,0,16,14,8,15,0,9,10,17,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160268 : Forces 17 181 18 [1,3,0,16,14,8,15,0,9,10,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step135955 : Forces 17 181 17 [1,3,0,16,14,8,15,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160266⟩, True.intro⟩, True.intro⟩, step160267⟩, True.intro⟩, step160268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160269 : Forces 17 181 18 [1,3,0,0,14,8,15,16,9,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160270 : Forces 17 181 18 [1,3,17,0,14,8,15,16,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step160271 : Forces 17 181 18 [1,3,0,17,14,8,15,16,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step160272 : Forces 17 181 18 [1,3,0,0,14,8,15,16,9,10,17,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step160273 : Forces 17 181 18 [1,3,0,0,14,8,15,16,9,10,0,12,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step135956 : Forces 17 181 17 [1,3,0,0,14,8,15,16,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160270⟩, step160271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160272⟩, True.intro⟩, step160273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160274 : Forces 17 181 18 [1,3,0,0,14,8,15,0,9,10,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step160275 : Forces 17 181 18 [1,3,17,0,14,8,15,0,9,10,16,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step173237 : Forces 17 181 19 [1,3,0,17,14,8,15,0,9,10,16,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173238 : Forces 17 181 19 [1,3,18,17,14,8,15,0,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 38 ?_
  decide +kernel

theorem step173239 : Forces 17 181 19 [1,3,0,17,14,8,15,18,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step173240 : Forces 17 181 19 [1,3,0,17,14,8,15,0,9,10,16,12,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step160276 : Forces 17 181 18 [1,3,0,17,14,8,15,0,9,10,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160277 : Forces 17 181 18 [1,3,0,0,14,8,15,17,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160278 : Forces 17 181 18 [1,3,0,0,14,8,15,0,9,10,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step135957 : Forces 17 181 17 [1,3,0,0,14,8,15,0,9,10,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160275⟩, step160276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135958 : Forces 17 181 17 [1,3,0,0,14,8,15,0,9,10,0,12,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step107907 : Forces 17 181 16 [1,3,0,0,14,8,15,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135954⟩, step135955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135956⟩, True.intro⟩, True.intro⟩, step135957⟩, True.intro⟩, step135958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107908 : Forces 17 181 16 [1,3,0,0,14,8,0,15,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac426ad4316918b41528e612728f34618830c2),(370,p 0x1ad68b5ac78e73091c318818c2)] ?_
  decide +kernel

theorem step107909 : Forces 17 181 16 [1,3,0,0,14,8,0,0,9,10,15,12,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x10a0d6106ac735465728e612728f34618830c2),(351,p 0x10a0d6106ac6b5465528e612728f34618830c2),(526,p 0x35ad2278e73091c318818c2),(176,p 0x739c2108)] ?_
  decide +kernel

theorem step107910 : Forces 17 181 16 [1,3,0,0,14,8,0,0,9,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step87645 : Forces 17 181 15 [1,3,0,0,14,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step107904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107905⟩, step107906⟩, True.intro⟩, True.intro⟩, step107907⟩, step107908⟩, True.intro⟩, True.intro⟩, step107909⟩, True.intro⟩, step107910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107911 : Forces 17 181 16 [1,3,0,0,0,8,14,0,9,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step107912 : Forces 17 181 16 [1,3,15,0,0,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step135959 : Forces 17 181 17 [1,3,0,15,0,8,14,0,9,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step135960 : Forces 17 181 17 [1,3,16,15,0,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step160279 : Forces 17 181 18 [1,3,0,15,16,8,14,0,9,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160280 : Forces 17 181 18 [1,3,17,15,16,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab50c5a4b948389418420a),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step160281 : Forces 17 181 18 [1,3,0,15,16,8,14,17,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step160282 : Forces 17 181 18 [1,3,0,15,16,8,14,0,9,10,17,12,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step160283 : Forces 17 181 18 [1,3,0,15,16,8,14,0,9,10,0,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x109ab50c5a4b96838a418420a34618830c2),(12,p 0xe9ab50c5a4b948389418420a34518828c2),(8,p 0x64c5a85ad254941c420c24418820c2),(4,p 0x192d6a22420e1c318818c2),(2,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step135961 : Forces 17 181 17 [1,3,0,15,16,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160281⟩, True.intro⟩, True.intro⟩, step160282⟩, True.intro⟩, step160283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135962 : Forces 17 181 17 [1,3,0,15,0,8,14,16,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step160284 : Forces 17 181 18 [1,3,0,15,0,8,14,0,9,10,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160285 : Forces 17 181 18 [1,3,17,15,0,8,14,0,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step173241 : Forces 17 181 19 [1,3,0,15,17,8,14,0,9,10,16,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173242 : Forces 17 181 19 [1,3,18,15,17,8,14,0,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step173243 : Forces 17 181 19 [1,3,0,15,17,8,14,18,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 32 ?_
  decide +kernel

theorem step173244 : Forces 17 181 19 [1,3,0,15,17,8,14,0,9,10,16,12,18,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc96838a4184a0a34618830c2),(4,p 0xb96838a418420a34618830c2),(12,p 0xb948389418420a34518828c2),(8,p 0x54941c420c24418820c2),(4,p 0x22420e1c318818c2),(2,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step160286 : Forces 17 181 18 [1,3,0,15,17,8,14,0,9,10,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160287 : Forces 17 181 18 [1,3,0,15,0,8,14,17,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160288 : Forces 17 181 18 [1,3,0,15,0,8,14,0,9,10,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step135963 : Forces 17 181 17 [1,3,0,15,0,8,14,0,9,10,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160285⟩, True.intro⟩, step160286⟩, True.intro⟩, True.intro⟩, step160287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135964 : Forces 17 181 17 [1,3,0,15,0,8,14,0,9,10,0,12,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step107913 : Forces 17 181 16 [1,3,0,15,0,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135960⟩, True.intro⟩, step135961⟩, True.intro⟩, True.intro⟩, step135962⟩, True.intro⟩, True.intro⟩, step135963⟩, True.intro⟩, step135964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135965 : Forces 17 181 17 [1,3,0,0,15,8,14,0,9,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step135966 : Forces 17 181 17 [1,3,16,0,15,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step160289 : Forces 17 181 18 [1,3,0,16,15,8,14,0,9,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160290 : Forces 17 181 18 [1,3,17,16,15,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step160291 : Forces 17 181 18 [1,3,0,16,15,8,14,17,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step160292 : Forces 17 181 18 [1,3,0,16,15,8,14,0,9,10,17,12,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step160293 : Forces 17 181 18 [1,3,0,16,15,8,14,0,9,10,0,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step135967 : Forces 17 181 17 [1,3,0,16,15,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160291⟩, True.intro⟩, True.intro⟩, step160292⟩, True.intro⟩, step160293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160294 : Forces 17 181 18 [1,3,0,0,15,8,14,16,9,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160295 : Forces 17 181 18 [1,3,17,0,15,8,14,16,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step160296 : Forces 17 181 18 [1,3,0,17,15,8,14,16,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad02c518828c2)] ?_
  decide +kernel

theorem step160297 : Forces 17 181 18 [1,3,0,0,15,8,14,16,9,10,17,12,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step160298 : Forces 17 181 18 [1,3,0,0,15,8,14,16,9,10,0,12,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step135968 : Forces 17 181 17 [1,3,0,0,15,8,14,16,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160295⟩, step160296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160297⟩, True.intro⟩, step160298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160299 : Forces 17 181 18 [1,3,0,0,15,8,14,0,9,10,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step160300 : Forces 17 181 18 [1,3,17,0,15,8,14,0,9,10,16,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step173245 : Forces 17 181 19 [1,3,0,17,15,8,14,0,9,10,16,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173246 : Forces 17 181 19 [1,3,18,17,15,8,14,0,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 38 ?_
  decide +kernel

theorem step173247 : Forces 17 181 19 [1,3,0,17,15,8,14,18,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step173248 : Forces 17 181 19 [1,3,0,17,15,8,14,0,9,10,16,12,18,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc96838a4184a0a34618830c2),(4,p 0xb96838a418420a34618830c2),(12,p 0xb948389418420a34518828c2),(8,p 0x54941c420c24418820c2),(4,p 0x22420e1c318818c2),(2,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step160301 : Forces 17 181 18 [1,3,0,17,15,8,14,0,9,10,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160302 : Forces 17 181 18 [1,3,0,0,15,8,14,17,9,10,16,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160303 : Forces 17 181 18 [1,3,0,0,15,8,14,0,9,10,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step135969 : Forces 17 181 17 [1,3,0,0,15,8,14,0,9,10,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160300⟩, step160301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135970 : Forces 17 181 17 [1,3,0,0,15,8,14,0,9,10,0,12,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step107914 : Forces 17 181 16 [1,3,0,0,15,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135966⟩, step135967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135968⟩, True.intro⟩, True.intro⟩, step135969⟩, True.intro⟩, step135970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107915 : Forces 17 181 16 [1,3,0,0,0,8,14,15,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a862d23cd24418820c2),(2,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step135971 : Forces 17 181 17 [1,3,0,0,0,8,14,0,9,10,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step135972 : Forces 17 181 17 [1,3,16,0,0,8,14,0,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step160304 : Forces 17 181 18 [1,3,0,16,0,8,14,0,9,10,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160305 : Forces 17 181 18 [1,3,17,16,0,8,14,0,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step160306 : Forces 17 181 18 [1,3,0,16,17,8,14,0,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step160307 : Forces 17 181 18 [1,3,0,16,0,8,14,17,9,10,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab1e314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step160308 : Forces 17 181 18 [1,3,0,16,0,8,14,0,9,10,15,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step135973 : Forces 17 181 17 [1,3,0,16,0,8,14,0,9,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160305⟩, True.intro⟩, step160306⟩, True.intro⟩, True.intro⟩, step160307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135974 : Forces 17 181 17 [1,3,0,0,16,8,14,0,9,10,15,12,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step135975 : Forces 17 181 17 [1,3,0,0,0,8,14,16,9,10,15,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step135976 : Forces 17 181 17 [1,3,0,0,0,8,14,0,9,10,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step107916 : Forces 17 181 16 [1,3,0,0,0,8,14,0,9,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135972⟩, step135973⟩, step135974⟩, True.intro⟩, True.intro⟩, step135975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107917 : Forces 17 181 16 [1,3,0,0,0,8,14,0,9,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step87646 : Forces 17 181 15 [1,3,0,0,0,8,14,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step107911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107912⟩, step107913⟩, step107914⟩, True.intro⟩, True.intro⟩, step107915⟩, True.intro⟩, True.intro⟩, step107916⟩, True.intro⟩, step107917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107918 : Forces 17 181 16 [1,3,0,0,0,8,0,14,9,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step107919 : Forces 17 181 16 [1,3,15,0,0,8,0,14,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step107920 : Forces 17 181 16 [1,3,0,15,0,8,0,14,9,10,0,12,0,6,5,2] [] Required := by
  refine priced 10004 [(143,p 0x2141ac4272d4316918b41728e626394834618830c2),(143,p 0x2141ac426ad4316918b41528e626394834618830c2),(143,p 0x2141ac426ad4316918b41528e622394834618830c2),(714,p 0x109cd619316a16b49320e61e314824418820c2),(571,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step107921 : Forces 17 181 16 [1,3,0,0,15,8,0,14,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step107922 : Forces 17 181 16 [1,3,0,0,0,8,15,14,9,10,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step107923 : Forces 17 181 16 [1,3,0,0,0,8,0,14,9,10,15,12,0,6,5,2] [] Required := by
  refine priced 10001 [(351,p 0x10a0d6106ac735435a92e51cc4cf34618830c2),(175,p 0x8506b0835635aa2e51cc4cf34618830c2),(176,p 0x42835835ab2a49cc3cd24418820c2),(877,p 0x35ad1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step107924 : Forces 17 181 16 [1,3,0,0,0,8,0,14,9,10,0,12,15,6,5,2] [] Required := by
  refine collision 7 10 11 14 33 ?_
  decide +kernel

theorem step87647 : Forces 17 181 15 [1,3,0,0,0,8,0,14,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step107918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107919⟩, step107920⟩, step107921⟩, True.intro⟩, step107922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107923⟩, True.intro⟩, step107924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87648 : Forces 17 181 15 [1,3,0,0,0,8,0,0,9,10,14,12,0,6,5,2] [] Required := by
  refine priced 10007 [(278,p 0x42835841ab20d50d6a4cae51cc4cf34618830c2),(278,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(1111,p 0xd6b499e39cc3491c318818c2),(555,p 0x739c2108)] ?_
  decide +kernel

theorem step87649 : Forces 17 181 15 [1,3,0,0,0,8,0,0,9,10,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71334 : Forces 17 181 14 [1,3,0,0,0,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step87642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87643⟩, step87644⟩, step87645⟩, True.intro⟩, step87646⟩, step87647⟩, True.intro⟩, True.intro⟩, step87648⟩, True.intro⟩, step87649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52440 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,10,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71334
  decide +kernel

theorem step52441 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,10,0,0,12,6,5,2] [] Required := by
  refine priced 10009 [(152,p 0x430a0b5105a4cae51cc4cf34618830c2),(151,p 0x4309ab50c5a4baa51cc4cf34618830c2),(152,p 0x4309ab50c5a4baa51cc44f34618830c2),(606,p 0x3ac96b50b5a4aa641cc3cd24418820c2),(151,p 0x1964b5a89a239cc34b1c318818c2),(152,p 0x195cb5a88a239cc3491c318818c2)] ?_
  decide +kernel

theorem step52442 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,0,10,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step52443 : Forces 17 181 13 [1,3,12,0,0,8,0,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5111ce7162108)] ?_
  decide +kernel

end Pure17L181
