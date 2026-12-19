import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87794 : Forces 17 181 15 [1,3,0,0,0,8,12,0,0,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step87795 : Forces 17 181 15 [1,3,14,0,0,8,12,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step108205 : Forces 17 181 16 [1,3,0,14,0,8,12,0,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step108206 : Forces 17 181 16 [1,3,15,14,0,8,12,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step108207 : Forces 17 181 16 [1,3,0,14,15,8,12,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(430,p 0x2141ac4282d46592d0714830941442083c718838c2),(215,p 0x10a0d61d316a32b94838a418420a34618830c2),(108,p 0x10a0d61b316a32a948389418420a2c518828c2),(215,p 0x264210)] ?_
  decide +kernel

theorem step136349 : Forces 17 181 17 [1,3,0,14,0,8,12,15,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136350 : Forces 17 181 17 [1,3,16,14,0,8,12,15,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136351 : Forces 17 181 17 [1,3,0,14,16,8,12,15,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(448,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(149,p 0x42835874c5a8c96940a49c524c34618830c2),(149,p 0x4283586cc5a8c94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step160594 : Forces 17 181 18 [1,3,0,14,0,8,12,15,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160595 : Forces 17 181 18 [1,3,17,14,0,8,12,15,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step160596 : Forces 17 181 18 [1,3,0,14,17,8,12,15,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160597 : Forces 17 181 18 [1,3,0,14,0,8,12,15,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step160598 : Forces 17 181 18 [1,3,0,14,0,8,12,15,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 10 11 16 40 ?_
  decide +kernel

theorem step136352 : Forces 17 181 17 [1,3,0,14,0,8,12,15,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160595⟩, True.intro⟩, step160596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160597⟩, True.intro⟩, step160598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136353 : Forces 17 181 17 [1,3,0,14,0,8,12,15,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step136354 : Forces 17 181 17 [1,3,0,14,0,8,12,15,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step108208 : Forces 17 181 16 [1,3,0,14,0,8,12,15,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136350⟩, True.intro⟩, step136351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136352⟩, True.intro⟩, step136353⟩, True.intro⟩, step136354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136355 : Forces 17 181 17 [1,3,0,14,0,8,12,0,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step136356 : Forces 17 181 17 [1,3,16,14,0,8,12,0,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136357 : Forces 17 181 17 [1,3,0,14,16,8,12,0,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step160599 : Forces 17 181 18 [1,3,0,14,0,8,12,16,15,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160600 : Forces 17 181 18 [1,3,17,14,0,8,12,16,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step160601 : Forces 17 181 18 [1,3,0,14,17,8,12,16,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step160602 : Forces 17 181 18 [1,3,0,14,0,8,12,16,15,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step160603 : Forces 17 181 18 [1,3,0,14,0,8,12,16,15,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136358 : Forces 17 181 17 [1,3,0,14,0,8,12,16,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160600⟩, True.intro⟩, step160601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160602⟩, True.intro⟩, step160603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160604 : Forces 17 181 18 [1,3,0,14,0,8,12,0,15,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160605 : Forces 17 181 18 [1,3,17,14,0,8,12,0,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step160606 : Forces 17 181 18 [1,3,0,14,17,8,12,0,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step173337 : Forces 17 181 19 [1,3,0,14,0,8,12,17,15,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173338 : Forces 17 181 19 [1,3,18,14,0,8,12,17,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173339 : Forces 17 181 19 [1,3,0,14,18,8,12,17,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step173340 : Forces 17 181 19 [1,3,0,14,0,8,12,17,15,9,16,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step160607 : Forces 17 181 18 [1,3,0,14,0,8,12,17,15,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173338⟩, True.intro⟩, step173339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160608 : Forces 17 181 18 [1,3,0,14,0,8,12,0,15,9,16,10,17,6,5,2] [] Required := by
  refine collision 8 11 11 16 40 ?_
  decide +kernel

theorem step136359 : Forces 17 181 17 [1,3,0,14,0,8,12,0,15,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160605⟩, True.intro⟩, step160606⟩, True.intro⟩, True.intro⟩, step160607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136360 : Forces 17 181 17 [1,3,0,14,0,8,12,0,15,9,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step108209 : Forces 17 181 16 [1,3,0,14,0,8,12,0,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136356⟩, True.intro⟩, step136357⟩, True.intro⟩, True.intro⟩, step136358⟩, True.intro⟩, True.intro⟩, step136359⟩, True.intro⟩, step136360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136361 : Forces 17 181 17 [1,3,0,14,0,8,12,0,0,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step136362 : Forces 17 181 17 [1,3,16,14,0,8,12,0,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step136363 : Forces 17 181 17 [1,3,0,14,16,8,12,0,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step160609 : Forces 17 181 18 [1,3,0,14,0,8,12,16,0,9,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step160610 : Forces 17 181 18 [1,3,17,14,0,8,12,16,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step160611 : Forces 17 181 18 [1,3,0,14,17,8,12,16,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173341 : Forces 17 181 19 [1,3,0,14,0,8,12,16,17,9,15,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173342 : Forces 17 181 19 [1,3,18,14,0,8,12,16,17,9,15,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step173343 : Forces 17 181 19 [1,3,0,14,18,8,12,16,17,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step173344 : Forces 17 181 19 [1,3,0,14,0,8,12,16,17,9,15,10,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step160612 : Forces 17 181 18 [1,3,0,14,0,8,12,16,17,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173342⟩, True.intro⟩, step173343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160613 : Forces 17 181 18 [1,3,0,14,0,8,12,16,0,9,15,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136364 : Forces 17 181 17 [1,3,0,14,0,8,12,16,0,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160610⟩, True.intro⟩, step160611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136365 : Forces 17 181 17 [1,3,0,14,0,8,12,0,16,9,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step136366 : Forces 17 181 17 [1,3,0,14,0,8,12,0,0,9,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step108210 : Forces 17 181 16 [1,3,0,14,0,8,12,0,0,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136362⟩, True.intro⟩, step136363⟩, True.intro⟩, True.intro⟩, step136364⟩, step136365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108211 : Forces 17 181 16 [1,3,0,14,0,8,12,0,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step87796 : Forces 17 181 15 [1,3,0,14,0,8,12,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108206⟩, True.intro⟩, step108207⟩, True.intro⟩, True.intro⟩, step108208⟩, step108209⟩, True.intro⟩, step108210⟩, True.intro⟩, step108211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108212 : Forces 17 181 16 [1,3,0,0,14,8,12,0,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step108213 : Forces 17 181 16 [1,3,15,0,14,8,12,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step108214 : Forces 17 181 16 [1,3,0,15,14,8,12,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(430,p 0x2141ac4282d46592d0714830941442083c718838c2),(215,p 0x10a0d61d316a32b94838a418420a34618830c2),(108,p 0x10a0d61b316a32a948389418420a2c518828c2),(215,p 0x264210)] ?_
  decide +kernel

theorem step136367 : Forces 17 181 17 [1,3,0,0,14,8,12,15,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136368 : Forces 17 181 17 [1,3,16,0,14,8,12,15,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136369 : Forces 17 181 17 [1,3,0,16,14,8,12,15,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(448,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(149,p 0x42835874c5a8c96940a49c524c34618830c2),(149,p 0x4283586cc5a8c94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step160614 : Forces 17 181 18 [1,3,0,0,14,8,12,15,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160615 : Forces 17 181 18 [1,3,17,0,14,8,12,15,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160616 : Forces 17 181 18 [1,3,0,17,14,8,12,15,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step160617 : Forces 17 181 18 [1,3,0,0,14,8,12,15,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step160618 : Forces 17 181 18 [1,3,0,0,14,8,12,15,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 10 11 16 40 ?_
  decide +kernel

theorem step136370 : Forces 17 181 17 [1,3,0,0,14,8,12,15,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160615⟩, step160616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160617⟩, True.intro⟩, step160618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136371 : Forces 17 181 17 [1,3,0,0,14,8,12,15,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step136372 : Forces 17 181 17 [1,3,0,0,14,8,12,15,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step108215 : Forces 17 181 16 [1,3,0,0,14,8,12,15,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136368⟩, step136369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136370⟩, True.intro⟩, step136371⟩, True.intro⟩, step136372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136373 : Forces 17 181 17 [1,3,0,0,14,8,12,0,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step136374 : Forces 17 181 17 [1,3,16,0,14,8,12,0,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136375 : Forces 17 181 17 [1,3,0,16,14,8,12,0,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0d621416a1ab4992d0714830a41442083c718838c2),(384,p 0x8506b0d98b50c5a4a948389418420a34518828c2),(385,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step160619 : Forces 17 181 18 [1,3,0,0,14,8,12,16,15,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160620 : Forces 17 181 18 [1,3,17,0,14,8,12,16,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160621 : Forces 17 181 18 [1,3,0,17,14,8,12,16,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step160622 : Forces 17 181 18 [1,3,0,0,14,8,12,16,15,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step160623 : Forces 17 181 18 [1,3,0,0,14,8,12,16,15,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136376 : Forces 17 181 17 [1,3,0,0,14,8,12,16,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160620⟩, step160621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160622⟩, True.intro⟩, step160623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136377 : Forces 17 181 17 [1,3,0,0,14,8,12,0,15,9,16,10,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x10a0d6106ac835435a9325a0e2d061482913c718838c2),(555,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step136378 : Forces 17 181 17 [1,3,0,0,14,8,12,0,15,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step108216 : Forces 17 181 16 [1,3,0,0,14,8,12,0,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136374⟩, step136375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136376⟩, True.intro⟩, True.intro⟩, step136377⟩, True.intro⟩, step136378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108217 : Forces 17 181 16 [1,3,0,0,14,8,12,0,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 34 ?_
  decide +kernel

theorem step108218 : Forces 17 181 16 [1,3,0,0,14,8,12,0,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290612828f34618830c2),(4,p 0x84d5a8cae5a0e290610828f34618830c2),(12,p 0x74d5a8cae520e250610828f34518828c2),(8,p 0x3262d45d5250710830b24418820c2),(4,p 0x192d6a2a89083891c318818c2),(2,p 0xb5ac99084091c318818c2)] ?_
  decide +kernel

theorem step87797 : Forces 17 181 15 [1,3,0,0,14,8,12,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108213⟩, step108214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108215⟩, step108216⟩, True.intro⟩, step108217⟩, True.intro⟩, step108218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108219 : Forces 17 181 16 [1,3,0,0,0,8,12,14,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step108220 : Forces 17 181 16 [1,3,15,0,0,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step136379 : Forces 17 181 17 [1,3,0,15,0,8,12,14,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136380 : Forces 17 181 17 [1,3,16,15,0,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step160624 : Forces 17 181 18 [1,3,0,15,16,8,12,14,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step160625 : Forces 17 181 18 [1,3,17,15,16,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160626 : Forces 17 181 18 [1,3,0,15,16,8,12,14,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step160627 : Forces 17 181 18 [1,3,0,15,16,8,12,14,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step160628 : Forces 17 181 18 [1,3,0,15,16,8,12,14,0,9,0,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab519312816938a4984a4a34618830c2),(4,p 0x84d5a8c96940b49c524c34618830c2),(12,p 0x74d5a8c96940a49c4a4c34518828c2),(8,p 0x3262d45ca4a04a4e24418820c2),(4,p 0x64b5a852521c318818c2),(2,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step136381 : Forces 17 181 17 [1,3,0,15,16,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160626⟩, True.intro⟩, step160627⟩, True.intro⟩, step160628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160629 : Forces 17 181 18 [1,3,0,15,0,8,12,14,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160630 : Forces 17 181 18 [1,3,17,15,0,8,12,14,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160631 : Forces 17 181 18 [1,3,0,15,17,8,12,14,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160632 : Forces 17 181 18 [1,3,0,15,0,8,12,14,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step160633 : Forces 17 181 18 [1,3,0,15,0,8,12,14,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step136382 : Forces 17 181 17 [1,3,0,15,0,8,12,14,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160630⟩, True.intro⟩, step160631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160632⟩, True.intro⟩, step160633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136383 : Forces 17 181 17 [1,3,0,15,0,8,12,14,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step136384 : Forces 17 181 17 [1,3,0,15,0,8,12,14,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step108221 : Forces 17 181 16 [1,3,0,15,0,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136380⟩, True.intro⟩, step136381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136382⟩, True.intro⟩, step136383⟩, True.intro⟩, step136384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136385 : Forces 17 181 17 [1,3,0,0,15,8,12,14,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136386 : Forces 17 181 17 [1,3,16,0,15,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160634 : Forces 17 181 18 [1,3,0,16,15,8,12,14,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step160635 : Forces 17 181 18 [1,3,17,16,15,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160636 : Forces 17 181 18 [1,3,0,16,15,8,12,14,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step160637 : Forces 17 181 18 [1,3,0,16,15,8,12,14,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step160638 : Forces 17 181 18 [1,3,0,16,15,8,12,14,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step136387 : Forces 17 181 17 [1,3,0,16,15,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160636⟩, True.intro⟩, step160637⟩, True.intro⟩, step160638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160639 : Forces 17 181 18 [1,3,0,0,15,8,12,14,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160640 : Forces 17 181 18 [1,3,17,0,15,8,12,14,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step173345 : Forces 17 181 19 [1,3,0,17,15,8,12,14,16,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step173346 : Forces 17 181 19 [1,3,18,17,15,8,12,14,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step177076 : Forces 17 181 20 [1,3,0,17,15,8,12,14,16,9,18,10,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177077 : Forces 17 181 20 [1,3,19,17,15,8,12,14,16,9,18,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 39 ?_
  decide +kernel

theorem step177078 : Forces 17 181 20 [1,3,0,17,15,8,12,14,16,9,18,10,19,6,5,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step173347 : Forces 17 181 19 [1,3,0,17,15,8,12,14,16,9,18,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step177076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173348 : Forces 17 181 19 [1,3,0,17,15,8,12,14,16,9,0,10,18,6,5,2] [] Required := by
  refine collision 7 10 11 15 39 ?_
  decide +kernel

theorem step160641 : Forces 17 181 18 [1,3,0,17,15,8,12,14,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173347⟩, True.intro⟩, step173348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160642 : Forces 17 181 18 [1,3,0,0,15,8,12,14,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step160643 : Forces 17 181 18 [1,3,0,0,15,8,12,14,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step136388 : Forces 17 181 17 [1,3,0,0,15,8,12,14,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160640⟩, step160641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160642⟩, True.intro⟩, step160643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136389 : Forces 17 181 17 [1,3,0,0,15,8,12,14,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step136390 : Forces 17 181 17 [1,3,0,0,15,8,12,14,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step108222 : Forces 17 181 16 [1,3,0,0,15,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136386⟩, step136387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136388⟩, True.intro⟩, step136389⟩, True.intro⟩, step136390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136391 : Forces 17 181 17 [1,3,0,0,0,8,12,14,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136392 : Forces 17 181 17 [1,3,16,0,0,8,12,14,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160644 : Forces 17 181 18 [1,3,0,16,0,8,12,14,15,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160645 : Forces 17 181 18 [1,3,17,16,0,8,12,14,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160646 : Forces 17 181 18 [1,3,0,16,17,8,12,14,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step160647 : Forces 17 181 18 [1,3,0,16,0,8,12,14,15,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step160648 : Forces 17 181 18 [1,3,0,16,0,8,12,14,15,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 10 11 15 38 ?_
  decide +kernel

theorem step136393 : Forces 17 181 17 [1,3,0,16,0,8,12,14,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160645⟩, True.intro⟩, step160646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160647⟩, True.intro⟩, step160648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136394 : Forces 17 181 17 [1,3,0,0,16,8,12,14,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136395 : Forces 17 181 17 [1,3,0,0,0,8,12,14,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step136396 : Forces 17 181 17 [1,3,0,0,0,8,12,14,15,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step108223 : Forces 17 181 16 [1,3,0,0,0,8,12,14,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136392⟩, step136393⟩, step136394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136395⟩, True.intro⟩, step136396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108224 : Forces 17 181 16 [1,3,0,0,0,8,12,14,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step108225 : Forces 17 181 16 [1,3,0,0,0,8,12,14,0,9,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step87798 : Forces 17 181 15 [1,3,0,0,0,8,12,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108220⟩, step108221⟩, step108222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108223⟩, True.intro⟩, step108224⟩, True.intro⟩, step108225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108226 : Forces 17 181 16 [1,3,0,0,0,8,12,0,14,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step108227 : Forces 17 181 16 [1,3,15,0,0,8,12,0,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step136397 : Forces 17 181 17 [1,3,0,15,0,8,12,0,14,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step136398 : Forces 17 181 17 [1,3,16,15,0,8,12,0,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160649 : Forces 17 181 18 [1,3,0,15,16,8,12,0,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160650 : Forces 17 181 18 [1,3,17,15,16,8,12,0,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160651 : Forces 17 181 18 [1,3,0,15,16,8,12,17,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step160652 : Forces 17 181 18 [1,3,0,15,16,8,12,0,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step160653 : Forces 17 181 18 [1,3,0,15,16,8,12,0,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step136399 : Forces 17 181 17 [1,3,0,15,16,8,12,0,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160651⟩, True.intro⟩, True.intro⟩, step160652⟩, True.intro⟩, step160653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160654 : Forces 17 181 18 [1,3,0,15,0,8,12,16,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160655 : Forces 17 181 18 [1,3,17,15,0,8,12,16,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step173349 : Forces 17 181 19 [1,3,0,15,17,8,12,16,14,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step173350 : Forces 17 181 19 [1,3,18,15,17,8,12,16,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 2 5 5 9 50 ?_
  decide +kernel

theorem step173351 : Forces 17 181 19 [1,3,0,15,17,8,12,16,14,9,18,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step173352 : Forces 17 181 19 [1,3,0,15,17,8,12,16,14,9,0,10,18,6,5,2] [] Required := by
  refine collision 7 10 11 15 39 ?_
  decide +kernel

theorem step160656 : Forces 17 181 18 [1,3,0,15,17,8,12,16,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173351⟩, True.intro⟩, step173352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160657 : Forces 17 181 18 [1,3,0,15,0,8,12,16,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step160658 : Forces 17 181 18 [1,3,0,15,0,8,12,16,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step136400 : Forces 17 181 17 [1,3,0,15,0,8,12,16,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160655⟩, True.intro⟩, step160656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160657⟩, True.intro⟩, step160658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160659 : Forces 17 181 18 [1,3,0,15,0,8,12,0,14,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160660 : Forces 17 181 18 [1,3,17,15,0,8,12,0,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step160661 : Forces 17 181 18 [1,3,0,15,17,8,12,0,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step173353 : Forces 17 181 19 [1,3,0,15,0,8,12,17,14,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173354 : Forces 17 181 19 [1,3,18,15,0,8,12,17,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step173355 : Forces 17 181 19 [1,3,0,15,18,8,12,17,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step173356 : Forces 17 181 19 [1,3,0,15,0,8,12,17,14,9,16,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step160662 : Forces 17 181 18 [1,3,0,15,0,8,12,17,14,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173354⟩, True.intro⟩, step173355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160663 : Forces 17 181 18 [1,3,0,15,0,8,12,0,14,9,16,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step136401 : Forces 17 181 17 [1,3,0,15,0,8,12,0,14,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160660⟩, True.intro⟩, step160661⟩, True.intro⟩, True.intro⟩, step160662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136402 : Forces 17 181 17 [1,3,0,15,0,8,12,0,14,9,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step108228 : Forces 17 181 16 [1,3,0,15,0,8,12,0,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136398⟩, True.intro⟩, step136399⟩, True.intro⟩, True.intro⟩, step136400⟩, True.intro⟩, True.intro⟩, step136401⟩, True.intro⟩, step136402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108229 : Forces 17 181 16 [1,3,0,0,15,8,12,0,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step136403 : Forces 17 181 17 [1,3,0,0,0,8,12,15,14,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136404 : Forces 17 181 17 [1,3,16,0,0,8,12,15,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160664 : Forces 17 181 18 [1,3,0,16,0,8,12,15,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160665 : Forces 17 181 18 [1,3,17,16,0,8,12,15,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160666 : Forces 17 181 18 [1,3,0,16,17,8,12,15,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step160667 : Forces 17 181 18 [1,3,0,16,0,8,12,15,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step160668 : Forces 17 181 18 [1,3,0,16,0,8,12,15,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step136405 : Forces 17 181 17 [1,3,0,16,0,8,12,15,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160665⟩, True.intro⟩, step160666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160667⟩, True.intro⟩, step160668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160669 : Forces 17 181 18 [1,3,0,0,16,8,12,15,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160670 : Forces 17 181 18 [1,3,17,0,16,8,12,15,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160671 : Forces 17 181 18 [1,3,0,17,16,8,12,15,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step160672 : Forces 17 181 18 [1,3,0,0,16,8,12,15,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step160673 : Forces 17 181 18 [1,3,0,0,16,8,12,15,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step136406 : Forces 17 181 17 [1,3,0,0,16,8,12,15,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160670⟩, step160671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160672⟩, True.intro⟩, step160673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136407 : Forces 17 181 17 [1,3,0,0,0,8,12,15,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step136408 : Forces 17 181 17 [1,3,0,0,0,8,12,15,14,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step108230 : Forces 17 181 16 [1,3,0,0,0,8,12,15,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136404⟩, step136405⟩, step136406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136407⟩, True.intro⟩, step136408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136409 : Forces 17 181 17 [1,3,0,0,0,8,12,0,14,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step136410 : Forces 17 181 17 [1,3,16,0,0,8,12,0,14,9,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160674 : Forces 17 181 18 [1,3,0,16,0,8,12,0,14,9,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160675 : Forces 17 181 18 [1,3,17,16,0,8,12,0,14,9,15,10,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160676 : Forces 17 181 18 [1,3,0,16,17,8,12,0,14,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173357 : Forces 17 181 19 [1,3,0,16,0,8,12,17,14,9,15,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173358 : Forces 17 181 19 [1,3,18,16,0,8,12,17,14,9,15,10,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step173359 : Forces 17 181 19 [1,3,0,16,18,8,12,17,14,9,15,10,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 34 ?_
  decide +kernel

theorem step173360 : Forces 17 181 19 [1,3,0,16,0,8,12,17,14,9,15,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step160677 : Forces 17 181 18 [1,3,0,16,0,8,12,17,14,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173358⟩, True.intro⟩, step173359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160678 : Forces 17 181 18 [1,3,0,16,0,8,12,0,14,9,15,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step136411 : Forces 17 181 17 [1,3,0,16,0,8,12,0,14,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160675⟩, True.intro⟩, step160676⟩, True.intro⟩, True.intro⟩, step160677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136412 : Forces 17 181 17 [1,3,0,0,16,8,12,0,14,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136413 : Forces 17 181 17 [1,3,0,0,0,8,12,16,14,9,15,10,0,6,5,2] [] Required := by
  refine priced 10000 [(452,p 0x2141ac20d5906a873525513c718838c2),(113,p 0x8506b06b563cd24418820c2),(847,p 0x6b5a2c91c318818c2)] ?_
  decide +kernel

theorem step136414 : Forces 17 181 17 [1,3,0,0,0,8,12,0,14,9,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41c520c4cf34618830c2),(4,p 0x5cb41c520c44f34618830c2),(12,p 0x5ca41c4a0c44f34518828c2),(8,p 0x54941c420c3cb24418820c2),(4,p 0x22420e3491c318818c2),(2,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step108231 : Forces 17 181 16 [1,3,0,0,0,8,12,0,14,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136410⟩, step136411⟩, step136412⟩, True.intro⟩, True.intro⟩, step136413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108232 : Forces 17 181 16 [1,3,0,0,0,8,12,0,14,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step87799 : Forces 17 181 15 [1,3,0,0,0,8,12,0,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108227⟩, step108228⟩, step108229⟩, True.intro⟩, True.intro⟩, step108230⟩, True.intro⟩, True.intro⟩, step108231⟩, True.intro⟩, step108232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108233 : Forces 17 181 16 [1,3,0,0,0,8,12,0,0,9,14,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41c520c4cf34618830c2),(4,p 0x42835841ab1ad5195cb41c520c44f34618830c2),(12,p 0x42835839ab1ad5195ca41c4a0c44f34518828c2),(8,p 0x109ad61754941c420c3cb24418820c2),(4,p 0xd6b4aa2420e3491c318818c2),(2,p 0x35ad2642102c91c318818c2)] ?_
  decide +kernel

theorem step108234 : Forces 17 181 16 [1,3,15,0,0,8,12,0,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6932108162108)] ?_
  decide +kernel

theorem step136415 : Forces 17 181 17 [1,3,0,15,0,8,12,0,0,9,14,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step136416 : Forces 17 181 17 [1,3,16,15,0,8,12,0,0,9,14,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136417 : Forces 17 181 17 [1,3,0,15,16,8,12,0,0,9,14,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step160679 : Forces 17 181 18 [1,3,0,15,0,8,12,16,0,9,14,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step160680 : Forces 17 181 18 [1,3,17,15,0,8,12,16,0,9,14,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step160681 : Forces 17 181 18 [1,3,0,15,17,8,12,16,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835841ab20d519312816938b4984a4a3c618830c2),(572,p 0xd6b452521c318818c2),(286,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step160682 : Forces 17 181 18 [1,3,0,15,0,8,12,16,17,9,14,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 12 33 ?_
  decide +kernel

theorem step160683 : Forces 17 181 18 [1,3,0,15,0,8,12,16,0,9,14,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136418 : Forces 17 181 17 [1,3,0,15,0,8,12,16,0,9,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160680⟩, True.intro⟩, step160681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136419 : Forces 17 181 17 [1,3,0,15,0,8,12,0,16,9,14,10,0,6,5,2] [] Required := by
  refine priced 9996 [(381,p 0x10a0d6106ac835435a9325a0e2d062641483c718838c2),(190,p 0x8506b083563daa325a0e290622394834618830c2),(667,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step136420 : Forces 17 181 17 [1,3,0,15,0,8,12,0,0,9,14,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step108235 : Forces 17 181 16 [1,3,0,15,0,8,12,0,0,9,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136416⟩, True.intro⟩, step136417⟩, True.intro⟩, True.intro⟩, step136418⟩, step136419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108236 : Forces 17 181 16 [1,3,0,0,15,8,12,0,0,9,14,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step108237 : Forces 17 181 16 [1,3,0,0,0,8,12,15,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 9996 [(351,p 0x2141ac20d5906a8d98940b49c524c4d134618830c2),(175,p 0x2141ac20d5906a8c98940b49c524c44f34618830c2),(1228,p 0xd6b452523491c318818c2)] ?_
  decide +kernel

theorem step108238 : Forces 17 181 16 [1,3,0,0,0,8,12,0,15,9,14,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step108239 : Forces 17 181 16 [1,3,0,0,0,8,12,0,0,9,14,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1964b41c520c4cf34618830c2),(4,p 0x195cb41c520c44f34618830c2),(12,p 0x195ca41c4a0c44f34518828c2),(8,p 0x1754941c420c3cb24418820c2),(4,p 0xaa2420e3491c318818c2),(2,p 0x2642102c91c318818c2)] ?_
  decide +kernel

theorem step87800 : Forces 17 181 15 [1,3,0,0,0,8,12,0,0,9,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108234⟩, step108235⟩, step108236⟩, True.intro⟩, True.intro⟩, step108237⟩, step108238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87801 : Forces 17 181 15 [1,3,0,0,0,8,12,0,0,9,0,10,14,6,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step71353 : Forces 17 181 14 [1,3,0,0,0,8,12,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step87794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87795⟩, step87796⟩, step87797⟩, True.intro⟩, True.intro⟩, step87798⟩, step87799⟩, True.intro⟩, step87800⟩, True.intro⟩, step87801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52491 : Forces 17 181 13 [1,3,0,0,0,8,12,0,0,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71353
  decide +kernel

end Pure17L181
