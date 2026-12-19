import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5138 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5139 : Forces 15 137 11 [1,3,10,0,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step11618 : Forces 15 137 12 [1,3,0,10,0,6,0,0,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step11619 : Forces 15 137 12 [1,3,11,10,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step11620 : Forces 15 137 12 [1,3,0,10,11,6,0,0,0,8,0,9,5,2] [] Required := by
  refine priced 9995 [(312,p 0x74e5a8caea92730839441c834618830c2),(313,p 0x74e5a8caea92730839439c834518828c2),(312,p 0x74e5a8caaa92730839439c834518828c2),(313,p 0x94a439ce)] ?_
  decide +kernel

theorem step21494 : Forces 15 137 13 [1,3,0,10,0,6,11,0,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21495 : Forces 15 137 13 [1,3,12,10,0,6,11,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21496 : Forces 15 137 13 [1,3,0,10,12,6,11,0,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(118,p 0x3a72d4757290714830941442083c718838c2),(235,p 0x3a72d4755290714830941442083c718838c2),(118,p 0x3a72d47552907148309414420834618830c2),(470,p 0x1d396a2ea948389418420a2c418820c2)] ?_
  decide +kernel

theorem step30891 : Forces 15 137 14 [1,3,0,10,0,6,11,12,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30892 : Forces 15 137 14 [1,3,13,10,0,6,11,12,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30893 : Forces 15 137 14 [1,3,0,10,13,6,11,12,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step39048 : Forces 15 137 16 [1,3,0,10,0,6,11,12,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39049 : Forces 15 137 16 [1,3,15,10,0,6,11,12,13,8,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step39050 : Forces 15 137 16 [1,3,0,10,15,6,11,12,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step39051 : Forces 15 137 16 [1,3,0,10,0,6,11,12,13,8,15,9,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step36276 : Forces 15 137 15 [1,3,0,10,0,6,11,12,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39049⟩, True.intro⟩, step39050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30894 : Forces 15 137 14 [1,3,0,10,0,6,11,12,13,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36276
  decide +kernel

theorem step30895 : Forces 15 137 14 [1,3,0,10,0,6,11,12,0,8,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step21497 : Forces 15 137 13 [1,3,0,10,0,6,11,12,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30892⟩, True.intro⟩, step30893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30894⟩, True.intro⟩, step30895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30896 : Forces 15 137 14 [1,3,0,10,0,6,11,0,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30897 : Forces 15 137 14 [1,3,13,10,0,6,11,0,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30898 : Forces 15 137 14 [1,3,0,10,13,6,11,0,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step39052 : Forces 15 137 16 [1,3,0,10,0,6,11,13,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39053 : Forces 15 137 16 [1,3,15,10,0,6,11,13,12,8,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step39054 : Forces 15 137 16 [1,3,0,10,15,6,11,13,12,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step39055 : Forces 15 137 16 [1,3,0,10,0,6,11,13,12,8,15,9,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step36277 : Forces 15 137 15 [1,3,0,10,0,6,11,13,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39053⟩, True.intro⟩, step39054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30899 : Forces 15 137 14 [1,3,0,10,0,6,11,13,12,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36277
  decide +kernel

theorem step30900 : Forces 15 137 14 [1,3,0,10,0,6,11,0,12,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21498 : Forces 15 137 13 [1,3,0,10,0,6,11,0,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30897⟩, True.intro⟩, step30898⟩, True.intro⟩, True.intro⟩, step30899⟩, True.intro⟩, True.intro⟩, step30900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21499 : Forces 15 137 13 [1,3,0,10,0,6,11,0,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11621 : Forces 15 137 12 [1,3,0,10,0,6,11,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21495⟩, True.intro⟩, step21496⟩, True.intro⟩, True.intro⟩, step21497⟩, step21498⟩, True.intro⟩, step21499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21500 : Forces 15 137 13 [1,3,0,10,0,6,0,11,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21501 : Forces 15 137 13 [1,3,12,10,0,6,0,11,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21502 : Forces 15 137 13 [1,3,0,10,12,6,0,11,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step30901 : Forces 15 137 14 [1,3,0,10,0,6,12,11,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30902 : Forces 15 137 14 [1,3,13,10,0,6,12,11,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30903 : Forces 15 137 14 [1,3,0,10,13,6,12,11,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step39056 : Forces 15 137 16 [1,3,0,10,0,6,12,11,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39057 : Forces 15 137 16 [1,3,15,10,0,6,12,11,13,8,0,9,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step39058 : Forces 15 137 16 [1,3,0,10,15,6,12,11,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step39059 : Forces 15 137 16 [1,3,0,10,0,6,12,11,13,8,15,9,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step36278 : Forces 15 137 15 [1,3,0,10,0,6,12,11,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39057⟩, True.intro⟩, step39058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30904 : Forces 15 137 14 [1,3,0,10,0,6,12,11,13,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36278
  decide +kernel

theorem step30905 : Forces 15 137 14 [1,3,0,10,0,6,12,11,0,8,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step21503 : Forces 15 137 13 [1,3,0,10,0,6,12,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30902⟩, True.intro⟩, step30903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30904⟩, True.intro⟩, step30905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30906 : Forces 15 137 14 [1,3,0,10,0,6,0,11,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30907 : Forces 15 137 14 [1,3,13,10,0,6,0,11,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30908 : Forces 15 137 14 [1,3,0,10,13,6,0,11,12,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step39060 : Forces 15 137 16 [1,3,0,10,0,6,13,11,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39061 : Forces 15 137 16 [1,3,15,10,0,6,13,11,12,8,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step39062 : Forces 15 137 16 [1,3,0,10,15,6,13,11,12,8,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step39063 : Forces 15 137 16 [1,3,0,10,0,6,13,11,12,8,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step36279 : Forces 15 137 15 [1,3,0,10,0,6,13,11,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39061⟩, True.intro⟩, step39062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30909 : Forces 15 137 14 [1,3,0,10,0,6,13,11,12,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36279
  decide +kernel

theorem step30910 : Forces 15 137 14 [1,3,0,10,0,6,0,11,12,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step21504 : Forces 15 137 13 [1,3,0,10,0,6,0,11,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30907⟩, True.intro⟩, step30908⟩, True.intro⟩, step30909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21505 : Forces 15 137 13 [1,3,0,10,0,6,0,11,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11622 : Forces 15 137 12 [1,3,0,10,0,6,0,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21501⟩, True.intro⟩, step21502⟩, True.intro⟩, step21503⟩, True.intro⟩, step21504⟩, True.intro⟩, step21505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21506 : Forces 15 137 13 [1,3,0,10,0,6,0,0,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21507 : Forces 15 137 13 [1,3,12,10,0,6,0,0,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21508 : Forces 15 137 13 [1,3,0,10,12,6,0,0,11,8,0,9,5,2] [] Required := by
  refine priced 10002 [(426,p 0x3a72d439692ea94730939441c83c618830c2),(106,p 0x3a72d431692ea92730839439c834618830c2),(213,p 0x3a72d431692ea92730839439c834518828c2),(106,p 0x3a72d42d692a992730739439c834518828c2)] ?_
  decide +kernel

theorem step30911 : Forces 15 137 14 [1,3,0,10,0,6,12,0,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30912 : Forces 15 137 14 [1,3,13,10,0,6,12,0,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30913 : Forces 15 137 14 [1,3,0,10,13,6,12,0,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step39064 : Forces 15 137 16 [1,3,0,10,0,6,12,13,11,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39065 : Forces 15 137 16 [1,3,15,10,0,6,12,13,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39066 : Forces 15 137 16 [1,3,0,10,15,6,12,13,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step39067 : Forces 15 137 16 [1,3,0,10,0,6,12,13,11,8,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36280 : Forces 15 137 15 [1,3,0,10,0,6,12,13,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39065⟩, True.intro⟩, step39066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30914 : Forces 15 137 14 [1,3,0,10,0,6,12,13,11,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36280
  decide +kernel

theorem step30915 : Forces 15 137 14 [1,3,0,10,0,6,12,0,11,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21509 : Forces 15 137 13 [1,3,0,10,0,6,12,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30912⟩, True.intro⟩, step30913⟩, True.intro⟩, True.intro⟩, step30914⟩, True.intro⟩, True.intro⟩, step30915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30916 : Forces 15 137 14 [1,3,0,10,0,6,0,12,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30917 : Forces 15 137 14 [1,3,13,10,0,6,0,12,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30918 : Forces 15 137 14 [1,3,0,10,13,6,0,12,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30919 : Forces 15 137 14 [1,3,0,10,0,6,13,12,11,8,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step30920 : Forces 15 137 14 [1,3,0,10,0,6,0,12,11,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step21510 : Forces 15 137 13 [1,3,0,10,0,6,0,12,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30917⟩, True.intro⟩, step30918⟩, True.intro⟩, step30919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21511 : Forces 15 137 13 [1,3,0,10,0,6,0,0,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11623 : Forces 15 137 12 [1,3,0,10,0,6,0,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21507⟩, True.intro⟩, step21508⟩, True.intro⟩, step21509⟩, step21510⟩, True.intro⟩, True.intro⟩, step21511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11624 : Forces 15 137 12 [1,3,0,10,0,6,0,0,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step5140 : Forces 15 137 11 [1,3,0,10,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step11618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11619⟩, True.intro⟩, step11620⟩, True.intro⟩, step11621⟩, step11622⟩, step11623⟩, True.intro⟩, step11624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5141 : Forces 15 137 11 [1,3,0,0,10,6,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step5142 : Forces 15 137 11 [1,3,0,0,0,6,10,0,0,8,0,9,5,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step11625 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step11626 : Forces 15 137 12 [1,3,11,0,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step21512 : Forces 15 137 13 [1,3,0,11,0,6,0,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21513 : Forces 15 137 13 [1,3,12,11,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21514 : Forces 15 137 13 [1,3,0,11,12,6,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step30921 : Forces 15 137 14 [1,3,0,11,0,6,12,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30922 : Forces 15 137 14 [1,3,13,11,0,6,12,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30923 : Forces 15 137 14 [1,3,0,11,13,6,12,10,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step39068 : Forces 15 137 16 [1,3,0,11,0,6,12,10,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39069 : Forces 15 137 16 [1,3,15,11,0,6,12,10,13,8,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step39070 : Forces 15 137 16 [1,3,0,11,15,6,12,10,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step39071 : Forces 15 137 16 [1,3,0,11,0,6,12,10,13,8,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step36281 : Forces 15 137 15 [1,3,0,11,0,6,12,10,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39069⟩, True.intro⟩, step39070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30924 : Forces 15 137 14 [1,3,0,11,0,6,12,10,13,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36281
  decide +kernel

theorem step30925 : Forces 15 137 14 [1,3,0,11,0,6,12,10,0,8,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step21515 : Forces 15 137 13 [1,3,0,11,0,6,12,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30922⟩, True.intro⟩, step30923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30924⟩, True.intro⟩, step30925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30926 : Forces 15 137 14 [1,3,0,11,0,6,0,10,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30927 : Forces 15 137 14 [1,3,13,11,0,6,0,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30928 : Forces 15 137 14 [1,3,0,11,13,6,0,10,12,8,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step39072 : Forces 15 137 16 [1,3,0,11,0,6,13,10,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39073 : Forces 15 137 16 [1,3,15,11,0,6,13,10,12,8,0,9,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step39074 : Forces 15 137 16 [1,3,0,11,15,6,13,10,12,8,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xe9cb50e5a45ad034618830c2),(1,p 0x325ad424418820c2)] ?_
  decide +kernel

theorem step39075 : Forces 15 137 16 [1,3,0,11,0,6,13,10,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step36282 : Forces 15 137 15 [1,3,0,11,0,6,13,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39073⟩, True.intro⟩, step39074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30929 : Forces 15 137 14 [1,3,0,11,0,6,13,10,12,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36282
  decide +kernel

theorem step30930 : Forces 15 137 14 [1,3,0,11,0,6,0,10,12,8,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step21516 : Forces 15 137 13 [1,3,0,11,0,6,0,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30927⟩, True.intro⟩, step30928⟩, True.intro⟩, step30929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21517 : Forces 15 137 13 [1,3,0,11,0,6,0,10,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11627 : Forces 15 137 12 [1,3,0,11,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21513⟩, True.intro⟩, step21514⟩, True.intro⟩, step21515⟩, True.intro⟩, step21516⟩, True.intro⟩, step21517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21518 : Forces 15 137 13 [1,3,0,0,11,6,0,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21519 : Forces 15 137 13 [1,3,12,0,11,6,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21520 : Forces 15 137 13 [1,3,0,12,11,6,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step30931 : Forces 15 137 14 [1,3,0,0,11,6,12,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step30932 : Forces 15 137 14 [1,3,13,0,11,6,12,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30933 : Forces 15 137 14 [1,3,0,13,11,6,12,10,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step30934 : Forces 15 137 14 [1,3,0,0,11,6,12,10,13,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d2316816b39134618830c2),(2,p 0x16b58b1c318818c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step30935 : Forces 15 137 14 [1,3,0,0,11,6,12,10,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step21521 : Forces 15 137 13 [1,3,0,0,11,6,12,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30932⟩, step30933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30934⟩, True.intro⟩, step30935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21522 : Forces 15 137 13 [1,3,0,0,11,6,0,10,12,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21523 : Forces 15 137 13 [1,3,0,0,11,6,0,10,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11628 : Forces 15 137 12 [1,3,0,0,11,6,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21519⟩, step21520⟩, True.intro⟩, True.intro⟩, step21521⟩, True.intro⟩, step21522⟩, True.intro⟩, step21523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21524 : Forces 15 137 13 [1,3,0,0,0,6,11,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21525 : Forces 15 137 13 [1,3,12,0,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step30936 : Forces 15 137 14 [1,3,0,12,0,6,11,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30937 : Forces 15 137 14 [1,3,13,12,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30938 : Forces 15 137 14 [1,3,0,12,13,6,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x1d316a2a4a5024418820c2)] ?_
  decide +kernel

theorem step30939 : Forces 15 137 14 [1,3,0,12,0,6,11,10,13,8,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30940 : Forces 15 137 14 [1,3,0,12,0,6,11,10,0,8,13,9,5,2] [] Required := by
  refine collision 5 8 10 13 27 ?_
  decide +kernel

theorem step21526 : Forces 15 137 13 [1,3,0,12,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30937⟩, True.intro⟩, step30938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30939⟩, True.intro⟩, step30940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30941 : Forces 15 137 14 [1,3,0,0,12,6,11,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step30942 : Forces 15 137 14 [1,3,13,0,12,6,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30943 : Forces 15 137 14 [1,3,0,13,12,6,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x1d316a2a4a5024418820c2)] ?_
  decide +kernel

theorem step30944 : Forces 15 137 14 [1,3,0,0,12,6,11,10,13,8,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30945 : Forces 15 137 14 [1,3,0,0,12,6,11,10,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step21527 : Forces 15 137 13 [1,3,0,0,12,6,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30942⟩, step30943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30944⟩, True.intro⟩, step30945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21528 : Forces 15 137 13 [1,3,0,0,0,6,11,10,12,8,0,9,5,2] [] Required := by
  refine priced 9996 [(175,p 0xe9cb50e5a462d04d134618830c2),(702,p 0x74e5a85ad244f24418820c2),(1228,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21529 : Forces 15 137 13 [1,3,0,0,0,6,11,10,0,8,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step11629 : Forces 15 137 12 [1,3,0,0,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21525⟩, step21526⟩, step21527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21528⟩, True.intro⟩, step21529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21530 : Forces 15 137 13 [1,3,0,0,0,6,0,10,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21531 : Forces 15 137 13 [1,3,12,0,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step30946 : Forces 15 137 14 [1,3,0,12,0,6,0,10,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30947 : Forces 15 137 14 [1,3,13,12,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30948 : Forces 15 137 14 [1,3,0,12,13,6,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30949 : Forces 15 137 14 [1,3,0,12,0,6,13,10,11,8,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step30950 : Forces 15 137 14 [1,3,0,12,0,6,0,10,11,8,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step21532 : Forces 15 137 13 [1,3,0,12,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30947⟩, True.intro⟩, step30948⟩, True.intro⟩, step30949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21533 : Forces 15 137 13 [1,3,0,0,12,6,0,10,11,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21534 : Forces 15 137 13 [1,3,0,0,0,6,12,10,11,8,0,9,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21535 : Forces 15 137 13 [1,3,0,0,0,6,0,10,11,8,12,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step11630 : Forces 15 137 12 [1,3,0,0,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21531⟩, step21532⟩, step21533⟩, True.intro⟩, step21534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11631 : Forces 15 137 12 [1,3,0,0,0,6,0,10,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5143 : Forces 15 137 11 [1,3,0,0,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step11625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11626⟩, step11627⟩, step11628⟩, True.intro⟩, step11629⟩, True.intro⟩, step11630⟩, True.intro⟩, step11631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11632 : Forces 15 137 12 [1,3,0,0,0,6,0,0,10,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa49cc44f34518828c2),(2,p 0xe96b50b5a4aa641cc3cd24418820c2),(2,p 0xb5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11633 : Forces 15 137 12 [1,3,11,0,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step21536 : Forces 15 137 13 [1,3,0,11,0,6,0,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21537 : Forces 15 137 13 [1,3,12,11,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step21538 : Forces 15 137 13 [1,3,0,11,12,6,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21539 : Forces 15 137 13 [1,3,0,11,0,6,12,0,10,8,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step30951 : Forces 15 137 14 [1,3,0,11,0,6,0,12,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30952 : Forces 15 137 14 [1,3,13,11,0,6,0,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30953 : Forces 15 137 14 [1,3,0,11,13,6,0,12,10,8,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step39076 : Forces 15 137 16 [1,3,0,11,0,6,13,12,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39077 : Forces 15 137 16 [1,3,15,11,0,6,13,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39078 : Forces 15 137 16 [1,3,0,11,15,6,13,12,10,8,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xe9cb50e5a45ad034618830c2),(1,p 0x325ad424418820c2)] ?_
  decide +kernel

theorem step39079 : Forces 15 137 16 [1,3,0,11,0,6,13,12,10,8,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36283 : Forces 15 137 15 [1,3,0,11,0,6,13,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39077⟩, True.intro⟩, step39078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30954 : Forces 15 137 14 [1,3,0,11,0,6,13,12,10,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36283
  decide +kernel

theorem step30955 : Forces 15 137 14 [1,3,0,11,0,6,0,12,10,8,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step21540 : Forces 15 137 13 [1,3,0,11,0,6,0,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30952⟩, True.intro⟩, step30953⟩, True.intro⟩, step30954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21541 : Forces 15 137 13 [1,3,0,11,0,6,0,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11634 : Forces 15 137 12 [1,3,0,11,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21537⟩, True.intro⟩, step21538⟩, True.intro⟩, step21539⟩, step21540⟩, True.intro⟩, True.intro⟩, step21541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11635 : Forces 15 137 12 [1,3,0,0,11,6,0,0,10,8,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step21542 : Forces 15 137 13 [1,3,0,0,0,6,11,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step21543 : Forces 15 137 13 [1,3,12,0,0,6,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step30956 : Forces 15 137 14 [1,3,0,12,0,6,11,0,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30957 : Forces 15 137 14 [1,3,13,12,0,6,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30958 : Forces 15 137 14 [1,3,0,12,13,6,11,0,10,8,0,9,5,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39080 : Forces 15 137 16 [1,3,0,12,0,6,11,13,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39081 : Forces 15 137 16 [1,3,15,12,0,6,11,13,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39082 : Forces 15 137 16 [1,3,0,12,15,6,11,13,10,8,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xe9cb50e5a45ad034618830c2),(1,p 0x325ad424418820c2)] ?_
  decide +kernel

theorem step39083 : Forces 15 137 16 [1,3,0,12,0,6,11,13,10,8,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step36284 : Forces 15 137 15 [1,3,0,12,0,6,11,13,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39081⟩, True.intro⟩, step39082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30959 : Forces 15 137 14 [1,3,0,12,0,6,11,13,10,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36284
  decide +kernel

theorem step30960 : Forces 15 137 14 [1,3,0,12,0,6,11,0,10,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21544 : Forces 15 137 13 [1,3,0,12,0,6,11,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30957⟩, True.intro⟩, step30958⟩, True.intro⟩, True.intro⟩, step30959⟩, True.intro⟩, True.intro⟩, step30960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21545 : Forces 15 137 13 [1,3,0,0,12,6,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21546 : Forces 15 137 13 [1,3,0,0,0,6,11,12,10,8,0,9,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21547 : Forces 15 137 13 [1,3,0,0,0,6,11,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step11636 : Forces 15 137 12 [1,3,0,0,0,6,11,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21543⟩, step21544⟩, step21545⟩, True.intro⟩, True.intro⟩, step21546⟩, True.intro⟩, True.intro⟩, step21547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21548 : Forces 15 137 13 [1,3,0,0,0,6,0,11,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21549 : Forces 15 137 13 [1,3,12,0,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step30961 : Forces 15 137 14 [1,3,0,12,0,6,0,11,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30962 : Forces 15 137 14 [1,3,13,12,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30963 : Forces 15 137 14 [1,3,0,12,13,6,0,11,10,8,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(333,p 0x2d6b2239cc1c318818c2),(333,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step39084 : Forces 15 137 16 [1,3,0,12,0,6,13,11,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39085 : Forces 15 137 16 [1,3,15,12,0,6,13,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39086 : Forces 15 137 16 [1,3,0,12,15,6,13,11,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step39087 : Forces 15 137 16 [1,3,0,12,0,6,13,11,10,8,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step36285 : Forces 15 137 15 [1,3,0,12,0,6,13,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39085⟩, True.intro⟩, step39086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30964 : Forces 15 137 14 [1,3,0,12,0,6,13,11,10,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36285
  decide +kernel

theorem step30965 : Forces 15 137 14 [1,3,0,12,0,6,0,11,10,8,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step21550 : Forces 15 137 13 [1,3,0,12,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30962⟩, True.intro⟩, step30963⟩, True.intro⟩, step30964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21551 : Forces 15 137 13 [1,3,0,0,12,6,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21552 : Forces 15 137 13 [1,3,0,0,0,6,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step21553 : Forces 15 137 13 [1,3,0,0,0,6,0,11,10,8,12,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step11637 : Forces 15 137 12 [1,3,0,0,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step21548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21549⟩, step21550⟩, step21551⟩, True.intro⟩, step21552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11638 : Forces 15 137 12 [1,3,0,0,0,6,0,0,10,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5144 : Forces 15 137 11 [1,3,0,0,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step11632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11633⟩, step11634⟩, step11635⟩, True.intro⟩, step11636⟩, step11637⟩, True.intro⟩, True.intro⟩, step11638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5145 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,8,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x32baa49cc44f34518828c2),(2,p 0x2eaa641cc3cd24418820c2),(2,p 0x2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2354 : Forces 15 137 10 [1,3,0,0,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step5138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5139⟩, step5140⟩, step5141⟩, True.intro⟩, step5142⟩, step5143⟩, step5144⟩, True.intro⟩, step5145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2355 : Forces 15 137 10 [1,3,0,0,0,6,0,0,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb2baa49cc44f34518828c2),(2,p 0x74e62cbaeaa641cc3cd24418820c2),(2,p 0xe630aaa9a239cc3491c318818c2)] ?_
  decide +kernel

end Pure15L137
