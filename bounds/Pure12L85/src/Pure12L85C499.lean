import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t161359 : CertTree := (.conflictDup 6 8 8 10)
theorem t161359_ok : checkTreeNode 12 85 13 [1,3,11,0,7,2,12,6,10,8,5] [] [] t161359 = true := by
  decide +kernel
def t161358 : CertTree := (.conflictDup 2 4 8 11)
theorem t161358_ok : checkTreeNode 12 85 13 [1,3,11,12,7,2,0,6,10,8,5] [] [] t161358 = true := by
  decide +kernel
def t161357 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t161357_ok : checkTreeNode 12 85 13 [1,3,11,0,7,2,0,6,10,8,5] [12] [] t161357 = true := by
  decide +kernel
def t123138 : CertTree := (.conflictDup 4 7 8 11)
theorem t123138_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,11,6,9,7,5] [] [] t123138 = true := by
  decide +kernel
def t123137 : CertTree := (.conflictDup 3 6 8 11)
theorem t123137_ok : checkTreeNode 12 85 12 [1,3,0,11,8,2,0,6,9,7,5] [] [] t123137 = true := by
  decide +kernel
def t123136 : CertTree := (.conflictDup 0 3 7 9)
theorem t123136_ok : checkTreeNode 12 85 12 [1,3,11,0,8,2,0,6,9,7,5] [] [] t123136 = true := by
  decide +kernel
def t123135 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123135_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,0,6,9,7,5] [11] [] t123135 = true := by
  decide +kernel
def t123134 : CertTree := (.conflictDup 4 7 8 11)
theorem t123134_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,11,6,7,9,5] [] [] t123134 = true := by
  decide +kernel
def t123133 : CertTree := (.conflictDup 3 6 8 11)
theorem t123133_ok : checkTreeNode 12 85 12 [1,3,0,11,8,2,0,6,7,9,5] [] [] t123133 = true := by
  decide +kernel
def t123132 : CertTree := (.conflictDup 1 3 9 11)
theorem t123132_ok : checkTreeNode 12 85 12 [1,3,11,0,8,2,0,6,7,9,5] [] [] t123132 = true := by
  decide +kernel
def t123131 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123131_ok : checkTreeNode 12 85 12 [1,3,0,0,8,2,0,6,7,9,5] [11] [] t123131 = true := by
  decide +kernel
def t123130 : CertTree := (.conflictDup 5 7 9 11)
theorem t123130_ok : checkTreeNode 12 85 12 [1,3,0,0,7,2,11,6,10,8,5] [] [] t123130 = true := by
  decide +kernel
def t123129 : CertTree := (.conflictDup 3 5 8 10)
theorem t123129_ok : checkTreeNode 12 85 12 [1,3,0,11,7,2,0,6,10,8,5] [] [] t123129 = true := by
  decide +kernel
def t123128 : CertTree := (.branch false t161357 [(3,t161358),(6,t161359)])
theorem t123128_ok : checkTreeNode 12 85 12 [1,3,11,0,7,2,0,6,10,8,5] [] [] t123128 = true := by
  dsimp only [t123128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161357_ok,t161358_ok,t161359_ok]
  decide +kernel
def t123127 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123127_ok : checkTreeNode 12 85 12 [1,3,0,0,7,2,0,6,10,8,5] [11] [] t123127 = true := by
  decide +kernel
def t86125 : CertTree := (.conflictDup 5 7 9 11)
theorem t86125_ok : checkTreeNode 12 85 11 [1,3,0,0,9,2,10,6,8,7,5] [] [] t86125 = true := by
  decide +kernel
def t86124 : CertTree := (.conflictDup 3 6 7 10)
theorem t86124_ok : checkTreeNode 12 85 11 [1,3,0,10,9,2,0,6,8,7,5] [] [] t86124 = true := by
  decide +kernel
def t86123 : CertTree := (.conflictDup 0 3 7 9)
theorem t86123_ok : checkTreeNode 12 85 11 [1,3,10,0,9,2,0,6,8,7,5] [] [] t86123 = true := by
  decide +kernel
def t86122 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86122_ok : checkTreeNode 12 85 11 [1,3,0,0,9,2,0,6,8,7,5] [10] [] t86122 = true := by
  decide +kernel
def t86121 : CertTree := (.conflictDup 5 7 9 11)
theorem t86121_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,10,6,8,7,5] [] [] t86121 = true := by
  decide +kernel
def t86120 : CertTree := (.conflictDup 4 6 9 11)
theorem t86120_ok : checkTreeNode 12 85 11 [1,3,0,9,10,2,0,6,8,7,5] [] [] t86120 = true := by
  decide +kernel
def t86119 : CertTree := (.conflictDup 0 3 7 9)
theorem t86119_ok : checkTreeNode 12 85 11 [1,3,10,9,0,2,0,6,8,7,5] [] [] t86119 = true := by
  decide +kernel
def t86118 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86118_ok : checkTreeNode 12 85 11 [1,3,0,9,0,2,0,6,8,7,5] [10] [] t86118 = true := by
  decide +kernel
def t86117 : CertTree := (.branch false t123135 [(2,t123136),(3,t123137),(6,t123138)])
theorem t86117_ok : checkTreeNode 12 85 11 [1,3,0,0,8,2,0,6,9,7,5] [] [] t86117 = true := by
  dsimp only [t86117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123135_ok,t123136_ok,t123137_ok,t123138_ok]
  decide +kernel
def t86116 : CertTree := (.conflictDup 5 7 9 11)
theorem t86116_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,10,6,9,7,5] [] [] t86116 = true := by
  decide +kernel
def t86115 : CertTree := (.conflictDup 4 6 9 11)
theorem t86115_ok : checkTreeNode 12 85 11 [1,3,0,8,10,2,0,6,9,7,5] [] [] t86115 = true := by
  decide +kernel
def t86114 : CertTree := (.conflictDup 1 4 8 11)
theorem t86114_ok : checkTreeNode 12 85 11 [1,3,10,8,0,2,0,6,9,7,5] [] [] t86114 = true := by
  decide +kernel
def t86113 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86113_ok : checkTreeNode 12 85 11 [1,3,0,8,0,2,0,6,9,7,5] [10] [] t86113 = true := by
  decide +kernel
def t86112 : CertTree := (.conflictDup 3 5 8 10)
theorem t86112_ok : checkTreeNode 12 85 11 [1,3,0,8,9,2,0,6,10,7,5] [] [] t86112 = true := by
  decide +kernel
def t86111 : CertTree := (.conflictDup 5 7 9 11)
theorem t86111_ok : checkTreeNode 12 85 11 [1,3,0,8,9,2,10,6,0,7,5] [] [] t86111 = true := by
  decide +kernel
def t86110 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t86110_ok : checkTreeNode 12 85 11 [1,3,10,8,9,2,0,6,0,7,5] [] [] t86110 = true := by
  decide +kernel
def t86109 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t86109_ok : checkTreeNode 12 85 11 [1,3,0,8,9,2,0,6,0,7,5] [10] [] t86109 = true := by
  decide +kernel
def t86108 : CertTree := (.branch false t123131 [(2,t123132),(3,t123133),(6,t123134)])
theorem t86108_ok : checkTreeNode 12 85 11 [1,3,0,0,8,2,0,6,7,9,5] [] [] t86108 = true := by
  dsimp only [t86108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123131_ok,t123132_ok,t123133_ok,t123134_ok]
  decide +kernel
def t86107 : CertTree := (.branch false t123127 [(2,t123128),(3,t123129),(6,t123130)])
theorem t86107_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,6,10,8,5] [] [] t86107 = true := by
  dsimp only [t86107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123127_ok,t123128_ok,t123129_ok,t123130_ok]
  decide +kernel
def t86106 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(277,p 0xb92940b1c318818c2),(834,p 0x14948b1c318818c2)] [])
theorem t86106_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,10,6,0,8,5] [] [] t86106 = true := by
  decide +kernel
def t86105 : CertTree := (.dual 9997 [(588,p 0x5cb4a0b92730939441c834618830c2),(294,p 0x5cb4a0990730839439c834518828c2),(1471,p 0x4a52)] [])
theorem t86105_ok : checkTreeNode 12 85 11 [1,3,0,10,7,2,0,6,0,8,5] [] [] t86105 = true := by
  decide +kernel
def t86104 : CertTree := (.conflictDup 1 3 9 11)
theorem t86104_ok : checkTreeNode 12 85 11 [1,3,10,0,7,2,0,6,0,8,5] [] [] t86104 = true := by
  decide +kernel
def t86103 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86103_ok : checkTreeNode 12 85 11 [1,3,0,0,7,2,0,6,0,8,5] [10] [] t86103 = true := by
  decide +kernel
def t50295 : CertTree := (.conflictDup 6 8 8 10)
theorem t50295_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,9,6,8,7,5] [] [] t50295 = true := by
  decide +kernel
def t50294 : CertTree := (.branch false t86122 [(2,t86123),(3,t86124),(6,t86125)])
theorem t50294_ok : checkTreeNode 12 85 10 [1,3,0,0,9,2,0,6,8,7,5] [] [] t50294 = true := by
  dsimp only [t50294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86122_ok,t86123_ok,t86124_ok,t86125_ok]
  decide +kernel
def t50293 : CertTree := (.branch false t86118 [(2,t86119),(4,t86120),(6,t86121)])
theorem t50293_ok : checkTreeNode 12 85 10 [1,3,0,9,0,2,0,6,8,7,5] [] [] t50293 = true := by
  dsimp only [t50293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86118_ok,t86119_ok,t86120_ok,t86121_ok]
  decide +kernel
def t50292 : CertTree := (.conflictDup 1 3 9 11)
theorem t50292_ok : checkTreeNode 12 85 10 [1,3,9,0,0,2,0,6,8,7,5] [] [] t50292 = true := by
  decide +kernel
def t50291 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t50291_ok : checkTreeNode 12 85 10 [1,3,0,0,0,2,0,6,8,7,5] [9] [] t50291 = true := by
  decide +kernel
def t50290 : CertTree := (.advance 4 6 t86117)
theorem t50290_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,6,9,7,5] [] [] t50290 = true := by
  dsimp only [t50290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86117_ok]
  decide +kernel
def t50289 : CertTree := (.dual 9997 [(526,p 0x5cb4a05a4e2d261692913c618830c2),(351,p 0xb92940b1c318818c2),(702,p 0x12948b1c318818c2)] [])
theorem t50289_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,9,6,0,7,5] [] [] t50289 = true := by
  decide +kernel
def t50288 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a94730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t50288_ok : checkTreeNode 12 85 10 [1,3,0,9,8,2,0,6,0,7,5] [] [] t50288 = true := by
  decide +kernel
def t50287 : CertTree := (.conflictDup 1 3 9 11)
theorem t50287_ok : checkTreeNode 12 85 10 [1,3,9,0,8,2,0,6,0,7,5] [] [] t50287 = true := by
  decide +kernel
def t50286 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t50286_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,6,0,7,5] [9] [] t50286 = true := by
  decide +kernel
def t50285 : CertTree := (.branch false t86113 [(2,t86114),(4,t86115),(6,t86116)])
theorem t50285_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,6,9,7,5] [] [] t50285 = true := by
  dsimp only [t50285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86113_ok,t86114_ok,t86115_ok,t86116_ok]
  decide +kernel
def t50284 : CertTree := (.dual 10005 [(182,p 0x5cb4a05a4e2d262641483c618830c2),(182,p 0x5cb4a05a4e2d2622414834618830c2),(909,p 0x2e525025271e314824418820c2)] [])
theorem t50284_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,9,6,0,7,5] [] [] t50284 = true := by
  decide +kernel
def t50283 : CertTree := (.branch false t86109 [(2,t86110),(6,t86111),(8,t86112)])
theorem t50283_ok : checkTreeNode 12 85 10 [1,3,0,8,9,2,0,6,0,7,5] [] [] t50283 = true := by
  dsimp only [t50283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86109_ok,t86110_ok,t86111_ok,t86112_ok]
  decide +kernel
def t50282 : CertTree := (.conflictDup 1 3 9 11)
theorem t50282_ok : checkTreeNode 12 85 10 [1,3,9,8,0,2,0,6,0,7,5] [] [] t50282 = true := by
  decide +kernel
def t50281 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50281_ok : checkTreeNode 12 85 10 [1,3,0,8,0,2,0,6,0,7,5] [9] [] t50281 = true := by
  decide +kernel
def t50280 : CertTree := (.advance 4 6 t86108)
theorem t50280_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,6,7,9,5] [] [] t50280 = true := by
  dsimp only [t50280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86108_ok]
  decide +kernel
def t50279 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t50279_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,9,6,7,0,5] [] [] t50279 = true := by
  decide +kernel
def t50278 : CertTree := (.dual 9999 [(667,p 0xb96a48b520b92730939441c834618830c2),(166,p 0xb96a48b520990730839439c834618830c2),(1500,p 0x5294)] [])
theorem t50278_ok : checkTreeNode 12 85 10 [1,3,0,9,8,2,0,6,7,0,5] [] [] t50278 = true := by
  decide +kernel
def t50277 : CertTree := (.conflictDup 0 3 7 9)
theorem t50277_ok : checkTreeNode 12 85 10 [1,3,9,0,8,2,0,6,7,0,5] [] [] t50277 = true := by
  decide +kernel
def t50276 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t50276_ok : checkTreeNode 12 85 10 [1,3,0,0,8,2,0,6,7,0,5] [9] [] t50276 = true := by
  decide +kernel
def t50275 : CertTree := (.branch false t86103 [(2,t86104),(3,t86105),(6,t86106),(8,t86107)])
theorem t50275_ok : checkTreeNode 12 85 10 [1,3,0,0,7,2,0,6,0,8,5] [] [] t50275 = true := by
  dsimp only [t50275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86103_ok,t86104_ok,t86105_ok,t86106_ok,t86107_ok]
  decide +kernel
def t50274 : CertTree := (.dual 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] [])
theorem t50274_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,6,9,8,5] [] [] t50274 = true := by
  decide +kernel
def t50273 : CertTree := (.dual 10005 [(182,p 0x5cb4a05a4e2d262641483c618830c2),(182,p 0x5cb4a05a4e2d2622414834618830c2),(909,p 0x2e525025271e314824418820c2)] [])
theorem t50273_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,9,6,0,8,5] [] [] t50273 = true := by
  decide +kernel
def t50272 : CertTree := (.dual 99 [(3,p 0x5cb4a0b96730a39449c83c618830c2),(5,p 0x5cb4a0992730839439c834618830c2)] [])
theorem t50272_ok : checkTreeNode 12 85 10 [1,3,0,7,9,2,0,6,0,8,5] [] [] t50272 = true := by
  decide +kernel
def t50271 : CertTree := (.conflictDup 0 3 9 11)
theorem t50271_ok : checkTreeNode 12 85 10 [1,3,9,7,0,2,0,6,0,8,5] [] [] t50271 = true := by
  decide +kernel
def t50270 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50270_ok : checkTreeNode 12 85 10 [1,3,0,7,0,2,0,6,0,8,5] [9] [] t50270 = true := by
  decide +kernel
def t26145 : CertTree := (.branch false t50291 [(2,t50292),(3,t50293),(4,t50294),(6,t50295)])
theorem t26145_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,6,8,7,5] [] [] t26145 = true := by
  dsimp only [t26145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50291_ok,t50292_ok,t50293_ok,t50294_ok,t50295_ok]
  decide +kernel
def t26144 : CertTree := (.dual 40 [(1,p 0xb96940b49c5a4c4d13c618830c2),(3,p 0xb96940949c4a4c44d24418820c2),(3,p 0x4a523491c318818c2)] [])
theorem t26144_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,6,0,7,5] [] [] t26144 = true := by
  decide +kernel
def t26143 : CertTree := (.branch false t50286 [(2,t50287),(3,t50288),(6,t50289),(8,t50290)])
theorem t26143_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,6,0,7,5] [] [] t26143 = true := by
  dsimp only [t26143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50286_ok,t50287_ok,t50288_ok,t50289_ok,t50290_ok]
  decide +kernel
def t26142 : CertTree := (.branch false t50281 [(2,t50282),(4,t50283),(6,t50284),(8,t50285)])
theorem t26142_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,6,0,7,5] [] [] t26142 = true := by
  dsimp only [t26142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50281_ok,t50282_ok,t50283_ok,t50284_ok,t50285_ok]
  decide +kernel
def t26141 : CertTree := (.conflictDup 0 3 9 11)
theorem t26141_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,6,0,7,5] [] [] t26141 = true := by
  decide +kernel
def t26140 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26140_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,6,0,7,5] [8] [] t26140 = true := by
  decide +kernel
def t26139 : CertTree := (.conflictDup 7 9 9 11)
theorem t26139_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,6,7,8,5] [] [] t26139 = true := by
  decide +kernel
def t26138 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26138_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,8,6,7,0,5] [] [] t26138 = true := by
  decide +kernel
def t26137 : CertTree := (.branch false t50276 [(2,t50277),(3,t50278),(6,t50279),(9,t50280)])
theorem t26137_ok : checkTreeNode 12 85 9 [1,3,0,0,8,2,0,6,7,0,5] [] [] t26137 = true := by
  dsimp only [t26137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50276_ok,t50277_ok,t50278_ok,t50279_ok,t50280_ok]
  decide +kernel
def t26136 : CertTree := (.dual 9996 [(333,p 0x172d4916a41728e626414834618830c2),(334,p 0x172d4916a41320e61e314824418820c2),(666,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t26136_ok : checkTreeNode 12 85 9 [1,3,0,8,0,2,0,6,7,0,5] [] [] t26136 = true := by
  decide +kernel
def t26135 : CertTree := (.dual 9999 [(667,p 0x172d4916a41324e62268a41842082102),(666,p 0x172d4916a41320e61e68a41842082102),(667,p 0x2e52921ce71a2108)] [])
theorem t26135_ok : checkTreeNode 12 85 9 [1,3,8,0,0,2,0,6,7,0,5] [] [] t26135 = true := by
  decide +kernel
def t26134 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t26134_ok : checkTreeNode 12 85 9 [1,3,0,0,0,2,0,6,7,0,5] [8] [] t26134 = true := by
  decide +kernel
def t26133 : CertTree := (.advance 4 6 t50275)
theorem t26133_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,6,0,8,5] [] [] t26133 = true := by
  dsimp only [t26133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50275_ok]
  decide +kernel
def t26132 : CertTree := (.dual 10003 [(370,p 0x172d4916a4172ce614729134618830c2),(371,p 0x172d4916a41524e612728f34618830c2),(1111,p 0xa52818c6),(2222,p 0x5294)] [])
theorem t26132_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,6,8,0,5] [] [] t26132 = true := by
  decide +kernel
def t26131 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492913c618830c2),(294,p 0x175cb4a0524e252612928f34618830c2),(588,p 0x2eb92940d1c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t26131_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,8,6,0,0,5] [] [] t26131 = true := by
  decide +kernel
def t26130 : CertTree := (.dual 10001 [(645,p 0x175cb4a0a94730939441c834618830c2),(323,p 0xbae5a5044839839ca2c418820c2),(967,p 0x2a4a52)] [])
theorem t26130_ok : checkTreeNode 12 85 9 [1,3,0,8,7,2,0,6,0,0,5] [] [] t26130 = true := by
  decide +kernel
def t26129 : CertTree := (.dual 10001 [(357,p 0x175cb4a0b92730939478c41862083102),(536,p 0x175cb4a0990730839468c41852082902),(357,p 0x174c94a039ce),(1607,p 0x5c94a439ce)] [])
theorem t26129_ok : checkTreeNode 12 85 9 [1,3,8,0,7,2,0,6,0,0,5] [] [] t26129 = true := by
  decide +kernel
def t26128 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t26128_ok : checkTreeNode 12 85 9 [1,3,0,0,7,2,0,6,0,0,5] [8] [] t26128 = true := by
  decide +kernel
def t26127 : CertTree := (.branch false t50270 [(2,t50271),(4,t50272),(6,t50273),(8,t50274)])
theorem t26127_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,6,0,8,5] [] [] t26127 = true := by
  dsimp only [t26127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50270_ok,t50271_ok,t50272_ok,t50273_ok,t50274_ok]
  decide +kernel
def t26126 : CertTree := (.dual 9996 [(333,p 0x172d4916a41728e626414834618830c2),(334,p 0x172d4916a41320e61e314824418820c2),(666,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t26126_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,6,8,0,5] [] [] t26126 = true := by
  decide +kernel
def t26125 : CertTree := (.dual 10000 [(286,p 0x175cb4a05a4e2d262241483c618830c2),(285,p 0x175cb4a05a4e292622414834518828c2),(572,p 0xbae525025271a314824418820c2)] [])
theorem t26125_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,8,6,0,0,5] [] [] t26125 = true := by
  decide +kernel
def t26124 : CertTree := (.dual 10001 [(645,p 0x175cb4a0a94730939441c834618830c2),(323,p 0xbae5a5044839839ca2c418820c2),(967,p 0x2a4a52)] [])
theorem t26124_ok : checkTreeNode 12 85 9 [1,3,0,7,8,2,0,6,0,0,5] [] [] t26124 = true := by
  decide +kernel
def t26123 : CertTree := (.dual 9999 [(185,p 0x175cb4a089073111ca40c51862883142),(1296,p 0x2eb96941120e61e3148),(556,p 0xba64a50448398314a)] [])
theorem t26123_ok : checkTreeNode 12 85 9 [1,3,8,7,0,2,0,6,0,0,5] [] [] t26123 = true := by
  decide +kernel
def t26122 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26122_ok : checkTreeNode 12 85 9 [1,3,0,7,0,2,0,6,0,0,5] [8] [] t26122 = true := by
  decide +kernel
def t12879 : CertTree := (.branch false t26140 [(2,t26141),(3,t26142),(4,t26143),(6,t26144),(8,t26145)])
theorem t12879_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,6,0,7,5] [] [] t12879 = true := by
  dsimp only [t12879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26140_ok,t26141_ok,t26142_ok,t26143_ok,t26144_ok,t26145_ok]
  decide +kernel
def t12878 : CertTree := (.branch false t26134 [(2,t26135),(3,t26136),(4,t26137),(6,t26138),(9,t26139)])
theorem t12878_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,6,7,0,5] [] [] t12878 = true := by
  dsimp only [t12878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26134_ok,t26135_ok,t26136_ok,t26137_ok,t26138_ok,t26139_ok]
  decide +kernel
def t12877 : CertTree := (.dual 9999 [(357,p 0x2eb96940b49c5a4c4d13c618830c2),(357,p 0x2eb96940a49c4a4c44d24418820c2),(1072,p 0xba64a503491c318818c2)] [])
theorem t12877_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,7,6,0,0,5] [] [] t12877 = true := by
  decide +kernel
def t12876 : CertTree := (.branch false t26128 [(2,t26129),(3,t26130),(6,t26131),(8,t26132),(9,t26133)])
theorem t12876_ok : checkTreeNode 12 85 8 [1,3,0,0,7,2,0,6,0,0,5] [] [] t12876 = true := by
  dsimp only [t12876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26128_ok,t26129_ok,t26130_ok,t26131_ok,t26132_ok,t26133_ok]
  decide +kernel
def t12875 : CertTree := (.branch false t26122 [(2,t26123),(4,t26124),(6,t26125),(8,t26126),(9,t26127)])
theorem t12875_ok : checkTreeNode 12 85 8 [1,3,0,7,0,2,0,6,0,0,5] [] [] t12875 = true := by
  dsimp only [t12875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26122_ok,t26123_ok,t26124_ok,t26125_ok,t26126_ok,t26127_ok]
  decide +kernel
def t12874 : CertTree := (.dual 10002 [(1429,p 0x2eb94941120e61e68841842082102),(1428,p 0x2e992940f1ce61a2108)] [])
theorem t12874_ok : checkTreeNode 12 85 8 [1,3,7,0,0,2,0,6,0,0,5] [] [] t12874 = true := by
  decide +kernel
def t12873 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t12873_ok : checkTreeNode 12 85 8 [1,3,0,0,0,2,0,6,0,0,5] [7] [] t12873 = true := by
  decide +kernel
def t5602 : CertTree := (.branch false t12873 [(2,t12874),(3,t12875),(4,t12876),(6,t12877),(8,t12878),(9,t12879)])
theorem t5602_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,6,0,0,5] [] [] t5602 = true := by
  dsimp only [t5602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12873_ok,t12874_ok,t12875_ok,t12876_ok,t12877_ok,t12878_ok,t12879_ok]
  decide +kernel
end Pure12L85
