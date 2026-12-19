import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187138 : CertTree := (.conflictDup 3 6 7 10)
theorem t187138_ok : checkTreeNode 12 85 14 [1,2,0,6,9,10,8,13,5,7,4] [] [] t187138 = true := by
  decide +kernel
def t187137 : CertTree := (.conflictDup 0 3 8 11)
theorem t187137_ok : checkTreeNode 12 85 14 [1,2,13,6,9,10,8,0,5,7,4] [] [] t187137 = true := by
  decide +kernel
def t187136 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187136_ok : checkTreeNode 12 85 14 [1,2,0,6,9,10,8,0,5,7,4] [13] [] t187136 = true := by
  decide +kernel
def t187135 : CertTree := (.conflictDup 5 7 7 9)
theorem t187135_ok : checkTreeNode 12 85 14 [1,2,0,6,9,8,10,13,5,7,4] [] [] t187135 = true := by
  decide +kernel
def t187134 : CertTree := (.conflictDup 0 3 8 11)
theorem t187134_ok : checkTreeNode 12 85 14 [1,2,13,6,9,8,10,0,5,7,4] [] [] t187134 = true := by
  decide +kernel
def t187133 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187133_ok : checkTreeNode 12 85 14 [1,2,0,6,9,8,10,0,5,7,4] [13] [] t187133 = true := by
  decide +kernel
def t187132 : CertTree := (.conflictDup 5 7 7 10)
theorem t187132_ok : checkTreeNode 12 85 14 [1,2,0,6,8,13,9,10,5,7,4] [] [] t187132 = true := by
  decide +kernel
def t187131 : CertTree := (.conflictDup 0 3 8 11)
theorem t187131_ok : checkTreeNode 12 85 14 [1,2,13,6,8,0,9,10,5,7,4] [] [] t187131 = true := by
  decide +kernel
def t187130 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187130_ok : checkTreeNode 12 85 14 [1,2,0,6,8,0,9,10,5,7,4] [13] [] t187130 = true := by
  decide +kernel
def t187129 : CertTree := (.conflictDup 4 6 7 9)
theorem t187129_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,9,13,5,7,4] [] [] t187129 = true := by
  decide +kernel
def t187128 : CertTree := (.conflictDup 0 3 8 11)
theorem t187128_ok : checkTreeNode 12 85 14 [1,2,13,6,8,10,9,0,5,7,4] [] [] t187128 = true := by
  decide +kernel
def t187127 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187127_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,9,0,5,7,4] [13] [] t187127 = true := by
  decide +kernel
def t187126 : CertTree := (.conflictDup 5 7 7 10)
theorem t187126_ok : checkTreeNode 12 85 14 [1,2,0,6,8,9,13,10,5,7,4] [] [] t187126 = true := by
  decide +kernel
def t187125 : CertTree := (.conflictDup 0 3 8 11)
theorem t187125_ok : checkTreeNode 12 85 14 [1,2,13,6,8,9,0,10,5,7,4] [] [] t187125 = true := by
  decide +kernel
def t187124 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187124_ok : checkTreeNode 12 85 14 [1,2,0,6,8,9,0,10,5,7,4] [13] [] t187124 = true := by
  decide +kernel
def t187123 : CertTree := (.conflictDup 3 6 6 8)
theorem t187123_ok : checkTreeNode 12 85 14 [1,2,0,6,8,9,10,13,5,7,4] [] [] t187123 = true := by
  decide +kernel
def t187122 : CertTree := (.conflictDup 0 3 8 11)
theorem t187122_ok : checkTreeNode 12 85 14 [1,2,13,6,8,9,10,0,5,7,4] [] [] t187122 = true := by
  decide +kernel
def t187121 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187121_ok : checkTreeNode 12 85 14 [1,2,0,6,8,9,10,0,5,7,4] [13] [] t187121 = true := by
  decide +kernel
def t159211 : CertTree := (.branch false t187136 [(2,t187137),(7,t187138)])
theorem t159211_ok : checkTreeNode 12 85 13 [1,2,0,6,9,10,8,0,5,7,4] [] [] t159211 = true := by
  dsimp only [t159211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187136_ok,t187137_ok,t187138_ok]
  decide +kernel
def t159210 : CertTree := (.branch false t187133 [(2,t187134),(7,t187135)])
theorem t159210_ok : checkTreeNode 12 85 13 [1,2,0,6,9,8,10,0,5,7,4] [] [] t159210 = true := by
  dsimp only [t159210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187133_ok,t187134_ok,t187135_ok]
  decide +kernel
def t159209 : CertTree := (.branch false t187130 [(2,t187131),(5,t187132)])
theorem t159209_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,9,10,5,7,4] [] [] t159209 = true := by
  dsimp only [t159209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187130_ok,t187131_ok,t187132_ok]
  decide +kernel
def t159208 : CertTree := (.branch false t187127 [(2,t187128),(7,t187129)])
theorem t159208_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,9,0,5,7,4] [] [] t159208 = true := by
  dsimp only [t159208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187127_ok,t187128_ok,t187129_ok]
  decide +kernel
def t159207 : CertTree := (.branch false t187124 [(2,t187125),(6,t187126)])
theorem t159207_ok : checkTreeNode 12 85 13 [1,2,0,6,8,9,0,10,5,7,4] [] [] t159207 = true := by
  dsimp only [t159207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187124_ok,t187125_ok,t187126_ok]
  decide +kernel
def t159206 : CertTree := (.branch false t187121 [(2,t187122),(7,t187123)])
theorem t159206_ok : checkTreeNode 12 85 13 [1,2,0,6,8,9,10,0,5,7,4] [] [] t159206 = true := by
  dsimp only [t159206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187121_ok,t187122_ok,t187123_ok]
  decide +kernel
def t120286 : CertTree := (.advance 8 10 t159211)
theorem t120286_ok : checkTreeNode 12 85 12 [1,2,0,6,9,10,8,0,5,7,4] [] [] t120286 = true := by
  dsimp only [t120286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159211_ok]
  decide +kernel
def t120285 : CertTree := (.advance 8 10 t159210)
theorem t120285_ok : checkTreeNode 12 85 12 [1,2,0,6,9,8,10,0,5,7,4] [] [] t120285 = true := by
  dsimp only [t120285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159210_ok]
  decide +kernel
def t120284 : CertTree := (.advance 8 10 t159209)
theorem t120284_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,9,10,5,7,4] [] [] t120284 = true := by
  dsimp only [t120284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159209_ok]
  decide +kernel
def t120283 : CertTree := (.advance 8 10 t159208)
theorem t120283_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,9,0,5,7,4] [] [] t120283 = true := by
  dsimp only [t120283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159208_ok]
  decide +kernel
def t120282 : CertTree := (.advance 8 10 t159207)
theorem t120282_ok : checkTreeNode 12 85 12 [1,2,0,6,8,9,0,10,5,7,4] [] [] t120282 = true := by
  dsimp only [t120282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159207_ok]
  decide +kernel
def t120281 : CertTree := (.advance 8 10 t159206)
theorem t120281_ok : checkTreeNode 12 85 12 [1,2,0,6,8,9,10,0,5,7,4] [] [] t120281 = true := by
  dsimp only [t120281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159206_ok]
  decide +kernel
def t120280 : CertTree := (.conflictDup 4 7 7 10)
theorem t120280_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,11,5,9,4] [] [] t120280 = true := by
  decide +kernel
def t120279 : CertTree := (.conflictDup 1 3 9 11)
theorem t120279_ok : checkTreeNode 12 85 12 [1,2,11,6,10,7,8,0,5,9,4] [] [] t120279 = true := by
  decide +kernel
def t120278 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t120278_ok : checkTreeNode 12 85 12 [1,2,0,6,10,7,8,0,5,9,4] [11] [] t120278 = true := by
  decide +kernel
def t120277 : CertTree := (.conflictDup 6 8 8 11)
theorem t120277_ok : checkTreeNode 12 85 12 [1,2,0,6,7,9,8,11,5,10,4] [] [] t120277 = true := by
  decide +kernel
def t120276 : CertTree := (.conflictDup 0 3 9 11)
theorem t120276_ok : checkTreeNode 12 85 12 [1,2,11,6,7,9,8,0,5,10,4] [] [] t120276 = true := by
  decide +kernel
def t120275 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t120275_ok : checkTreeNode 12 85 12 [1,2,0,6,7,9,8,0,5,10,4] [11] [] t120275 = true := by
  decide +kernel
def t83065 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t83065_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,8,10,5,7,4] [] [] t83065 = true := by
  decide +kernel
def t83064 : CertTree := (.conflictDup 3 5 8 11)
theorem t83064_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,8,0,5,7,4] [] [] t83064 = true := by
  decide +kernel
def t83063 : CertTree := (.conflictDup 2 4 8 11)
theorem t83063_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,8,0,5,7,4] [] [] t83063 = true := by
  decide +kernel
def t83062 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83062_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,8,0,5,7,4] [10] [] t83062 = true := by
  decide +kernel
def t83061 : CertTree := (.conflictDup 3 5 7 9)
theorem t83061_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,8,10,5,7,4] [] [] t83061 = true := by
  decide +kernel
def t83060 : CertTree := (.advance 9 11 t120286)
theorem t83060_ok : checkTreeNode 12 85 11 [1,2,0,6,9,10,8,0,5,7,4] [] [] t83060 = true := by
  dsimp only [t83060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120286_ok]
  decide +kernel
def t83059 : CertTree := (.conflictDup 2 4 8 11)
theorem t83059_ok : checkTreeNode 12 85 11 [1,2,10,6,9,0,8,0,5,7,4] [] [] t83059 = true := by
  decide +kernel
def t83058 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83058_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,8,0,5,7,4] [10] [] t83058 = true := by
  decide +kernel
def t83057 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t83057_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,10,9,5,7,4] [] [] t83057 = true := by
  decide +kernel
def t83056 : CertTree := (.conflictDup 3 5 8 11)
theorem t83056_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,0,9,5,7,4] [] [] t83056 = true := by
  decide +kernel
def t83055 : CertTree := (.conflictDup 2 4 8 11)
theorem t83055_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,0,9,5,7,4] [] [] t83055 = true := by
  decide +kernel
def t83054 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83054_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,9,5,7,4] [10] [] t83054 = true := by
  decide +kernel
def t83053 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t83053_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,9,10,5,7,4] [] [] t83053 = true := by
  decide +kernel
def t83052 : CertTree := (.conflictDup 3 5 8 11)
theorem t83052_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,9,0,5,7,4] [] [] t83052 = true := by
  decide +kernel
def t83051 : CertTree := (.conflictDup 2 4 8 11)
theorem t83051_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,9,0,5,7,4] [] [] t83051 = true := by
  decide +kernel
def t83050 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83050_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,9,0,5,7,4] [10] [] t83050 = true := by
  decide +kernel
def t83049 : CertTree := (.conflictDup 3 5 7 9)
theorem t83049_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,10,5,7,4] [] [] t83049 = true := by
  decide +kernel
def t83048 : CertTree := (.advance 9 11 t120285)
theorem t83048_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,10,0,5,7,4] [] [] t83048 = true := by
  dsimp only [t83048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120285_ok]
  decide +kernel
def t83047 : CertTree := (.conflictDup 2 4 8 11)
theorem t83047_ok : checkTreeNode 12 85 11 [1,2,10,6,9,8,0,0,5,7,4] [] [] t83047 = true := by
  decide +kernel
def t83046 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83046_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,0,5,7,4] [10] [] t83046 = true := by
  decide +kernel
def t83045 : CertTree := (.advance 9 11 t120284)
theorem t83045_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,9,10,5,7,4] [] [] t83045 = true := by
  dsimp only [t83045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120284_ok]
  decide +kernel
def t83044 : CertTree := (.advance 9 11 t120283)
theorem t83044_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,9,0,5,7,4] [] [] t83044 = true := by
  dsimp only [t83044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120283_ok]
  decide +kernel
def t83043 : CertTree := (.conflictDup 2 4 8 11)
theorem t83043_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,9,0,5,7,4] [] [] t83043 = true := by
  decide +kernel
def t83042 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83042_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,9,0,5,7,4] [10] [] t83042 = true := by
  decide +kernel
def t83041 : CertTree := (.advance 9 11 t120282)
theorem t83041_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,10,5,7,4] [] [] t83041 = true := by
  dsimp only [t83041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120282_ok]
  decide +kernel
def t83040 : CertTree := (.advance 9 11 t120281)
theorem t83040_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,10,0,5,7,4] [] [] t83040 = true := by
  dsimp only [t83040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120281_ok]
  decide +kernel
def t83039 : CertTree := (.conflictDup 2 4 8 11)
theorem t83039_ok : checkTreeNode 12 85 11 [1,2,10,6,8,9,0,0,5,7,4] [] [] t83039 = true := by
  decide +kernel
def t83038 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83038_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,0,5,7,4] [10] [] t83038 = true := by
  decide +kernel
def t83037 : CertTree := (.conflictDup 5 7 8 11)
theorem t83037_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,10,7,5,9,4] [] [] t83037 = true := by
  decide +kernel
def t83036 : CertTree := (.conflictDup 4 6 8 11)
theorem t83036_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,0,7,5,9,4] [] [] t83036 = true := by
  decide +kernel
def t83035 : CertTree := (.conflictDup 0 3 9 11)
theorem t83035_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,0,7,5,9,4] [] [] t83035 = true := by
  decide +kernel
def t83034 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83034_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,7,5,9,4] [10] [] t83034 = true := by
  decide +kernel
def t83033 : CertTree := (.conflictDup 3 5 8 10)
theorem t83033_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,7,5,10,4] [] [] t83033 = true := by
  decide +kernel
def t83032 : CertTree := (.conflictDup 4 6 6 8)
theorem t83032_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,10,7,5,0,4] [] [] t83032 = true := by
  decide +kernel
def t83031 : CertTree := (.conflictDup 1 3 7 9)
theorem t83031_ok : checkTreeNode 12 85 11 [1,2,10,6,9,8,0,7,5,0,4] [] [] t83031 = true := by
  decide +kernel
def t83030 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83030_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,0,7,5,0,4] [10] [] t83030 = true := by
  decide +kernel
def t83029 : CertTree := (.conflictDup 3 5 9 11)
theorem t83029_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,7,5,10,4] [] [] t83029 = true := by
  decide +kernel
def t83028 : CertTree := (.conflictDup 4 6 6 8)
theorem t83028_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,10,7,5,0,4] [] [] t83028 = true := by
  decide +kernel
def t83027 : CertTree := (.conflictDup 1 3 7 9)
theorem t83027_ok : checkTreeNode 12 85 11 [1,2,10,6,8,9,0,7,5,0,4] [] [] t83027 = true := by
  decide +kernel
def t83026 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83026_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,0,7,5,0,4] [10] [] t83026 = true := by
  decide +kernel
def t83025 : CertTree := (.conflictDup 6 8 8 11)
theorem t83025_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,7,10,5,8,4] [] [] t83025 = true := by
  decide +kernel
def t83024 : CertTree := (.conflictDup 3 5 5 7)
theorem t83024_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,7,0,5,8,4] [] [] t83024 = true := by
  decide +kernel
def t83023 : CertTree := (.conflictDup 1 3 9 11)
theorem t83023_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,7,0,5,8,4] [] [] t83023 = true := by
  decide +kernel
def t83022 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83022_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,7,0,5,8,4] [10] [] t83022 = true := by
  decide +kernel
def t83021 : CertTree := (.conflictDup 6 8 8 11)
theorem t83021_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,7,10,5,8,4] [] [] t83021 = true := by
  decide +kernel
def t83020 : CertTree := (.conflictDup 5 7 8 11)
theorem t83020_ok : checkTreeNode 12 85 11 [1,2,0,6,9,10,7,0,5,8,4] [] [] t83020 = true := by
  decide +kernel
def t83019 : CertTree := (.conflictDup 1 3 9 11)
theorem t83019_ok : checkTreeNode 12 85 11 [1,2,10,6,9,0,7,0,5,8,4] [] [] t83019 = true := by
  decide +kernel
def t83018 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83018_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,7,0,5,8,4] [10] [] t83018 = true := by
  decide +kernel
def t83017 : CertTree := (.conflictDup 5 7 7 9)
theorem t83017_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,10,5,9,4] [] [] t83017 = true := by
  decide +kernel
def t83016 : CertTree := (.conflictDup 4 6 8 11)
theorem t83016_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,7,0,5,9,4] [] [] t83016 = true := by
  decide +kernel
def t83015 : CertTree := (.conflictDup 0 3 9 11)
theorem t83015_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,7,0,5,9,4] [] [] t83015 = true := by
  decide +kernel
def t83014 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83014_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,7,0,5,9,4] [10] [] t83014 = true := by
  decide +kernel
def t83013 : CertTree := (.conflictDup 3 5 9 11)
theorem t83013_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,7,0,5,10,4] [] [] t83013 = true := by
  decide +kernel
def t83012 : CertTree := (.conflictDup 4 6 6 8)
theorem t83012_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,7,10,5,0,4] [] [] t83012 = true := by
  decide +kernel
def t83011 : CertTree := (.conflictDup 2 4 5 7)
theorem t83011_ok : checkTreeNode 12 85 11 [1,2,10,6,8,9,7,0,5,0,4] [] [] t83011 = true := by
  decide +kernel
def t83010 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t83010_ok : checkTreeNode 12 85 11 [1,2,0,6,8,9,7,0,5,0,4] [10] [] t83010 = true := by
  decide +kernel
def t83009 : CertTree := (.conflictDup 5 7 8 11)
theorem t83009_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,10,9,5,8,4] [] [] t83009 = true := by
  decide +kernel
def t83008 : CertTree := (.conflictDup 4 6 8 11)
theorem t83008_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,0,9,5,8,4] [] [] t83008 = true := by
  decide +kernel
def t83007 : CertTree := (.conflictDup 1 3 9 11)
theorem t83007_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,0,9,5,8,4] [] [] t83007 = true := by
  decide +kernel
def t83006 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83006_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,0,9,5,8,4] [10] [] t83006 = true := by
  decide +kernel
def t83005 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t83005_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,9,10,5,8,4] [] [] t83005 = true := by
  decide +kernel
def t83004 : CertTree := (.conflictDup 4 6 8 11)
theorem t83004_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,9,0,5,8,4] [] [] t83004 = true := by
  decide +kernel
def t83003 : CertTree := (.conflictDup 1 3 9 11)
theorem t83003_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,9,0,5,8,4] [] [] t83003 = true := by
  decide +kernel
def t83002 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t83002_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,9,0,5,8,4] [10] [] t83002 = true := by
  decide +kernel
def t83001 : CertTree := (.conflictDup 3 5 7 9)
theorem t83001_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,10,5,8,4] [] [] t83001 = true := by
  decide +kernel
def t83000 : CertTree := (.conflictDup 5 7 8 11)
theorem t83000_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,10,0,5,8,4] [] [] t83000 = true := by
  decide +kernel
def t82999 : CertTree := (.conflictDup 1 3 9 11)
theorem t82999_ok : checkTreeNode 12 85 11 [1,2,10,6,9,7,0,0,5,8,4] [] [] t82999 = true := by
  decide +kernel
def t82998 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t82998_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,0,5,8,4] [10] [] t82998 = true := by
  decide +kernel
def t82997 : CertTree := (.conflictDup 3 5 8 10)
theorem t82997_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,8,5,10,4] [] [] t82997 = true := by
  decide +kernel
def t82996 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t82996_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,10,8,5,0,4] [] [] t82996 = true := by
  decide +kernel
def t82995 : CertTree := (.conflictDup 0 3 7 9)
theorem t82995_ok : checkTreeNode 12 85 11 [1,2,10,6,9,7,0,8,5,0,4] [] [] t82995 = true := by
  decide +kernel
def t82994 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82994_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,0,8,5,0,4] [10] [] t82994 = true := by
  decide +kernel
def t82993 : CertTree := (.conflictDup 6 8 8 11)
theorem t82993_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,10,5,9,4] [] [] t82993 = true := by
  decide +kernel
def t82992 : CertTree := (.branch false t120278 [(2,t120279),(7,t120280)])
theorem t82992_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,8,0,5,9,4] [] [] t82992 = true := by
  dsimp only [t82992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120278_ok,t120279_ok,t120280_ok]
  decide +kernel
def t82991 : CertTree := (.conflictDup 0 3 9 11)
theorem t82991_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,8,0,5,9,4] [] [] t82991 = true := by
  decide +kernel
def t82990 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82990_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,8,0,5,9,4] [10] [] t82990 = true := by
  decide +kernel
def t82989 : CertTree := (.conflictDup 3 5 9 11)
theorem t82989_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,9,0,5,10,4] [] [] t82989 = true := by
  decide +kernel
def t82988 : CertTree := (.conflictDup 4 6 7 9)
theorem t82988_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,9,10,5,0,4] [] [] t82988 = true := by
  decide +kernel
def t82987 : CertTree := (.conflictDup 2 4 5 7)
theorem t82987_ok : checkTreeNode 12 85 11 [1,2,10,6,8,7,9,0,5,0,4] [] [] t82987 = true := by
  decide +kernel
def t82986 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82986_ok : checkTreeNode 12 85 11 [1,2,0,6,8,7,9,0,5,0,4] [10] [] t82986 = true := by
  decide +kernel
def t82985 : CertTree := (.branch false t120275 [(2,t120276),(7,t120277)])
theorem t82985_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,8,0,5,10,4] [] [] t82985 = true := by
  dsimp only [t82985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120275_ok,t120276_ok,t120277_ok]
  decide +kernel
def t82984 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t82984_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,8,10,5,0,4] [] [] t82984 = true := by
  decide +kernel
def t82983 : CertTree := (.conflictDup 2 4 4 6)
theorem t82983_ok : checkTreeNode 12 85 11 [1,2,10,6,7,9,8,0,5,0,4] [] [] t82983 = true := by
  decide +kernel
def t82982 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82982_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,8,0,5,0,4] [10] [] t82982 = true := by
  decide +kernel
def t82981 : CertTree := (.conflictDup 7 9 9 11)
theorem t82981_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,9,5,10,4] [] [] t82981 = true := by
  decide +kernel
def t82980 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t82980_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,10,9,5,0,4] [] [] t82980 = true := by
  decide +kernel
def t82979 : CertTree := (.conflictDup 0 3 3 5)
theorem t82979_ok : checkTreeNode 12 85 11 [1,2,10,6,7,8,0,9,5,0,4] [] [] t82979 = true := by
  decide +kernel
def t82978 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82978_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,0,9,5,0,4] [10] [] t82978 = true := by
  decide +kernel
def t82977 : CertTree := (.conflictDup 4 6 8 10)
theorem t82977_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,9,0,5,10,4] [] [] t82977 = true := by
  decide +kernel
def t82976 : CertTree := (.conflictDup 4 6 7 9)
theorem t82976_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,9,10,5,0,4] [] [] t82976 = true := by
  decide +kernel
def t82975 : CertTree := (.conflictDup 0 3 3 5)
theorem t82975_ok : checkTreeNode 12 85 11 [1,2,10,6,7,8,9,0,5,0,4] [] [] t82975 = true := by
  decide +kernel
def t82974 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82974_ok : checkTreeNode 12 85 11 [1,2,0,6,7,8,9,0,5,0,4] [10] [] t82974 = true := by
  decide +kernel
def t47371 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47371_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,9,5,7,4] [] [] t47371 = true := by
  decide +kernel
def t47370 : CertTree := (.branch false t83062 [(2,t83063),(4,t83064),(7,t83065)])
theorem t47370_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,8,0,5,7,4] [] [] t47370 = true := by
  dsimp only [t47370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83062_ok,t83063_ok,t83064_ok,t83065_ok]
  decide +kernel
def t47369 : CertTree := (.branch false t83058 [(2,t83059),(5,t83060),(7,t83061)])
theorem t47369_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,8,0,5,7,4] [] [] t47369 = true := by
  dsimp only [t47369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83058_ok,t83059_ok,t83060_ok,t83061_ok]
  decide +kernel
def t47368 : CertTree := (.conflictDup 1 3 9 11)
theorem t47368_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,8,0,5,7,4] [] [] t47368 = true := by
  decide +kernel
def t47367 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t47367_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,0,5,7,4] [9] [] t47367 = true := by
  decide +kernel
def t47366 : CertTree := (.branch false t83054 [(2,t83055),(4,t83056),(6,t83057)])
theorem t47366_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,9,5,7,4] [] [] t47366 = true := by
  dsimp only [t47366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83054_ok,t83055_ok,t83056_ok,t83057_ok]
  decide +kernel
def t47365 : CertTree := (.branch false t83050 [(2,t83051),(4,t83052),(7,t83053)])
theorem t47365_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,9,0,5,7,4] [] [] t47365 = true := by
  dsimp only [t47365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83050_ok,t83051_ok,t83052_ok,t83053_ok]
  decide +kernel
def t47364 : CertTree := (.branch false t83046 [(2,t83047),(6,t83048),(7,t83049)])
theorem t47364_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,0,0,5,7,4] [] [] t47364 = true := by
  dsimp only [t47364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83046_ok,t83047_ok,t83048_ok,t83049_ok]
  decide +kernel
def t47363 : CertTree := (.conflictDup 1 3 9 11)
theorem t47363_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,0,0,5,7,4] [] [] t47363 = true := by
  decide +kernel
def t47362 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t47362_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,0,5,7,4] [9] [] t47362 = true := by
  decide +kernel
def t47361 : CertTree := (.conflictDup 3 5 7 9)
theorem t47361_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,9,5,7,4] [] [] t47361 = true := by
  decide +kernel
def t47360 : CertTree := (.branch false t83042 [(2,t83043),(5,t83044),(7,t83045)])
theorem t47360_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,9,0,5,7,4] [] [] t47360 = true := by
  dsimp only [t47360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83042_ok,t83043_ok,t83044_ok,t83045_ok]
  decide +kernel
def t47359 : CertTree := (.branch false t83038 [(2,t83039),(6,t83040),(7,t83041)])
theorem t47359_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,0,0,5,7,4] [] [] t47359 = true := by
  dsimp only [t47359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83038_ok,t83039_ok,t83040_ok,t83041_ok]
  decide +kernel
def t47358 : CertTree := (.conflictDup 1 3 9 11)
theorem t47358_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,0,0,5,7,4] [] [] t47358 = true := by
  decide +kernel
def t47357 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t47357_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,0,5,7,4] [9] [] t47357 = true := by
  decide +kernel
def t47356 : CertTree := (.branch false t83034 [(2,t83035),(4,t83036),(6,t83037)])
theorem t47356_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,7,5,9,4] [] [] t47356 = true := by
  dsimp only [t47356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83034_ok,t83035_ok,t83036_ok,t83037_ok]
  decide +kernel
def t47355 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47355_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,9,7,5,0,4] [] [] t47355 = true := by
  decide +kernel
def t47354 : CertTree := (.branch false t83030 [(2,t83031),(6,t83032),(9,t83033)])
theorem t47354_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,0,7,5,0,4] [] [] t47354 = true := by
  dsimp only [t47354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83030_ok,t83031_ok,t83032_ok,t83033_ok]
  decide +kernel
def t47353 : CertTree := (.conflictDup 0 3 7 9)
theorem t47353_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,0,7,5,0,4] [] [] t47353 = true := by
  decide +kernel
def t47352 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47352_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,7,5,0,4] [9] [] t47352 = true := by
  decide +kernel
def t47351 : CertTree := (.conflictDup 3 5 8 10)
theorem t47351_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,7,5,9,4] [] [] t47351 = true := by
  decide +kernel
def t47350 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t47350_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,9,7,5,0,4] [] [] t47350 = true := by
  decide +kernel
def t47349 : CertTree := (.branch false t83026 [(2,t83027),(6,t83028),(9,t83029)])
theorem t47349_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,0,7,5,0,4] [] [] t47349 = true := by
  dsimp only [t47349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83026_ok,t83027_ok,t83028_ok,t83029_ok]
  decide +kernel
def t47348 : CertTree := (.conflictDup 0 3 7 9)
theorem t47348_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,0,7,5,0,4] [] [] t47348 = true := by
  decide +kernel
def t47347 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t47347_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,7,5,0,4] [9] [] t47347 = true := by
  decide +kernel
def t47346 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47346_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,7,9,5,8,4] [] [] t47346 = true := by
  decide +kernel
def t47345 : CertTree := (.branch false t83022 [(2,t83023),(4,t83024),(7,t83025)])
theorem t47345_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,7,0,5,8,4] [] [] t47345 = true := by
  dsimp only [t47345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83022_ok,t83023_ok,t83024_ok,t83025_ok]
  decide +kernel
def t47344 : CertTree := (.branch false t83018 [(2,t83019),(5,t83020),(7,t83021)])
theorem t47344_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,7,0,5,8,4] [] [] t47344 = true := by
  dsimp only [t47344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83018_ok,t83019_ok,t83020_ok,t83021_ok]
  decide +kernel
def t47343 : CertTree := (.conflictDup 0 3 9 11)
theorem t47343_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,7,0,5,8,4] [] [] t47343 = true := by
  decide +kernel
def t47342 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t47342_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,7,0,5,8,4] [9] [] t47342 = true := by
  decide +kernel
def t47341 : CertTree := (.branch false t83014 [(2,t83015),(4,t83016),(7,t83017)])
theorem t47341_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,0,5,9,4] [] [] t47341 = true := by
  dsimp only [t47341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83014_ok,t83015_ok,t83016_ok,t83017_ok]
  decide +kernel
def t47340 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47340_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,9,5,0,4] [] [] t47340 = true := by
  decide +kernel
def t47339 : CertTree := (.conflictDup 3 5 5 7)
theorem t47339_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,7,0,5,0,4] [] [] t47339 = true := by
  decide +kernel
def t47338 : CertTree := (.conflictDup 2 4 5 7)
theorem t47338_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,7,0,5,0,4] [] [] t47338 = true := by
  decide +kernel
def t47337 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t47337_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,7,0,5,0,4] [9] [] t47337 = true := by
  decide +kernel
def t47336 : CertTree := (.conflictDup 3 5 8 10)
theorem t47336_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,7,0,5,9,4] [] [] t47336 = true := by
  decide +kernel
def t47335 : CertTree := (.conflictDup 3 5 7 9)
theorem t47335_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,7,9,5,0,4] [] [] t47335 = true := by
  decide +kernel
def t47334 : CertTree := (.branch false t83010 [(2,t83011),(7,t83012),(9,t83013)])
theorem t47334_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,7,0,5,0,4] [] [] t47334 = true := by
  dsimp only [t47334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83010_ok,t83011_ok,t83012_ok,t83013_ok]
  decide +kernel
def t47333 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t47333_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,7,0,5,0,4] [] [] t47333 = true := by
  decide +kernel
def t47332 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t47332_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,7,0,5,0,4] [9] [] t47332 = true := by
  decide +kernel
def t47331 : CertTree := (.branch false t83006 [(2,t83007),(4,t83008),(6,t83009)])
theorem t47331_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,9,5,8,4] [] [] t47331 = true := by
  dsimp only [t47331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83006_ok,t83007_ok,t83008_ok,t83009_ok]
  decide +kernel
def t47330 : CertTree := (.branch false t83002 [(2,t83003),(4,t83004),(7,t83005)])
theorem t47330_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,9,0,5,8,4] [] [] t47330 = true := by
  dsimp only [t47330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83002_ok,t83003_ok,t83004_ok,t83005_ok]
  decide +kernel
def t47329 : CertTree := (.branch false t82998 [(2,t82999),(6,t83000),(7,t83001)])
theorem t47329_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,0,0,5,8,4] [] [] t47329 = true := by
  dsimp only [t47329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82998_ok,t82999_ok,t83000_ok,t83001_ok]
  decide +kernel
def t47328 : CertTree := (.conflictDup 0 3 9 11)
theorem t47328_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,0,0,5,8,4] [] [] t47328 = true := by
  decide +kernel
def t47327 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t47327_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,0,5,8,4] [9] [] t47327 = true := by
  decide +kernel
def t47326 : CertTree := (.conflictDup 7 9 9 11)
theorem t47326_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,8,5,9,4] [] [] t47326 = true := by
  decide +kernel
def t47325 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47325_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,9,8,5,0,4] [] [] t47325 = true := by
  decide +kernel
def t47324 : CertTree := (.branch false t82994 [(2,t82995),(6,t82996),(9,t82997)])
theorem t47324_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,0,8,5,0,4] [] [] t47324 = true := by
  dsimp only [t47324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82994_ok,t82995_ok,t82996_ok,t82997_ok]
  decide +kernel
def t47323 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t47323_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,0,8,5,0,4] [] [] t47323 = true := by
  decide +kernel
def t47322 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47322_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,0,8,5,0,4] [9] [] t47322 = true := by
  decide +kernel
def t47321 : CertTree := (.branch false t82990 [(2,t82991),(4,t82992),(7,t82993)])
theorem t47321_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,0,5,9,4] [] [] t47321 = true := by
  dsimp only [t47321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82990_ok,t82991_ok,t82992_ok,t82993_ok]
  decide +kernel
def t47320 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47320_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,9,5,0,4] [] [] t47320 = true := by
  decide +kernel
def t47319 : CertTree := (.conflictDup 3 5 5 7)
theorem t47319_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,8,0,5,0,4] [] [] t47319 = true := by
  decide +kernel
def t47318 : CertTree := (.conflictDup 2 4 5 7)
theorem t47318_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,8,0,5,0,4] [] [] t47318 = true := by
  decide +kernel
def t47317 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t47317_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,8,0,5,0,4] [9] [] t47317 = true := by
  decide +kernel
def t47316 : CertTree := (.conflictDup 3 5 8 10)
theorem t47316_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,0,5,9,4] [] [] t47316 = true := by
  decide +kernel
def t47315 : CertTree := (.conflictDup 3 5 7 9)
theorem t47315_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,9,5,0,4] [] [] t47315 = true := by
  decide +kernel
def t47314 : CertTree := (.branch false t82986 [(2,t82987),(7,t82988),(9,t82989)])
theorem t47314_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,9,0,5,0,4] [] [] t47314 = true := by
  dsimp only [t47314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82986_ok,t82987_ok,t82988_ok,t82989_ok]
  decide +kernel
def t47313 : CertTree := (.conflictDup 2 4 4 6)
theorem t47313_ok : checkTreeNode 12 85 10 [1,2,9,6,8,7,0,0,5,0,4] [] [] t47313 = true := by
  decide +kernel
def t47312 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t47312_ok : checkTreeNode 12 85 10 [1,2,0,6,8,7,0,0,5,0,4] [9] [] t47312 = true := by
  decide +kernel
def t47311 : CertTree := (.conflictDup 3 5 9 11)
theorem t47311_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,8,0,5,9,4] [] [] t47311 = true := by
  decide +kernel
def t47310 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t47310_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,8,9,5,0,4] [] [] t47310 = true := by
  decide +kernel
def t47309 : CertTree := (.branch false t82982 [(2,t82983),(7,t82984),(9,t82985)])
theorem t47309_ok : checkTreeNode 12 85 10 [1,2,0,6,7,9,8,0,5,0,4] [] [] t47309 = true := by
  dsimp only [t47309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82982_ok,t82983_ok,t82984_ok,t82985_ok]
  decide +kernel
def t47308 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t47308_ok : checkTreeNode 12 85 10 [1,2,9,6,7,0,8,0,5,0,4] [] [] t47308 = true := by
  decide +kernel
def t47307 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t47307_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,8,0,5,0,4] [9] [] t47307 = true := by
  decide +kernel
def t47306 : CertTree := (.conflictDup 3 5 9 11)
theorem t47306_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,0,5,9,4] [] [] t47306 = true := by
  decide +kernel
def t47305 : CertTree := (.branch false t82978 [(2,t82979),(6,t82980),(9,t82981)])
theorem t47305_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,9,5,0,4] [] [] t47305 = true := by
  dsimp only [t47305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82978_ok,t82979_ok,t82980_ok,t82981_ok]
  decide +kernel
def t47304 : CertTree := (.branch false t82974 [(2,t82975),(7,t82976),(9,t82977)])
theorem t47304_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,9,0,5,0,4] [] [] t47304 = true := by
  dsimp only [t47304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82974_ok,t82975_ok,t82976_ok,t82977_ok]
  decide +kernel
def t47303 : CertTree := (.conflictDup 2 4 4 6)
theorem t47303_ok : checkTreeNode 12 85 10 [1,2,9,6,7,8,0,0,5,0,4] [] [] t47303 = true := by
  decide +kernel
def t47302 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t47302_ok : checkTreeNode 12 85 10 [1,2,0,6,7,8,0,0,5,0,4] [9] [] t47302 = true := by
  decide +kernel
def t24038 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t24038_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,8,5,7,4] [] [] t24038 = true := by
  decide +kernel
def t24037 : CertTree := (.branch false t47367 [(2,t47368),(4,t47369),(5,t47370),(7,t47371)])
theorem t24037_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,0,5,7,4] [] [] t24037 = true := by
  dsimp only [t24037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47367_ok,t47368_ok,t47369_ok,t47370_ok,t47371_ok]
  decide +kernel
def t24036 : CertTree := (.branch false t47362 [(2,t47363),(4,t47364),(6,t47365),(7,t47366)])
theorem t24036_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,0,5,7,4] [] [] t24036 = true := by
  dsimp only [t24036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47362_ok,t47363_ok,t47364_ok,t47365_ok,t47366_ok]
  decide +kernel
def t24035 : CertTree := (.branch false t47357 [(2,t47358),(5,t47359),(6,t47360),(7,t47361)])
theorem t24035_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,0,5,7,4] [] [] t24035 = true := by
  dsimp only [t24035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47357_ok,t47358_ok,t47359_ok,t47360_ok,t47361_ok]
  decide +kernel
def t24034 : CertTree := (.conflictDup 0 3 9 11)
theorem t24034_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,0,5,7,4] [] [] t24034 = true := by
  decide +kernel
def t24033 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t24033_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,0,5,7,4] [8] [] t24033 = true := by
  decide +kernel
def t24032 : CertTree := (.conflictDup 7 9 9 11)
theorem t24032_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,7,5,8,4] [] [] t24032 = true := by
  decide +kernel
def t24031 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24031_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,7,5,0,4] [] [] t24031 = true := by
  decide +kernel
def t24030 : CertTree := (.branch false t47352 [(2,t47353),(4,t47354),(6,t47355),(9,t47356)])
theorem t24030_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,7,5,0,4] [] [] t24030 = true := by
  dsimp only [t24030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47352_ok,t47353_ok,t47354_ok,t47355_ok,t47356_ok]
  decide +kernel
def t24029 : CertTree := (.branch false t47347 [(2,t47348),(5,t47349),(6,t47350),(9,t47351)])
theorem t24029_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,7,5,0,4] [] [] t24029 = true := by
  dsimp only [t24029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47347_ok,t47348_ok,t47349_ok,t47350_ok,t47351_ok]
  decide +kernel
def t24028 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t24028_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,7,5,0,4] [] [] t24028 = true := by
  decide +kernel
def t24027 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t24027_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,7,5,0,4] [8] [] t24027 = true := by
  decide +kernel
def t24026 : CertTree := (.branch false t47342 [(2,t47343),(4,t47344),(5,t47345),(7,t47346)])
theorem t24026_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,0,5,8,4] [] [] t24026 = true := by
  dsimp only [t24026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47342_ok,t47343_ok,t47344_ok,t47345_ok,t47346_ok]
  decide +kernel
def t24025 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24025_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,8,5,0,4] [] [] t24025 = true := by
  decide +kernel
def t24024 : CertTree := (.branch false t47337 [(2,t47338),(4,t47339),(7,t47340),(9,t47341)])
theorem t24024_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,7,0,5,0,4] [] [] t24024 = true := by
  dsimp only [t24024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47337_ok,t47338_ok,t47339_ok,t47340_ok,t47341_ok]
  decide +kernel
def t24023 : CertTree := (.branch false t47332 [(2,t47333),(5,t47334),(7,t47335),(9,t47336)])
theorem t24023_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,7,0,5,0,4] [] [] t24023 = true := by
  dsimp only [t24023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47332_ok,t47333_ok,t47334_ok,t47335_ok,t47336_ok]
  decide +kernel
def t24022 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t24022_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,7,0,5,0,4] [] [] t24022 = true := by
  decide +kernel
def t24021 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t24021_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,7,0,5,0,4] [8] [] t24021 = true := by
  decide +kernel
def t24020 : CertTree := (.branch false t47327 [(2,t47328),(4,t47329),(6,t47330),(7,t47331)])
theorem t24020_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,0,5,8,4] [] [] t24020 = true := by
  dsimp only [t24020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47327_ok,t47328_ok,t47329_ok,t47330_ok,t47331_ok]
  decide +kernel
def t24019 : CertTree := (.branch false t47322 [(2,t47323),(4,t47324),(6,t47325),(9,t47326)])
theorem t24019_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,8,5,0,4] [] [] t24019 = true := by
  dsimp only [t24019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47322_ok,t47323_ok,t47324_ok,t47325_ok,t47326_ok]
  decide +kernel
def t24018 : CertTree := (.branch false t47317 [(2,t47318),(4,t47319),(7,t47320),(9,t47321)])
theorem t24018_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,8,0,5,0,4] [] [] t24018 = true := by
  dsimp only [t24018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47317_ok,t47318_ok,t47319_ok,t47320_ok,t47321_ok]
  decide +kernel
def t24017 : CertTree := (.branch false t47312 [(2,t47313),(6,t47314),(7,t47315),(9,t47316)])
theorem t24017_ok : checkTreeNode 12 85 9 [1,2,0,6,8,7,0,0,5,0,4] [] [] t24017 = true := by
  dsimp only [t24017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47312_ok,t47313_ok,t47314_ok,t47315_ok,t47316_ok]
  decide +kernel
def t24016 : CertTree := (.dual 10000 [(64,p 0x172d492e990730f18a40c51852882942),(1019,p 0x5cb524ba641cc3c62902946),(63,p 0x5cb5249a641cc3c62902946),(128,p 0x2e5a924d120e61e2948),(382,p 0x2e5a924511ce61a2948),(382,p 0x5a9444739c314a),(64,p 0x529444739c314a),(382,p 0x529444739c294a)] [])
theorem t24016_ok : checkTreeNode 12 85 9 [1,2,8,6,0,7,0,0,5,0,4] [] [] t24016 = true := by
  decide +kernel
def t24015 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t24015_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,0,0,5,0,4] [8] [] t24015 = true := by
  decide +kernel
def t24014 : CertTree := (.conflictDup 3 5 8 10)
theorem t24014_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,0,5,8,4] [] [] t24014 = true := by
  decide +kernel
def t24013 : CertTree := (.conflictDup 3 5 7 9)
theorem t24013_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,8,5,0,4] [] [] t24013 = true := by
  decide +kernel
def t24012 : CertTree := (.branch false t47307 [(2,t47308),(5,t47309),(7,t47310),(9,t47311)])
theorem t24012_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,8,0,5,0,4] [] [] t24012 = true := by
  dsimp only [t24012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47307_ok,t47308_ok,t47309_ok,t47310_ok,t47311_ok]
  decide +kernel
def t24011 : CertTree := (.branch false t47302 [(2,t47303),(6,t47304),(7,t47305),(9,t47306)])
theorem t24011_ok : checkTreeNode 12 85 9 [1,2,0,6,7,8,0,0,5,0,4] [] [] t24011 = true := by
  dsimp only [t24011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47302_ok,t47303_ok,t47304_ok,t47305_ok,t47306_ok]
  decide +kernel
def t24010 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t24010_ok : checkTreeNode 12 85 9 [1,2,8,6,7,0,0,0,5,0,4] [] [] t24010 = true := by
  decide +kernel
def t24009 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t24009_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,0,0,5,0,4] [8] [] t24009 = true := by
  decide +kernel
def t11427 : CertTree := (.branch false t24033 [(2,t24034),(4,t24035),(5,t24036),(6,t24037),(7,t24038)])
theorem t11427_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,0,5,7,4] [] [] t11427 = true := by
  dsimp only [t11427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24033_ok,t24034_ok,t24035_ok,t24036_ok,t24037_ok,t24038_ok]
  decide +kernel
def t11426 : CertTree := (.branch false t24027 [(2,t24028),(4,t24029),(5,t24030),(6,t24031),(9,t24032)])
theorem t11426_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,7,5,0,4] [] [] t11426 = true := by
  dsimp only [t11426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24027_ok,t24028_ok,t24029_ok,t24030_ok,t24031_ok,t24032_ok]
  decide +kernel
def t11425 : CertTree := (.branch false t24021 [(2,t24022),(4,t24023),(5,t24024),(7,t24025),(9,t24026)])
theorem t11425_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,7,0,5,0,4] [] [] t11425 = true := by
  dsimp only [t11425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24021_ok,t24022_ok,t24023_ok,t24024_ok,t24025_ok,t24026_ok]
  decide +kernel
def t11424 : CertTree := (.branch false t24015 [(2,t24016),(4,t24017),(6,t24018),(7,t24019),(9,t24020)])
theorem t11424_ok : checkTreeNode 12 85 8 [1,2,0,6,0,7,0,0,5,0,4] [] [] t11424 = true := by
  dsimp only [t11424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24015_ok,t24016_ok,t24017_ok,t24018_ok,t24019_ok,t24020_ok]
  decide +kernel
def t11423 : CertTree := (.branch false t24009 [(2,t24010),(5,t24011),(6,t24012),(7,t24013),(9,t24014)])
theorem t11423_ok : checkTreeNode 12 85 8 [1,2,0,6,7,0,0,0,5,0,4] [] [] t11423 = true := by
  dsimp only [t11423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24009_ok,t24010_ok,t24011_ok,t24012_ok,t24013_ok,t24014_ok]
  decide +kernel
def t11422 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t11422_ok : checkTreeNode 12 85 8 [1,2,7,6,0,0,0,0,5,0,4] [] [] t11422 = true := by
  decide +kernel
def t11421 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t11421_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,0,5,0,4] [7] [] t11421 = true := by
  decide +kernel
def t4590 : CertTree := (.branch false t11421 [(2,t11422),(4,t11423),(5,t11424),(6,t11425),(7,t11426),(9,t11427)])
theorem t4590_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,0,0,5,0,4] [] [] t4590 = true := by
  dsimp only [t4590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11421_ok,t11422_ok,t11423_ok,t11424_ok,t11425_ok,t11426_ok,t11427_ok]
  decide +kernel
end Pure12L85
