import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229414 : CertTree := (.conflictDup 0 4 7 10)
theorem t229414_ok : checkTreeNode 11 72 17 [2,1,10,12,6,8,7,16,4,5] [] [] t229414 = true := by
  decide +kernel
def t229413 : CertTree := (.dual 1 [] [])
theorem t229413_ok : checkTreeNode 11 72 17 [2,1,10,12,6,8,7,0,4,5] [16] [] t229413 = true := by
  decide +kernel
def t227520 : CertTree := (.branch false t229413 [(7,t229414)])
theorem t227520_ok : checkTreeNode 11 72 16 [2,1,10,12,6,8,7,0,4,5] [] [] t227520 = true := by
  dsimp only [t227520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229413_ok,t229414_ok]
  decide +kernel
def t223954 : CertTree := (.advance 5 7 t227520)
theorem t223954_ok : checkTreeNode 11 72 15 [2,1,10,12,6,8,7,0,4,5] [] [] t223954 = true := by
  dsimp only [t223954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227520_ok]
  decide +kernel
def t223953 : CertTree := (.conflictDup 3 5 7 9)
theorem t223953_ok : checkTreeNode 11 72 15 [2,1,10,6,12,8,7,14,4,5] [] [] t223953 = true := by
  decide +kernel
def t223952 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223952_ok : checkTreeNode 11 72 15 [2,1,10,6,12,8,7,0,4,5] [14] [] t223952 = true := by
  decide +kernel
def t215524 : CertTree := (.advance 4 6 t223954)
theorem t215524_ok : checkTreeNode 11 72 14 [2,1,10,12,6,8,7,0,4,5] [] [] t215524 = true := by
  dsimp only [t215524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223954_ok]
  decide +kernel
def t215523 : CertTree := (.conflictDup 2 5 6 10)
theorem t215523_ok : checkTreeNode 11 72 14 [2,1,13,8,6,10,7,11,4,5] [12] [] t215523 = true := by
  decide +kernel
def t215522 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215522_ok : checkTreeNode 11 72 14 [2,1,0,8,6,10,7,11,4,5] [13,12] [] t215522 = true := by
  decide +kernel
def t215521 : CertTree := (.conflictDup 0 3 7 10)
theorem t215521_ok : checkTreeNode 11 72 14 [2,1,13,6,8,10,12,7,4,5] [] [] t215521 = true := by
  decide +kernel
def t215520 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t215520_ok : checkTreeNode 11 72 14 [2,1,0,6,8,10,12,7,4,5] [13] [] t215520 = true := by
  decide +kernel
def t215519 : CertTree := (.conflictDup 2 4 6 9)
theorem t215519_ok : checkTreeNode 11 72 14 [2,1,13,6,10,11,7,8,4,5] [] [] t215519 = true := by
  decide +kernel
def t215518 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t215518_ok : checkTreeNode 11 72 14 [2,1,0,6,10,11,7,8,4,5] [13] [] t215518 = true := by
  decide +kernel
def t215517 : CertTree := (.branch false t223952 [(7,t223953)])
theorem t215517_ok : checkTreeNode 11 72 14 [2,1,10,6,12,8,7,0,4,5] [] [] t215517 = true := by
  dsimp only [t215517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223952_ok,t223953_ok]
  decide +kernel
def t198355 : CertTree := (.conflictDup 3 6 6 10)
theorem t198355_ok : checkTreeNode 11 72 13 [2,1,0,12,6,8,10,7,4,5] [] [] t198355 = true := by
  decide +kernel
def t198354 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t198354_ok : checkTreeNode 11 72 13 [2,1,12,0,6,8,10,7,4,5] [] [] t198354 = true := by
  decide +kernel
def t198353 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t198353_ok : checkTreeNode 11 72 13 [2,1,0,0,6,8,10,7,4,5] [12] [] t198353 = true := by
  decide +kernel
def t198352 : CertTree := (.conflictDup 3 6 6 10)
theorem t198352_ok : checkTreeNode 11 72 13 [2,1,0,8,6,12,10,7,4,5] [] [] t198352 = true := by
  decide +kernel
def t198351 : CertTree := (.conflictDup 2 5 6 10)
theorem t198351_ok : checkTreeNode 11 72 13 [2,1,12,8,6,0,10,7,4,5] [] [] t198351 = true := by
  decide +kernel
def t198350 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t198350_ok : checkTreeNode 11 72 13 [2,1,0,8,6,0,10,7,4,5] [12] [] t198350 = true := by
  decide +kernel
def t198349 : CertTree := (.conflictDup 4 7 7 10)
theorem t198349_ok : checkTreeNode 11 72 13 [2,1,0,10,6,8,7,12,4,5] [11] [] t198349 = true := by
  decide +kernel
def t198348 : CertTree := (.conflictDup 0 3 5 7)
theorem t198348_ok : checkTreeNode 11 72 13 [2,1,12,10,6,8,7,0,4,5] [11] [] t198348 = true := by
  decide +kernel
def t198347 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198347_ok : checkTreeNode 11 72 13 [2,1,0,10,6,8,7,0,4,5] [12,11] [] t198347 = true := by
  decide +kernel
def t198346 : CertTree := (.conflictDup 4 7 7 10)
theorem t198346_ok : checkTreeNode 11 72 13 [2,1,10,0,6,8,7,12,4,5] [] [] t198346 = true := by
  decide +kernel
def t198345 : CertTree := (.advance 0 3 t215524)
theorem t198345_ok : checkTreeNode 11 72 13 [2,1,10,12,6,8,7,0,4,5] [] [] t198345 = true := by
  dsimp only [t198345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215524_ok]
  decide +kernel
def t198344 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t198344_ok : checkTreeNode 11 72 13 [2,1,10,0,6,8,7,0,4,5] [12] [] t198344 = true := by
  decide +kernel
def t198343 : CertTree := (.conflictDup 2 4 7 10)
theorem t198343_ok : checkTreeNode 11 72 13 [2,1,12,8,6,10,7,11,4,5] [] [] t198343 = true := by
  decide +kernel
def t198342 : CertTree := (.branch false t215522 [(2,t215523)])
theorem t198342_ok : checkTreeNode 11 72 13 [2,1,0,8,6,10,7,11,4,5] [12] [] t198342 = true := by
  dsimp only [t198342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215522_ok,t215523_ok]
  decide +kernel
def t198341 : CertTree := (.conflictDup 0 4 7 10)
theorem t198341_ok : checkTreeNode 11 72 13 [2,1,10,8,6,0,7,12,4,5] [] [] t198341 = true := by
  decide +kernel
def t198340 : CertTree := (.conflictDup 1 4 5 7)
theorem t198340_ok : checkTreeNode 11 72 13 [2,1,10,8,6,12,7,0,4,5] [] [] t198340 = true := by
  decide +kernel
def t198339 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198339_ok : checkTreeNode 11 72 13 [2,1,10,8,6,0,7,0,4,5] [12] [] t198339 = true := by
  decide +kernel
def t198338 : CertTree := (.conflictDup 2 5 5 9)
theorem t198338_ok : checkTreeNode 11 72 13 [2,1,12,11,6,7,8,10,4,5] [] [] t198338 = true := by
  decide +kernel
def t198337 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198337_ok : checkTreeNode 11 72 13 [2,1,0,11,6,7,8,10,4,5] [12] [] t198337 = true := by
  decide +kernel
def t198336 : CertTree := (.conflictDup 3 6 7 10)
theorem t198336_ok : checkTreeNode 11 72 13 [2,1,0,8,6,7,10,12,4,5] [11] [] t198336 = true := by
  decide +kernel
def t198335 : CertTree := (.conflictDup 0 4 4 7)
theorem t198335_ok : checkTreeNode 11 72 13 [2,1,12,8,6,7,10,0,4,5] [11] [] t198335 = true := by
  decide +kernel
def t198334 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198334_ok : checkTreeNode 11 72 13 [2,1,0,8,6,7,10,0,4,5] [12,11] [] t198334 = true := by
  decide +kernel
def t198333 : CertTree := (.conflictDup 3 6 7 10)
theorem t198333_ok : checkTreeNode 11 72 13 [2,1,0,7,6,8,10,12,4,5] [11] [] t198333 = true := by
  decide +kernel
def t198332 : CertTree := (.conflictDup 1 3 3 5)
theorem t198332_ok : checkTreeNode 11 72 13 [2,1,12,7,6,8,10,0,4,5] [11] [] t198332 = true := by
  decide +kernel
def t198331 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198331_ok : checkTreeNode 11 72 13 [2,1,0,7,6,8,10,0,4,5] [12,11] [] t198331 = true := by
  decide +kernel
def t198330 : CertTree := (.conflictDup 3 5 5 7)
theorem t198330_ok : checkTreeNode 11 72 13 [2,1,0,6,12,10,8,7,4,5] [] [] t198330 = true := by
  decide +kernel
def t198329 : CertTree := (.conflictDup 1 4 6 9)
theorem t198329_ok : checkTreeNode 11 72 13 [2,1,12,6,0,10,8,7,4,5] [] [] t198329 = true := by
  decide +kernel
def t198328 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198328_ok : checkTreeNode 11 72 13 [2,1,0,6,0,10,8,7,4,5] [12] [] t198328 = true := by
  decide +kernel
def t198327 : CertTree := (.conflictDup 3 6 6 10)
theorem t198327_ok : checkTreeNode 11 72 13 [2,1,0,6,12,8,10,7,4,5] [] [] t198327 = true := by
  decide +kernel
def t198326 : CertTree := (.conflictDup 0 4 6 9)
theorem t198326_ok : checkTreeNode 11 72 13 [2,1,12,6,0,8,10,7,4,5] [] [] t198326 = true := by
  decide +kernel
def t198325 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198325_ok : checkTreeNode 11 72 13 [2,1,0,6,0,8,10,7,4,5] [12] [] t198325 = true := by
  decide +kernel
def t198324 : CertTree := (.conflictDup 3 6 6 10)
theorem t198324_ok : checkTreeNode 11 72 13 [2,1,0,6,8,12,10,7,4,5] [] [] t198324 = true := by
  decide +kernel
def t198323 : CertTree := (.conflictDup 2 5 6 10)
theorem t198323_ok : checkTreeNode 11 72 13 [2,1,12,6,8,0,10,7,4,5] [] [] t198323 = true := by
  decide +kernel
def t198322 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t198322_ok : checkTreeNode 11 72 13 [2,1,0,6,8,0,10,7,4,5] [12] [] t198322 = true := by
  decide +kernel
def t198321 : CertTree := (.branch false t215520 [(2,t215521)])
theorem t198321_ok : checkTreeNode 11 72 13 [2,1,0,6,8,10,12,7,4,5] [] [] t198321 = true := by
  dsimp only [t198321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215520_ok,t215521_ok]
  decide +kernel
def t198320 : CertTree := (.conflictDup 2 4 4 6)
theorem t198320_ok : checkTreeNode 11 72 13 [2,1,12,6,8,10,0,7,4,5] [] [] t198320 = true := by
  decide +kernel
def t198319 : CertTree := (.dual 6 [(1,p 0x2639cc24418820c2)] [])
theorem t198319_ok : checkTreeNode 11 72 13 [2,1,0,6,8,10,0,7,4,5] [12] [] t198319 = true := by
  decide +kernel
def t198318 : CertTree := (.branch false t215518 [(2,t215519)])
theorem t198318_ok : checkTreeNode 11 72 13 [2,1,0,6,10,11,7,8,4,5] [] [] t198318 = true := by
  dsimp only [t198318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215518_ok,t215519_ok]
  decide +kernel
def t198317 : CertTree := (.conflictDup 2 4 7 9)
theorem t198317_ok : checkTreeNode 11 72 13 [2,1,10,6,0,8,7,12,4,5] [] [] t198317 = true := by
  decide +kernel
def t198316 : CertTree := (.advance 0 3 t215517)
theorem t198316_ok : checkTreeNode 11 72 13 [2,1,10,6,12,8,7,0,4,5] [] [] t198316 = true := by
  dsimp only [t198316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215517_ok]
  decide +kernel
def t198315 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t198315_ok : checkTreeNode 11 72 13 [2,1,10,6,0,8,7,0,4,5] [12] [] t198315 = true := by
  decide +kernel
def t198314 : CertTree := (.conflictDup 2 4 7 9)
theorem t198314_ok : checkTreeNode 11 72 13 [2,1,10,6,8,0,7,12,4,5] [] [] t198314 = true := by
  decide +kernel
def t198313 : CertTree := (.conflictDup 0 4 5 7)
theorem t198313_ok : checkTreeNode 11 72 13 [2,1,10,6,8,12,7,0,4,5] [] [] t198313 = true := by
  decide +kernel
def t198312 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198312_ok : checkTreeNode 11 72 13 [2,1,10,6,8,0,7,0,4,5] [12] [] t198312 = true := by
  decide +kernel
def t198311 : CertTree := (.conflictDup 2 4 7 9)
theorem t198311_ok : checkTreeNode 11 72 13 [2,1,10,6,0,7,8,12,4,5] [] [] t198311 = true := by
  decide +kernel
def t198310 : CertTree := (.conflictDup 0 4 4 6)
theorem t198310_ok : checkTreeNode 11 72 13 [2,1,10,6,12,7,8,0,4,5] [] [] t198310 = true := by
  decide +kernel
def t198309 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t198309_ok : checkTreeNode 11 72 13 [2,1,10,6,0,7,8,0,4,5] [12] [] t198309 = true := by
  decide +kernel
def t170758 : CertTree := (.branch false t198353 [(2,t198354),(3,t198355)])
theorem t170758_ok : checkTreeNode 11 72 12 [2,1,0,0,6,8,10,7,4,5] [] [] t170758 = true := by
  dsimp only [t170758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198353_ok,t198354_ok,t198355_ok]
  decide +kernel
def t170757 : CertTree := (.branch false t198350 [(2,t198351),(5,t198352)])
theorem t170757_ok : checkTreeNode 11 72 12 [2,1,0,8,6,0,10,7,4,5] [] [] t170757 = true := by
  dsimp only [t170757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198350_ok,t198351_ok,t198352_ok]
  decide +kernel
def t170756 : CertTree := (.conflictDup 4 6 7 10)
theorem t170756_ok : checkTreeNode 11 72 12 [2,1,0,10,6,11,7,8,4,5] [] [] t170756 = true := by
  decide +kernel
def t170755 : CertTree := (.conflictDup 1 3 7 9)
theorem t170755_ok : checkTreeNode 11 72 12 [2,1,11,10,6,0,7,8,4,5] [] [] t170755 = true := by
  decide +kernel
def t170754 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170754_ok : checkTreeNode 11 72 12 [2,1,0,10,6,0,7,8,4,5] [11] [] t170754 = true := by
  decide +kernel
def t170753 : CertTree := (.conflictDup 5 7 7 9)
theorem t170753_ok : checkTreeNode 11 72 12 [2,1,0,10,6,8,7,11,4,5] [] [] t170753 = true := by
  decide +kernel
def t170752 : CertTree := (.conflictDup 2 4 4 7)
theorem t170752_ok : checkTreeNode 11 72 12 [2,1,11,10,6,8,7,0,4,5] [] [] t170752 = true := by
  decide +kernel
def t170751 : CertTree := (.branch false t198347 [(2,t198348),(7,t198349)])
theorem t170751_ok : checkTreeNode 11 72 12 [2,1,0,10,6,8,7,0,4,5] [11] [] t170751 = true := by
  dsimp only [t170751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198347_ok,t198348_ok,t198349_ok]
  decide +kernel
def t170750 : CertTree := (.branch false t198344 [(3,t198345),(7,t198346)])
theorem t170750_ok : checkTreeNode 11 72 12 [2,1,10,0,6,8,7,0,4,5] [] [] t170750 = true := by
  dsimp only [t170750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198344_ok,t198345_ok,t198346_ok]
  decide +kernel
def t170749 : CertTree := (.branch false t198342 [(2,t198343)])
theorem t170749_ok : checkTreeNode 11 72 12 [2,1,0,8,6,10,7,11,4,5] [] [] t170749 = true := by
  dsimp only [t170749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198342_ok,t198343_ok]
  decide +kernel
def t170748 : CertTree := (.conflictDup 0 3 3 5)
theorem t170748_ok : checkTreeNode 11 72 12 [2,1,11,8,6,10,7,0,4,5] [] [] t170748 = true := by
  decide +kernel
def t170747 : CertTree := (.dual 9 [(1,p 0x54a41c4a0c2c518828c2)] [])
theorem t170747_ok : checkTreeNode 11 72 12 [2,1,0,8,6,10,7,0,4,5] [11] [] t170747 = true := by
  decide +kernel
def t170746 : CertTree := (.branch false t198339 [(5,t198340),(7,t198341)])
theorem t170746_ok : checkTreeNode 11 72 12 [2,1,10,8,6,0,7,0,4,5] [] [] t170746 = true := by
  dsimp only [t170746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198339_ok,t198340_ok,t198341_ok]
  decide +kernel
def t170745 : CertTree := (.conflictDup 3 6 6 9)
theorem t170745_ok : checkTreeNode 11 72 12 [2,1,0,10,6,7,11,8,4,5] [] [] t170745 = true := by
  decide +kernel
def t170744 : CertTree := (.conflictDup 1 3 7 9)
theorem t170744_ok : checkTreeNode 11 72 12 [2,1,11,10,6,7,0,8,4,5] [] [] t170744 = true := by
  decide +kernel
def t170743 : CertTree := (.dual 10000 [(3333,p 0x41ce1c318818c2),(3334,p 0x39ce)] [])
theorem t170743_ok : checkTreeNode 11 72 12 [2,1,0,10,6,7,0,8,4,5] [11] [] t170743 = true := by
  decide +kernel
def t170742 : CertTree := (.branch false t198337 [(2,t198338)])
theorem t170742_ok : checkTreeNode 11 72 12 [2,1,0,11,6,7,8,10,4,5] [] [] t170742 = true := by
  dsimp only [t170742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198337_ok,t198338_ok]
  decide +kernel
def t170741 : CertTree := (.conflictDup 0 3 7 9)
theorem t170741_ok : checkTreeNode 11 72 12 [2,1,11,0,6,7,8,10,4,5] [] [] t170741 = true := by
  decide +kernel
def t170740 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170740_ok : checkTreeNode 11 72 12 [2,1,0,0,6,7,8,10,4,5] [11] [] t170740 = true := by
  decide +kernel
def t170739 : CertTree := (.conflictDup 5 7 7 9)
theorem t170739_ok : checkTreeNode 11 72 12 [2,1,0,10,6,7,8,11,4,5] [] [] t170739 = true := by
  decide +kernel
def t170738 : CertTree := (.conflictDup 2 4 4 7)
theorem t170738_ok : checkTreeNode 11 72 12 [2,1,11,10,6,7,8,0,4,5] [] [] t170738 = true := by
  decide +kernel
def t170737 : CertTree := (.dual 10000 [(1667,p 0x2a420e1c318818c2),(1666,p 0x4a101c318818c2)] [])
theorem t170737_ok : checkTreeNode 11 72 12 [2,1,0,10,6,7,8,0,4,5] [11] [] t170737 = true := by
  decide +kernel
def t170736 : CertTree := (.conflictDup 3 6 6 8)
theorem t170736_ok : checkTreeNode 11 72 12 [2,1,0,8,6,7,10,11,4,5] [] [] t170736 = true := by
  decide +kernel
def t170735 : CertTree := (.conflictDup 0 3 3 5)
theorem t170735_ok : checkTreeNode 11 72 12 [2,1,11,8,6,7,10,0,4,5] [] [] t170735 = true := by
  decide +kernel
def t170734 : CertTree := (.branch false t198334 [(2,t198335),(7,t198336)])
theorem t170734_ok : checkTreeNode 11 72 12 [2,1,0,8,6,7,10,0,4,5] [11] [] t170734 = true := by
  dsimp only [t170734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198334_ok,t198335_ok,t198336_ok]
  decide +kernel
def t170733 : CertTree := (.conflictDup 4 6 7 10)
theorem t170733_ok : checkTreeNode 11 72 12 [2,1,0,7,6,11,10,8,4,5] [] [] t170733 = true := by
  decide +kernel
def t170732 : CertTree := (.conflictDup 1 3 7 9)
theorem t170732_ok : checkTreeNode 11 72 12 [2,1,11,7,6,0,10,8,4,5] [] [] t170732 = true := by
  decide +kernel
def t170731 : CertTree := (.dual 9999 [(3333,p 0x318c1c318818c2),(3334,p 0x318c)] [])
theorem t170731_ok : checkTreeNode 11 72 12 [2,1,0,7,6,0,10,8,4,5] [11] [] t170731 = true := by
  decide +kernel
def t170730 : CertTree := (.conflictDup 3 6 6 9)
theorem t170730_ok : checkTreeNode 11 72 12 [2,1,0,7,6,10,11,8,4,5] [] [] t170730 = true := by
  decide +kernel
def t170729 : CertTree := (.conflictDup 1 3 7 9)
theorem t170729_ok : checkTreeNode 11 72 12 [2,1,11,7,6,10,0,8,4,5] [] [] t170729 = true := by
  decide +kernel
def t170728 : CertTree := (.dual 10000 [(3333,p 0x41ce1c318818c2),(3334,p 0x39ce)] [])
theorem t170728_ok : checkTreeNode 11 72 12 [2,1,0,7,6,10,0,8,4,5] [11] [] t170728 = true := by
  decide +kernel
def t170727 : CertTree := (.conflictDup 5 7 7 10)
theorem t170727_ok : checkTreeNode 11 72 12 [2,1,0,7,6,11,8,10,4,5] [] [] t170727 = true := by
  decide +kernel
def t170726 : CertTree := (.conflictDup 1 4 7 10)
theorem t170726_ok : checkTreeNode 11 72 12 [2,1,11,7,6,0,8,10,4,5] [] [] t170726 = true := by
  decide +kernel
def t170725 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t170725_ok : checkTreeNode 11 72 12 [2,1,0,7,6,0,8,10,4,5] [11] [] t170725 = true := by
  decide +kernel
def t170724 : CertTree := (.conflictDup 3 6 6 9)
theorem t170724_ok : checkTreeNode 11 72 12 [2,1,0,7,6,10,8,11,4,5] [] [] t170724 = true := by
  decide +kernel
def t170723 : CertTree := (.conflictDup 2 4 5 7)
theorem t170723_ok : checkTreeNode 11 72 12 [2,1,11,7,6,10,8,0,4,5] [] [] t170723 = true := by
  decide +kernel
def t170722 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2)] [])
theorem t170722_ok : checkTreeNode 11 72 12 [2,1,0,7,6,10,8,0,4,5] [11] [] t170722 = true := by
  decide +kernel
def t170721 : CertTree := (.conflictDup 3 6 6 8)
theorem t170721_ok : checkTreeNode 11 72 12 [2,1,0,7,6,8,10,11,4,5] [] [] t170721 = true := by
  decide +kernel
def t170720 : CertTree := (.conflictDup 2 4 5 7)
theorem t170720_ok : checkTreeNode 11 72 12 [2,1,11,7,6,8,10,0,4,5] [] [] t170720 = true := by
  decide +kernel
def t170719 : CertTree := (.branch false t198331 [(2,t198332),(7,t198333)])
theorem t170719_ok : checkTreeNode 11 72 12 [2,1,0,7,6,8,10,0,4,5] [11] [] t170719 = true := by
  dsimp only [t170719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198331_ok,t198332_ok,t198333_ok]
  decide +kernel
def t170718 : CertTree := (.branch false t198328 [(2,t198329),(4,t198330)])
theorem t170718_ok : checkTreeNode 11 72 12 [2,1,0,6,0,10,8,7,4,5] [] [] t170718 = true := by
  dsimp only [t170718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198328_ok,t198329_ok,t198330_ok]
  decide +kernel
def t170717 : CertTree := (.branch false t198325 [(2,t198326),(4,t198327)])
theorem t170717_ok : checkTreeNode 11 72 12 [2,1,0,6,0,8,10,7,4,5] [] [] t170717 = true := by
  dsimp only [t170717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198325_ok,t198326_ok,t198327_ok]
  decide +kernel
def t170716 : CertTree := (.branch false t198322 [(2,t198323),(5,t198324)])
theorem t170716_ok : checkTreeNode 11 72 12 [2,1,0,6,8,0,10,7,4,5] [] [] t170716 = true := by
  dsimp only [t170716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198322_ok,t198323_ok,t198324_ok]
  decide +kernel
def t170715 : CertTree := (.branch false t198319 [(2,t198320),(6,t198321)])
theorem t170715_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,0,7,4,5] [] [] t170715 = true := by
  dsimp only [t170715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198319_ok,t198320_ok,t198321_ok]
  decide +kernel
def t170714 : CertTree := (.advance 7 9 t198318)
theorem t170714_ok : checkTreeNode 11 72 12 [2,1,0,6,10,11,7,8,4,5] [] [] t170714 = true := by
  dsimp only [t170714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198318_ok]
  decide +kernel
def t170713 : CertTree := (.conflictDup 2 4 7 10)
theorem t170713_ok : checkTreeNode 11 72 12 [2,1,11,6,10,0,7,8,4,5] [] [] t170713 = true := by
  decide +kernel
def t170712 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170712_ok : checkTreeNode 11 72 12 [2,1,0,6,10,0,7,8,4,5] [11] [] t170712 = true := by
  decide +kernel
def t170711 : CertTree := (.conflictDup 4 6 7 10)
theorem t170711_ok : checkTreeNode 11 72 12 [2,1,0,6,11,8,7,10,4,5] [] [] t170711 = true := by
  decide +kernel
def t170710 : CertTree := (.conflictDup 0 3 7 9)
theorem t170710_ok : checkTreeNode 11 72 12 [2,1,11,6,0,8,7,10,4,5] [] [] t170710 = true := by
  decide +kernel
def t170709 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170709_ok : checkTreeNode 11 72 12 [2,1,0,6,0,8,7,10,4,5] [11] [] t170709 = true := by
  decide +kernel
def t170708 : CertTree := (.conflictDup 5 7 7 9)
theorem t170708_ok : checkTreeNode 11 72 12 [2,1,0,6,10,8,7,11,4,5] [] [] t170708 = true := by
  decide +kernel
def t170707 : CertTree := (.conflictDup 1 4 4 6)
theorem t170707_ok : checkTreeNode 11 72 12 [2,1,11,6,10,8,7,0,4,5] [] [] t170707 = true := by
  decide +kernel
def t170706 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t170706_ok : checkTreeNode 11 72 12 [2,1,0,6,10,8,7,0,4,5] [11] [] t170706 = true := by
  decide +kernel
def t170705 : CertTree := (.branch false t198315 [(4,t198316),(7,t198317)])
theorem t170705_ok : checkTreeNode 11 72 12 [2,1,10,6,0,8,7,0,4,5] [] [] t170705 = true := by
  dsimp only [t170705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198315_ok,t198316_ok,t198317_ok]
  decide +kernel
def t170704 : CertTree := (.conflictDup 4 6 6 8)
theorem t170704_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,7,11,4,5] [] [] t170704 = true := by
  decide +kernel
def t170703 : CertTree := (.conflictDup 2 4 5 7)
theorem t170703_ok : checkTreeNode 11 72 12 [2,1,11,6,8,10,7,0,4,5] [] [] t170703 = true := by
  decide +kernel
def t170702 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t170702_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,7,0,4,5] [11] [] t170702 = true := by
  decide +kernel
def t170701 : CertTree := (.branch false t198312 [(5,t198313),(7,t198314)])
theorem t170701_ok : checkTreeNode 11 72 12 [2,1,10,6,8,0,7,0,4,5] [] [] t170701 = true := by
  dsimp only [t170701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198312_ok,t198313_ok,t198314_ok]
  decide +kernel
def t170700 : CertTree := (.conflictDup 4 6 6 8)
theorem t170700_ok : checkTreeNode 11 72 12 [2,1,0,6,11,7,8,10,4,5] [] [] t170700 = true := by
  decide +kernel
def t170699 : CertTree := (.conflictDup 0 3 7 9)
theorem t170699_ok : checkTreeNode 11 72 12 [2,1,11,6,0,7,8,10,4,5] [] [] t170699 = true := by
  decide +kernel
def t170698 : CertTree := (.dual 6 [(1,p 0x1a294824418820c2)] [])
theorem t170698_ok : checkTreeNode 11 72 12 [2,1,0,6,0,7,8,10,4,5] [11] [] t170698 = true := by
  decide +kernel
def t170697 : CertTree := (.conflictDup 5 7 7 9)
theorem t170697_ok : checkTreeNode 11 72 12 [2,1,0,6,10,7,8,11,4,5] [] [] t170697 = true := by
  decide +kernel
def t170696 : CertTree := (.conflictDup 2 4 4 6)
theorem t170696_ok : checkTreeNode 11 72 12 [2,1,11,6,10,7,8,0,4,5] [] [] t170696 = true := by
  decide +kernel
def t170695 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t170695_ok : checkTreeNode 11 72 12 [2,1,0,6,10,7,8,0,4,5] [11] [] t170695 = true := by
  decide +kernel
def t170694 : CertTree := (.branch false t198309 [(4,t198310),(7,t198311)])
theorem t170694_ok : checkTreeNode 11 72 12 [2,1,10,6,0,7,8,0,4,5] [] [] t170694 = true := by
  dsimp only [t170694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198309_ok,t198310_ok,t198311_ok]
  decide +kernel
def t170693 : CertTree := (.conflictDup 4 6 7 9)
theorem t170693_ok : checkTreeNode 11 72 12 [2,1,0,6,8,7,10,11,4,5] [] [] t170693 = true := by
  decide +kernel
def t170692 : CertTree := (.conflictDup 2 4 5 7)
theorem t170692_ok : checkTreeNode 11 72 12 [2,1,11,6,8,7,10,0,4,5] [] [] t170692 = true := by
  decide +kernel
def t170691 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t170691_ok : checkTreeNode 11 72 12 [2,1,0,6,8,7,10,0,4,5] [11] [] t170691 = true := by
  decide +kernel
def t170690 : CertTree := (.conflictDup 4 6 6 8)
theorem t170690_ok : checkTreeNode 11 72 12 [2,1,0,6,7,11,10,8,4,5] [] [] t170690 = true := by
  decide +kernel
def t170689 : CertTree := (.conflictDup 2 4 7 10)
theorem t170689_ok : checkTreeNode 11 72 12 [2,1,11,6,7,0,10,8,4,5] [] [] t170689 = true := by
  decide +kernel
def t170688 : CertTree := (.dual 9999 [(3333,p 0x318c1c318818c2),(3334,p 0x318c)] [])
theorem t170688_ok : checkTreeNode 11 72 12 [2,1,0,6,7,0,10,8,4,5] [11] [] t170688 = true := by
  decide +kernel
def t170687 : CertTree := (.conflictDup 5 7 7 10)
theorem t170687_ok : checkTreeNode 11 72 12 [2,1,0,6,7,11,8,10,4,5] [] [] t170687 = true := by
  decide +kernel
def t170686 : CertTree := (.conflictDup 0 3 7 9)
theorem t170686_ok : checkTreeNode 11 72 12 [2,1,11,6,7,0,8,10,4,5] [] [] t170686 = true := by
  decide +kernel
def t170685 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t170685_ok : checkTreeNode 11 72 12 [2,1,0,6,7,0,8,10,4,5] [11] [] t170685 = true := by
  decide +kernel
def t170684 : CertTree := (.conflictDup 3 6 6 9)
theorem t170684_ok : checkTreeNode 11 72 12 [2,1,0,6,7,10,8,11,4,5] [] [] t170684 = true := by
  decide +kernel
def t170683 : CertTree := (.conflictDup 1 4 5 7)
theorem t170683_ok : checkTreeNode 11 72 12 [2,1,11,6,7,10,8,0,4,5] [] [] t170683 = true := by
  decide +kernel
def t170682 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t170682_ok : checkTreeNode 11 72 12 [2,1,0,6,7,10,8,0,4,5] [11] [] t170682 = true := by
  decide +kernel
def t170681 : CertTree := (.conflictDup 5 7 7 10)
theorem t170681_ok : checkTreeNode 11 72 12 [2,1,0,6,7,8,11,10,4,5] [] [] t170681 = true := by
  decide +kernel
def t170680 : CertTree := (.conflictDup 0 3 7 9)
theorem t170680_ok : checkTreeNode 11 72 12 [2,1,11,6,7,8,0,10,4,5] [] [] t170680 = true := by
  decide +kernel
def t170679 : CertTree := (.dual 6 [(1,p 0x2239cc24418820c2)] [])
theorem t170679_ok : checkTreeNode 11 72 12 [2,1,0,6,7,8,0,10,4,5] [11] [] t170679 = true := by
  decide +kernel
def t170678 : CertTree := (.conflictDup 4 6 7 9)
theorem t170678_ok : checkTreeNode 11 72 12 [2,1,0,6,7,8,10,11,4,5] [] [] t170678 = true := by
  decide +kernel
def t170677 : CertTree := (.conflictDup 1 4 5 7)
theorem t170677_ok : checkTreeNode 11 72 12 [2,1,11,6,7,8,10,0,4,5] [] [] t170677 = true := by
  decide +kernel
def t170676 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t170676_ok : checkTreeNode 11 72 12 [2,1,0,6,7,8,10,0,4,5] [11] [] t170676 = true := by
  decide +kernel
def t134793 : CertTree := (.conflictDup 4 6 7 10)
theorem t134793_ok : checkTreeNode 11 72 11 [2,1,0,0,6,10,8,7,4,5] [] [] t134793 = true := by
  decide +kernel
def t134792 : CertTree := (.conflictDup 3 5 7 10)
theorem t134792_ok : checkTreeNode 11 72 11 [2,1,0,10,6,0,8,7,4,5] [] [] t134792 = true := by
  decide +kernel
def t134791 : CertTree := (.conflictDup 1 3 7 9)
theorem t134791_ok : checkTreeNode 11 72 11 [2,1,10,0,6,0,8,7,4,5] [] [] t134791 = true := by
  decide +kernel
def t134790 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134790_ok : checkTreeNode 11 72 11 [2,1,0,0,6,0,8,7,4,5] [10] [] t134790 = true := by
  decide +kernel
def t134789 : CertTree := (.advance 7 9 t170758)
theorem t134789_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,10,7,4,5] [] [] t134789 = true := by
  dsimp only [t134789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170758_ok]
  decide +kernel
def t134788 : CertTree := (.conflictDup 3 5 7 10)
theorem t134788_ok : checkTreeNode 11 72 11 [2,1,0,10,6,8,0,7,4,5] [] [] t134788 = true := by
  decide +kernel
def t134787 : CertTree := (.conflictDup 1 3 7 9)
theorem t134787_ok : checkTreeNode 11 72 11 [2,1,10,0,6,8,0,7,4,5] [] [] t134787 = true := by
  decide +kernel
def t134786 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t134786_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,0,7,4,5] [10] [] t134786 = true := by
  decide +kernel
def t134785 : CertTree := (.advance 7 9 t170757)
theorem t134785_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,10,7,4,5] [] [] t134785 = true := by
  dsimp only [t134785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170757_ok]
  decide +kernel
def t134784 : CertTree := (.conflictDup 4 6 7 10)
theorem t134784_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,0,7,4,5] [] [] t134784 = true := by
  decide +kernel
def t134783 : CertTree := (.conflictDup 1 3 7 9)
theorem t134783_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,0,7,4,5] [] [] t134783 = true := by
  decide +kernel
def t134782 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t134782_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,0,7,4,5] [10] [] t134782 = true := by
  decide +kernel
def t134781 : CertTree := (.conflictDup 5 7 7 10)
theorem t134781_ok : checkTreeNode 11 72 11 [2,1,0,0,6,10,7,8,4,5] [] [] t134781 = true := by
  decide +kernel
def t134780 : CertTree := (.branch false t170754 [(2,t170755),(5,t170756)])
theorem t134780_ok : checkTreeNode 11 72 11 [2,1,0,10,6,0,7,8,4,5] [] [] t134780 = true := by
  dsimp only [t134780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170754_ok,t170755_ok,t170756_ok]
  decide +kernel
def t134779 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t134779_ok : checkTreeNode 11 72 11 [2,1,10,0,6,0,7,8,4,5] [] [] t134779 = true := by
  decide +kernel
def t134778 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134778_ok : checkTreeNode 11 72 11 [2,1,0,0,6,0,7,8,4,5] [10] [] t134778 = true := by
  decide +kernel
def t134777 : CertTree := (.conflictDup 4 6 7 9)
theorem t134777_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,7,10,4,5] [] [] t134777 = true := by
  decide +kernel
def t134776 : CertTree := (.branch false t170751 [(2,t170752),(7,t170753)])
theorem t134776_ok : checkTreeNode 11 72 11 [2,1,0,10,6,8,7,0,4,5] [] [] t134776 = true := by
  dsimp only [t134776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170751_ok,t170752_ok,t170753_ok]
  decide +kernel
def t134775 : CertTree := (.advance 1 3 t170750)
theorem t134775_ok : checkTreeNode 11 72 11 [2,1,10,0,6,8,7,0,4,5] [] [] t134775 = true := by
  dsimp only [t134775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170750_ok]
  decide +kernel
def t134774 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t134774_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,7,0,4,5] [10] [] t134774 = true := by
  decide +kernel
def t134773 : CertTree := (.conflictDup 3 5 7 9)
theorem t134773_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,7,10,4,5] [] [] t134773 = true := by
  decide +kernel
def t134772 : CertTree := (.branch false t170747 [(2,t170748),(7,t170749)])
theorem t134772_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,7,0,4,5] [] [] t134772 = true := by
  dsimp only [t134772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170747_ok,t170748_ok,t170749_ok]
  decide +kernel
def t134771 : CertTree := (.advance 1 3 t170746)
theorem t134771_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,7,0,4,5] [] [] t134771 = true := by
  dsimp only [t134771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170746_ok]
  decide +kernel
def t134770 : CertTree := (.dual 13 [(1,p 0x2a520e4c731439882c518828c2),(1,p 0x2a4a0e3c7314318824318818c2)] [])
theorem t134770_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,7,0,4,5] [10] [] t134770 = true := by
  decide +kernel
def t134769 : CertTree := (.conflictDup 5 7 7 10)
theorem t134769_ok : checkTreeNode 11 72 11 [2,1,0,0,6,7,10,8,4,5] [] [] t134769 = true := by
  decide +kernel
def t134768 : CertTree := (.branch false t170743 [(2,t170744),(6,t170745)])
theorem t134768_ok : checkTreeNode 11 72 11 [2,1,0,10,6,7,0,8,4,5] [] [] t134768 = true := by
  dsimp only [t134768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170743_ok,t170744_ok,t170745_ok]
  decide +kernel
def t134767 : CertTree := (.conflictDup 0 3 4 6)
theorem t134767_ok : checkTreeNode 11 72 11 [2,1,10,0,6,7,0,8,4,5] [] [] t134767 = true := by
  decide +kernel
def t134766 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t134766_ok : checkTreeNode 11 72 11 [2,1,0,0,6,7,0,8,4,5] [10] [] t134766 = true := by
  decide +kernel
def t134765 : CertTree := (.branch false t170740 [(2,t170741),(3,t170742)])
theorem t134765_ok : checkTreeNode 11 72 11 [2,1,0,0,6,7,8,10,4,5] [] [] t134765 = true := by
  dsimp only [t134765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170740_ok,t170741_ok,t170742_ok]
  decide +kernel
def t134764 : CertTree := (.branch false t170737 [(2,t170738),(7,t170739)])
theorem t134764_ok : checkTreeNode 11 72 11 [2,1,0,10,6,7,8,0,4,5] [] [] t134764 = true := by
  dsimp only [t134764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170737_ok,t170738_ok,t170739_ok]
  decide +kernel
def t134763 : CertTree := (.conflictDup 0 3 4 6)
theorem t134763_ok : checkTreeNode 11 72 11 [2,1,10,0,6,7,8,0,4,5] [] [] t134763 = true := by
  decide +kernel
def t134762 : CertTree := (.dual 3 [(1,p 0x14840b1c318818c2)] [])
theorem t134762_ok : checkTreeNode 11 72 11 [2,1,0,0,6,7,8,0,4,5] [10] [] t134762 = true := by
  decide +kernel
def t134761 : CertTree := (.conflictDup 3 5 7 9)
theorem t134761_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,0,10,4,5] [] [] t134761 = true := by
  decide +kernel
def t134760 : CertTree := (.branch false t170734 [(2,t170735),(7,t170736)])
theorem t134760_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,10,0,4,5] [] [] t134760 = true := by
  dsimp only [t134760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170734_ok,t170735_ok,t170736_ok]
  decide +kernel
def t134759 : CertTree := (.conflictDup 0 3 4 6)
theorem t134759_ok : checkTreeNode 11 72 11 [2,1,10,8,6,7,0,0,4,5] [] [] t134759 = true := by
  decide +kernel
def t134758 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t134758_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,0,0,4,5] [10] [] t134758 = true := by
  decide +kernel
def t134757 : CertTree := (.branch false t170731 [(2,t170732),(5,t170733)])
theorem t134757_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,10,8,4,5] [] [] t134757 = true := by
  dsimp only [t134757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170731_ok,t170732_ok,t170733_ok]
  decide +kernel
def t134756 : CertTree := (.branch false t170728 [(2,t170729),(6,t170730)])
theorem t134756_ok : checkTreeNode 11 72 11 [2,1,0,7,6,10,0,8,4,5] [] [] t134756 = true := by
  dsimp only [t134756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170728_ok,t170729_ok,t170730_ok]
  decide +kernel
def t134755 : CertTree := (.conflictDup 2 4 7 10)
theorem t134755_ok : checkTreeNode 11 72 11 [2,1,10,7,6,0,0,8,4,5] [] [] t134755 = true := by
  decide +kernel
def t134754 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t134754_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,0,8,4,5] [10] [] t134754 = true := by
  decide +kernel
def t134753 : CertTree := (.branch false t170725 [(2,t170726),(5,t170727)])
theorem t134753_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,8,10,4,5] [] [] t134753 = true := by
  dsimp only [t134753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170725_ok,t170726_ok,t170727_ok]
  decide +kernel
def t134752 : CertTree := (.branch false t170722 [(2,t170723),(7,t170724)])
theorem t134752_ok : checkTreeNode 11 72 11 [2,1,0,7,6,10,8,0,4,5] [] [] t134752 = true := by
  dsimp only [t134752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170722_ok,t170723_ok,t170724_ok]
  decide +kernel
def t134751 : CertTree := (.conflictDup 0 3 3 5)
theorem t134751_ok : checkTreeNode 11 72 11 [2,1,10,7,6,0,8,0,4,5] [] [] t134751 = true := by
  decide +kernel
def t134750 : CertTree := (.dual 13 [(1,p 0x2a520e4c731439882c518828c2),(1,p 0x2a4a0e3c7314318824318818c2)] [])
theorem t134750_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,8,0,4,5] [10] [] t134750 = true := by
  decide +kernel
def t134749 : CertTree := (.conflictDup 4 6 7 9)
theorem t134749_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,0,10,4,5] [] [] t134749 = true := by
  decide +kernel
def t134748 : CertTree := (.branch false t170719 [(2,t170720),(7,t170721)])
theorem t134748_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,10,0,4,5] [] [] t134748 = true := by
  dsimp only [t134748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170719_ok,t170720_ok,t170721_ok]
  decide +kernel
def t134747 : CertTree := (.conflictDup 0 3 3 5)
theorem t134747_ok : checkTreeNode 11 72 11 [2,1,10,7,6,8,0,0,4,5] [] [] t134747 = true := by
  decide +kernel
def t134746 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t134746_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,0,0,4,5] [10] [] t134746 = true := by
  decide +kernel
def t134745 : CertTree := (.advance 7 9 t170718)
theorem t134745_ok : checkTreeNode 11 72 11 [2,1,0,6,0,10,8,7,4,5] [] [] t134745 = true := by
  dsimp only [t134745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170718_ok]
  decide +kernel
def t134744 : CertTree := (.conflictDup 3 5 7 10)
theorem t134744_ok : checkTreeNode 11 72 11 [2,1,0,6,10,0,8,7,4,5] [] [] t134744 = true := by
  decide +kernel
def t134743 : CertTree := (.conflictDup 2 4 7 10)
theorem t134743_ok : checkTreeNode 11 72 11 [2,1,10,6,0,0,8,7,4,5] [] [] t134743 = true := by
  decide +kernel
def t134742 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134742_ok : checkTreeNode 11 72 11 [2,1,0,6,0,0,8,7,4,5] [10] [] t134742 = true := by
  decide +kernel
def t134741 : CertTree := (.advance 7 9 t170717)
theorem t134741_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,10,7,4,5] [] [] t134741 = true := by
  dsimp only [t134741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170717_ok]
  decide +kernel
def t134740 : CertTree := (.conflictDup 3 5 7 10)
theorem t134740_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,0,7,4,5] [] [] t134740 = true := by
  decide +kernel
def t134739 : CertTree := (.conflictDup 2 4 7 10)
theorem t134739_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,0,7,4,5] [] [] t134739 = true := by
  decide +kernel
def t134738 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t134738_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,0,7,4,5] [10] [] t134738 = true := by
  decide +kernel
def t134737 : CertTree := (.advance 7 9 t170716)
theorem t134737_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,10,7,4,5] [] [] t134737 = true := by
  dsimp only [t134737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170716_ok]
  decide +kernel
def t134736 : CertTree := (.advance 7 9 t170715)
theorem t134736_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,0,7,4,5] [] [] t134736 = true := by
  dsimp only [t134736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170715_ok]
  decide +kernel
def t134735 : CertTree := (.conflictDup 2 4 7 10)
theorem t134735_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,0,7,4,5] [] [] t134735 = true := by
  decide +kernel
def t134734 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t134734_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,0,7,4,5] [10] [] t134734 = true := by
  decide +kernel
def t134733 : CertTree := (.conflictDup 5 7 7 10)
theorem t134733_ok : checkTreeNode 11 72 11 [2,1,0,6,0,10,7,8,4,5] [] [] t134733 = true := by
  decide +kernel
def t134732 : CertTree := (.branch false t170712 [(2,t170713),(5,t170714)])
theorem t134732_ok : checkTreeNode 11 72 11 [2,1,0,6,10,0,7,8,4,5] [] [] t134732 = true := by
  dsimp only [t134732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170712_ok,t170713_ok,t170714_ok]
  decide +kernel
def t134731 : CertTree := (.conflictDup 1 4 7 10)
theorem t134731_ok : checkTreeNode 11 72 11 [2,1,10,6,0,0,7,8,4,5] [] [] t134731 = true := by
  decide +kernel
def t134730 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134730_ok : checkTreeNode 11 72 11 [2,1,0,6,0,0,7,8,4,5] [10] [] t134730 = true := by
  decide +kernel
def t134729 : CertTree := (.branch false t170709 [(2,t170710),(4,t170711)])
theorem t134729_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,7,10,4,5] [] [] t134729 = true := by
  dsimp only [t134729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170709_ok,t170710_ok,t170711_ok]
  decide +kernel
def t134728 : CertTree := (.branch false t170706 [(2,t170707),(7,t170708)])
theorem t134728_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,7,0,4,5] [] [] t134728 = true := by
  dsimp only [t134728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170706_ok,t170707_ok,t170708_ok]
  decide +kernel
def t134727 : CertTree := (.advance 1 3 t170705)
theorem t134727_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,7,0,4,5] [] [] t134727 = true := by
  dsimp only [t134727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170705_ok]
  decide +kernel
def t134726 : CertTree := (.dual 6 [(1,p 0x1525071a314824418820c2)] [])
theorem t134726_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,7,0,4,5] [10] [] t134726 = true := by
  decide +kernel
def t134725 : CertTree := (.conflictDup 3 5 7 9)
theorem t134725_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,7,10,4,5] [] [] t134725 = true := by
  decide +kernel
def t134724 : CertTree := (.branch false t170702 [(2,t170703),(7,t170704)])
theorem t134724_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,7,0,4,5] [] [] t134724 = true := by
  dsimp only [t134724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170702_ok,t170703_ok,t170704_ok]
  decide +kernel
def t134723 : CertTree := (.advance 1 3 t170701)
theorem t134723_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,7,0,4,5] [] [] t134723 = true := by
  dsimp only [t134723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170701_ok]
  decide +kernel
def t134722 : CertTree := (.dual 10003 [(714,p 0x2a520e4c731439882c418820c2),(715,p 0x2a520e3c731439882c418820c2)] [])
theorem t134722_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,7,0,4,5] [10] [] t134722 = true := by
  decide +kernel
def t134721 : CertTree := (.conflictDup 5 7 7 10)
theorem t134721_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,10,8,4,5] [] [] t134721 = true := by
  decide +kernel
def t134720 : CertTree := (.conflictDup 4 6 7 10)
theorem t134720_ok : checkTreeNode 11 72 11 [2,1,0,6,10,7,0,8,4,5] [] [] t134720 = true := by
  decide +kernel
def t134719 : CertTree := (.conflictDup 1 4 7 10)
theorem t134719_ok : checkTreeNode 11 72 11 [2,1,10,6,0,7,0,8,4,5] [] [] t134719 = true := by
  decide +kernel
def t134718 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t134718_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,0,8,4,5] [10] [] t134718 = true := by
  decide +kernel
def t134717 : CertTree := (.branch false t170698 [(2,t170699),(4,t170700)])
theorem t134717_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,8,10,4,5] [] [] t134717 = true := by
  dsimp only [t134717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170698_ok,t170699_ok,t170700_ok]
  decide +kernel
def t134716 : CertTree := (.branch false t170695 [(2,t170696),(7,t170697)])
theorem t134716_ok : checkTreeNode 11 72 11 [2,1,0,6,10,7,8,0,4,5] [] [] t134716 = true := by
  dsimp only [t134716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170695_ok,t170696_ok,t170697_ok]
  decide +kernel
def t134715 : CertTree := (.advance 1 3 t170694)
theorem t134715_ok : checkTreeNode 11 72 11 [2,1,10,6,0,7,8,0,4,5] [] [] t134715 = true := by
  dsimp only [t134715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170694_ok]
  decide +kernel
def t134714 : CertTree := (.dual 6 [(1,p 0x1525071a314824418820c2)] [])
theorem t134714_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,8,0,4,5] [10] [] t134714 = true := by
  decide +kernel
def t134713 : CertTree := (.conflictDup 3 5 7 9)
theorem t134713_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,0,10,4,5] [] [] t134713 = true := by
  decide +kernel
def t134712 : CertTree := (.branch false t170691 [(2,t170692),(7,t170693)])
theorem t134712_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,10,0,4,5] [] [] t134712 = true := by
  dsimp only [t134712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170691_ok,t170692_ok,t170693_ok]
  decide +kernel
def t134711 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc),(3334,p 0x39ce)] [])
theorem t134711_ok : checkTreeNode 11 72 11 [2,1,10,6,8,7,0,0,4,5] [] [] t134711 = true := by
  decide +kernel
def t134710 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t134710_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,0,0,4,5] [10] [] t134710 = true := by
  decide +kernel
def t134709 : CertTree := (.branch false t170688 [(2,t170689),(5,t170690)])
theorem t134709_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,10,8,4,5] [] [] t134709 = true := by
  dsimp only [t134709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170688_ok,t170689_ok,t170690_ok]
  decide +kernel
def t134708 : CertTree := (.conflictDup 4 6 7 10)
theorem t134708_ok : checkTreeNode 11 72 11 [2,1,0,6,7,10,0,8,4,5] [] [] t134708 = true := by
  decide +kernel
def t134707 : CertTree := (.conflictDup 1 4 7 10)
theorem t134707_ok : checkTreeNode 11 72 11 [2,1,10,6,7,0,0,8,4,5] [] [] t134707 = true := by
  decide +kernel
def t134706 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t134706_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,0,8,4,5] [10] [] t134706 = true := by
  decide +kernel
def t134705 : CertTree := (.branch false t170685 [(2,t170686),(5,t170687)])
theorem t134705_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,8,10,4,5] [] [] t134705 = true := by
  dsimp only [t134705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170685_ok,t170686_ok,t170687_ok]
  decide +kernel
def t134704 : CertTree := (.branch false t170682 [(2,t170683),(7,t170684)])
theorem t134704_ok : checkTreeNode 11 72 11 [2,1,0,6,7,10,8,0,4,5] [] [] t134704 = true := by
  dsimp only [t134704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170682_ok,t170683_ok,t170684_ok]
  decide +kernel
def t134703 : CertTree := (.conflictDup 0 3 3 5)
theorem t134703_ok : checkTreeNode 11 72 11 [2,1,10,6,7,0,8,0,4,5] [] [] t134703 = true := by
  decide +kernel
def t134702 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e3c6314318824418820c2),(1666,p 0x8420318c)] [])
theorem t134702_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,8,0,4,5] [10] [] t134702 = true := by
  decide +kernel
def t134701 : CertTree := (.branch false t170679 [(2,t170680),(6,t170681)])
theorem t134701_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,0,10,4,5] [] [] t134701 = true := by
  dsimp only [t134701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170679_ok,t170680_ok,t170681_ok]
  decide +kernel
def t134700 : CertTree := (.branch false t170676 [(2,t170677),(7,t170678)])
theorem t134700_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,10,0,4,5] [] [] t134700 = true := by
  dsimp only [t134700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170676_ok,t170677_ok,t170678_ok]
  decide +kernel
def t134699 : CertTree := (.conflictDup 0 3 3 5)
theorem t134699_ok : checkTreeNode 11 72 11 [2,1,10,6,7,8,0,0,4,5] [] [] t134699 = true := by
  decide +kernel
def t134698 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t134698_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,0,0,4,5] [10] [] t134698 = true := by
  decide +kernel
def t95812 : CertTree := (.branch false t134790 [(2,t134791),(3,t134792),(5,t134793)])
theorem t95812_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,8,7,4,5] [] [] t95812 = true := by
  dsimp only [t95812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134790_ok,t134791_ok,t134792_ok,t134793_ok]
  decide +kernel
def t95811 : CertTree := (.branch false t134786 [(2,t134787),(3,t134788),(6,t134789)])
theorem t95811_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,0,7,4,5] [] [] t95811 = true := by
  dsimp only [t95811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134786_ok,t134787_ok,t134788_ok,t134789_ok]
  decide +kernel
def t95810 : CertTree := (.branch false t134782 [(2,t134783),(5,t134784),(6,t134785)])
theorem t95810_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,0,7,4,5] [] [] t95810 = true := by
  dsimp only [t95810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134782_ok,t134783_ok,t134784_ok,t134785_ok]
  decide +kernel
def t95809 : CertTree := (.branch false t134778 [(2,t134779),(3,t134780),(5,t134781)])
theorem t95809_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,7,8,4,5] [] [] t95809 = true := by
  dsimp only [t95809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134778_ok,t134779_ok,t134780_ok,t134781_ok]
  decide +kernel
def t95808 : CertTree := (.branch false t134774 [(2,t134775),(3,t134776),(7,t134777)])
theorem t95808_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,7,0,4,5] [] [] t95808 = true := by
  dsimp only [t95808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134774_ok,t134775_ok,t134776_ok,t134777_ok]
  decide +kernel
def t95807 : CertTree := (.branch false t134770 [(2,t134771),(5,t134772),(7,t134773)])
theorem t95807_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,7,0,4,5] [] [] t95807 = true := by
  dsimp only [t95807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134770_ok,t134771_ok,t134772_ok,t134773_ok]
  decide +kernel
def t95806 : CertTree := (.branch false t134766 [(2,t134767),(3,t134768),(6,t134769)])
theorem t95806_ok : checkTreeNode 11 72 10 [2,1,0,0,6,7,0,8,4,5] [] [] t95806 = true := by
  dsimp only [t95806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134766_ok,t134767_ok,t134768_ok,t134769_ok]
  decide +kernel
def t95805 : CertTree := (.branch false t134762 [(2,t134763),(3,t134764),(7,t134765)])
theorem t95805_ok : checkTreeNode 11 72 10 [2,1,0,0,6,7,8,0,4,5] [] [] t95805 = true := by
  dsimp only [t95805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134762_ok,t134763_ok,t134764_ok,t134765_ok]
  decide +kernel
def t95804 : CertTree := (.branch false t134758 [(2,t134759),(6,t134760),(7,t134761)])
theorem t95804_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,0,0,4,5] [] [] t95804 = true := by
  dsimp only [t95804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134758_ok,t134759_ok,t134760_ok,t134761_ok]
  decide +kernel
def t95803 : CertTree := (.branch false t134754 [(2,t134755),(5,t134756),(6,t134757)])
theorem t95803_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,0,8,4,5] [] [] t95803 = true := by
  dsimp only [t95803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134754_ok,t134755_ok,t134756_ok,t134757_ok]
  decide +kernel
def t95802 : CertTree := (.branch false t134750 [(2,t134751),(5,t134752),(7,t134753)])
theorem t95802_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,8,0,4,5] [] [] t95802 = true := by
  dsimp only [t95802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134750_ok,t134751_ok,t134752_ok,t134753_ok]
  decide +kernel
def t95801 : CertTree := (.branch false t134746 [(2,t134747),(6,t134748),(7,t134749)])
theorem t95801_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,0,0,4,5] [] [] t95801 = true := by
  dsimp only [t95801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134746_ok,t134747_ok,t134748_ok,t134749_ok]
  decide +kernel
def t95800 : CertTree := (.branch false t134742 [(2,t134743),(4,t134744),(5,t134745)])
theorem t95800_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,8,7,4,5] [] [] t95800 = true := by
  dsimp only [t95800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134742_ok,t134743_ok,t134744_ok,t134745_ok]
  decide +kernel
def t95799 : CertTree := (.branch false t134738 [(2,t134739),(4,t134740),(6,t134741)])
theorem t95799_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,0,7,4,5] [] [] t95799 = true := by
  dsimp only [t95799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134738_ok,t134739_ok,t134740_ok,t134741_ok]
  decide +kernel
def t95798 : CertTree := (.branch false t134734 [(2,t134735),(5,t134736),(6,t134737)])
theorem t95798_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,0,7,4,5] [] [] t95798 = true := by
  dsimp only [t95798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134734_ok,t134735_ok,t134736_ok,t134737_ok]
  decide +kernel
def t95797 : CertTree := (.branch false t134730 [(2,t134731),(4,t134732),(5,t134733)])
theorem t95797_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,7,8,4,5] [] [] t95797 = true := by
  dsimp only [t95797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134730_ok,t134731_ok,t134732_ok,t134733_ok]
  decide +kernel
def t95796 : CertTree := (.branch false t134726 [(2,t134727),(4,t134728),(7,t134729)])
theorem t95796_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,7,0,4,5] [] [] t95796 = true := by
  dsimp only [t95796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134726_ok,t134727_ok,t134728_ok,t134729_ok]
  decide +kernel
def t95795 : CertTree := (.branch false t134722 [(2,t134723),(5,t134724),(7,t134725)])
theorem t95795_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,7,0,4,5] [] [] t95795 = true := by
  dsimp only [t95795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134722_ok,t134723_ok,t134724_ok,t134725_ok]
  decide +kernel
def t95794 : CertTree := (.branch false t134718 [(2,t134719),(4,t134720),(6,t134721)])
theorem t95794_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,0,8,4,5] [] [] t95794 = true := by
  dsimp only [t95794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134718_ok,t134719_ok,t134720_ok,t134721_ok]
  decide +kernel
def t95793 : CertTree := (.branch false t134714 [(2,t134715),(4,t134716),(7,t134717)])
theorem t95793_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,8,0,4,5] [] [] t95793 = true := by
  dsimp only [t95793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134714_ok,t134715_ok,t134716_ok,t134717_ok]
  decide +kernel
def t95792 : CertTree := (.branch false t134710 [(2,t134711),(6,t134712),(7,t134713)])
theorem t95792_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,0,0,4,5] [] [] t95792 = true := by
  dsimp only [t95792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134710_ok,t134711_ok,t134712_ok,t134713_ok]
  decide +kernel
def t95791 : CertTree := (.branch false t134706 [(2,t134707),(5,t134708),(6,t134709)])
theorem t95791_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,0,8,4,5] [] [] t95791 = true := by
  dsimp only [t95791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134706_ok,t134707_ok,t134708_ok,t134709_ok]
  decide +kernel
def t95790 : CertTree := (.branch false t134702 [(2,t134703),(5,t134704),(7,t134705)])
theorem t95790_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,8,0,4,5] [] [] t95790 = true := by
  dsimp only [t95790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134702_ok,t134703_ok,t134704_ok,t134705_ok]
  decide +kernel
def t95789 : CertTree := (.branch false t134698 [(2,t134699),(6,t134700),(7,t134701)])
theorem t95789_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,0,0,4,5] [] [] t95789 = true := by
  dsimp only [t95789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134698_ok,t134699_ok,t134700_ok,t134701_ok]
  decide +kernel
def t58526 : CertTree := (.advance 8 10 t95812)
theorem t58526_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,8,7,4,5] [] [] t58526 = true := by
  dsimp only [t58526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95812_ok]
  decide +kernel
def t58525 : CertTree := (.advance 8 10 t95811)
theorem t58525_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,0,7,4,5] [] [] t58525 = true := by
  dsimp only [t58525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95811_ok]
  decide +kernel
def t58524 : CertTree := (.advance 8 10 t95810)
theorem t58524_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,0,7,4,5] [] [] t58524 = true := by
  dsimp only [t58524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95810_ok]
  decide +kernel
def t58523 : CertTree := (.conflictDup 1 3 8 10)
theorem t58523_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,0,7,4,5] [] [] t58523 = true := by
  decide +kernel
def t58522 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58522_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,0,7,4,5] [8] [] t58522 = true := by
  decide +kernel
def t58521 : CertTree := (.advance 8 10 t95809)
theorem t58521_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,7,8,4,5] [] [] t58521 = true := by
  dsimp only [t58521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95809_ok]
  decide +kernel
def t58520 : CertTree := (.advance 8 10 t95808)
theorem t58520_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,7,0,4,5] [] [] t58520 = true := by
  dsimp only [t58520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95808_ok]
  decide +kernel
def t58519 : CertTree := (.advance 8 10 t95807)
theorem t58519_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,7,0,4,5] [] [] t58519 = true := by
  dsimp only [t58519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95807_ok]
  decide +kernel
def t58518 : CertTree := (.conflictDup 1 3 8 10)
theorem t58518_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,7,0,4,5] [] [] t58518 = true := by
  decide +kernel
def t58517 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t58517_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,7,0,4,5] [8] [] t58517 = true := by
  decide +kernel
def t58516 : CertTree := (.advance 8 10 t95806)
theorem t58516_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,8,4,5] [] [] t58516 = true := by
  dsimp only [t58516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95806_ok]
  decide +kernel
def t58515 : CertTree := (.advance 8 10 t95805)
theorem t58515_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,8,0,4,5] [] [] t58515 = true := by
  dsimp only [t58515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95805_ok]
  decide +kernel
def t58514 : CertTree := (.advance 8 10 t95804)
theorem t58514_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,0,0,4,5] [] [] t58514 = true := by
  dsimp only [t58514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95804_ok]
  decide +kernel
def t58513 : CertTree := (.conflictDup 1 3 8 10)
theorem t58513_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,0,0,4,5] [] [] t58513 = true := by
  decide +kernel
def t58512 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t58512_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,0,4,5] [8] [] t58512 = true := by
  decide +kernel
def t58511 : CertTree := (.advance 8 10 t95803)
theorem t58511_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,8,4,5] [] [] t58511 = true := by
  dsimp only [t58511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95803_ok]
  decide +kernel
def t58510 : CertTree := (.advance 8 10 t95802)
theorem t58510_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,8,0,4,5] [] [] t58510 = true := by
  dsimp only [t58510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95802_ok]
  decide +kernel
def t58509 : CertTree := (.advance 8 10 t95801)
theorem t58509_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,0,0,4,5] [] [] t58509 = true := by
  dsimp only [t58509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95801_ok]
  decide +kernel
def t58508 : CertTree := (.conflictDup 1 3 8 10)
theorem t58508_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,0,0,4,5] [] [] t58508 = true := by
  decide +kernel
def t58507 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t58507_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,0,4,5] [8] [] t58507 = true := by
  decide +kernel
def t58506 : CertTree := (.advance 8 10 t95800)
theorem t58506_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,8,7,4,5] [] [] t58506 = true := by
  dsimp only [t58506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95800_ok]
  decide +kernel
def t58505 : CertTree := (.advance 8 10 t95799)
theorem t58505_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,0,7,4,5] [] [] t58505 = true := by
  dsimp only [t58505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95799_ok]
  decide +kernel
def t58504 : CertTree := (.advance 8 10 t95798)
theorem t58504_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,0,7,4,5] [] [] t58504 = true := by
  dsimp only [t58504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95798_ok]
  decide +kernel
def t58503 : CertTree := (.conflictDup 1 3 8 10)
theorem t58503_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,0,7,4,5] [] [] t58503 = true := by
  decide +kernel
def t58502 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58502_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,0,7,4,5] [8] [] t58502 = true := by
  decide +kernel
def t58501 : CertTree := (.advance 8 10 t95797)
theorem t58501_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,8,4,5] [] [] t58501 = true := by
  dsimp only [t58501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95797_ok]
  decide +kernel
def t58500 : CertTree := (.advance 8 10 t95796)
theorem t58500_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,7,0,4,5] [] [] t58500 = true := by
  dsimp only [t58500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95796_ok]
  decide +kernel
def t58499 : CertTree := (.advance 8 10 t95795)
theorem t58499_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,7,0,4,5] [] [] t58499 = true := by
  dsimp only [t58499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95795_ok]
  decide +kernel
def t58498 : CertTree := (.conflictDup 1 3 8 10)
theorem t58498_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,7,0,4,5] [] [] t58498 = true := by
  decide +kernel
def t58497 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t58497_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,0,4,5] [8] [] t58497 = true := by
  decide +kernel
def t58496 : CertTree := (.advance 8 10 t95794)
theorem t58496_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,8,4,5] [] [] t58496 = true := by
  dsimp only [t58496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95794_ok]
  decide +kernel
def t58495 : CertTree := (.advance 8 10 t95793)
theorem t58495_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,8,0,4,5] [] [] t58495 = true := by
  dsimp only [t58495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95793_ok]
  decide +kernel
def t58494 : CertTree := (.advance 8 10 t95792)
theorem t58494_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,0,0,4,5] [] [] t58494 = true := by
  dsimp only [t58494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95792_ok]
  decide +kernel
def t58493 : CertTree := (.conflictDup 1 3 8 10)
theorem t58493_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,0,0,4,5] [] [] t58493 = true := by
  decide +kernel
def t58492 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t58492_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,0,4,5] [8] [] t58492 = true := by
  decide +kernel
def t58491 : CertTree := (.advance 8 10 t95791)
theorem t58491_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,8,4,5] [] [] t58491 = true := by
  dsimp only [t58491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95791_ok]
  decide +kernel
def t58490 : CertTree := (.advance 8 10 t95790)
theorem t58490_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,8,0,4,5] [] [] t58490 = true := by
  dsimp only [t58490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95790_ok]
  decide +kernel
def t58489 : CertTree := (.advance 8 10 t95789)
theorem t58489_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,0,0,4,5] [] [] t58489 = true := by
  dsimp only [t58489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95789_ok]
  decide +kernel
def t58488 : CertTree := (.conflictDup 1 3 8 10)
theorem t58488_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,0,0,4,5] [] [] t58488 = true := by
  decide +kernel
def t58487 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t58487_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,0,4,5] [8] [] t58487 = true := by
  decide +kernel
def t29897 : CertTree := (.branch false t58522 [(2,t58523),(3,t58524),(5,t58525),(6,t58526)])
theorem t29897_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,7,4,5] [] [] t29897 = true := by
  dsimp only [t29897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58522_ok,t58523_ok,t58524_ok,t58525_ok,t58526_ok]
  decide +kernel
def t29896 : CertTree := (.branch false t58517 [(2,t58518),(3,t58519),(5,t58520),(7,t58521)])
theorem t29896_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,7,0,4,5] [] [] t29896 = true := by
  dsimp only [t29896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58517_ok,t58518_ok,t58519_ok,t58520_ok,t58521_ok]
  decide +kernel
def t29895 : CertTree := (.branch false t58512 [(2,t58513),(3,t58514),(6,t58515),(7,t58516)])
theorem t29895_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,0,0,4,5] [] [] t29895 = true := by
  dsimp only [t29895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58512_ok,t58513_ok,t58514_ok,t58515_ok,t58516_ok]
  decide +kernel
def t29894 : CertTree := (.branch false t58507 [(2,t58508),(5,t58509),(6,t58510),(7,t58511)])
theorem t29894_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,0,0,4,5] [] [] t29894 = true := by
  dsimp only [t29894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58507_ok,t58508_ok,t58509_ok,t58510_ok,t58511_ok]
  decide +kernel
def t29893 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t29893_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,0,0,4,5] [] [] t29893 = true := by
  decide +kernel
def t29892 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t29892_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,0,4,5] [7] [] t29892 = true := by
  decide +kernel
def t29891 : CertTree := (.branch false t58502 [(2,t58503),(4,t58504),(5,t58505),(6,t58506)])
theorem t29891_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,7,4,5] [] [] t29891 = true := by
  dsimp only [t29891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58502_ok,t58503_ok,t58504_ok,t58505_ok,t58506_ok]
  decide +kernel
def t29890 : CertTree := (.branch false t58497 [(2,t58498),(4,t58499),(5,t58500),(7,t58501)])
theorem t29890_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,7,0,4,5] [] [] t29890 = true := by
  dsimp only [t29890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58497_ok,t58498_ok,t58499_ok,t58500_ok,t58501_ok]
  decide +kernel
def t29889 : CertTree := (.branch false t58492 [(2,t58493),(4,t58494),(6,t58495),(7,t58496)])
theorem t29889_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,0,0,4,5] [] [] t29889 = true := by
  dsimp only [t29889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58492_ok,t58493_ok,t58494_ok,t58495_ok,t58496_ok]
  decide +kernel
def t29888 : CertTree := (.branch false t58487 [(2,t58488),(5,t58489),(6,t58490),(7,t58491)])
theorem t29888_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,0,0,4,5] [] [] t29888 = true := by
  dsimp only [t29888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58487_ok,t58488_ok,t58489_ok,t58490_ok,t58491_ok]
  decide +kernel
def t29887 : CertTree := (.dual 1 [(1,p 0x2279a294a)] [])
theorem t29887_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,0,0,4,5] [] [] t29887 = true := by
  decide +kernel
def t29886 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t29886_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,0,4,5] [7] [] t29886 = true := by
  decide +kernel
def t12336 : CertTree := (.branch false t29892 [(2,t29893),(3,t29894),(5,t29895),(6,t29896),(7,t29897)])
theorem t12336_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,0,0,4,5] [] [] t12336 = true := by
  dsimp only [t12336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29892_ok,t29893_ok,t29894_ok,t29895_ok,t29896_ok,t29897_ok]
  decide +kernel
def t12335 : CertTree := (.branch false t29886 [(2,t29887),(4,t29888),(5,t29889),(6,t29890),(7,t29891)])
theorem t12335_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,0,0,4,5] [] [] t12335 = true := by
  dsimp only [t12335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29886_ok,t29887_ok,t29888_ok,t29889_ok,t29890_ok,t29891_ok]
  decide +kernel
end Pure11L72
