import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230580 : CertTree := (.conflictDup 0 5 5 10)
theorem t230580_ok : checkTreeNode 11 72 20 [1,3,19,7,5,8,10,6,9,2] [14] [] t230580 = true := by
  decide +kernel
def t230579 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230579_ok : checkTreeNode 11 72 20 [1,3,0,7,5,8,10,6,9,2] [19,14] [] t230579 = true := by
  decide +kernel
def t230422 : CertTree := (.branch false t230579 [(2,t230580)])
theorem t230422_ok : checkTreeNode 11 72 19 [1,3,0,7,5,8,10,6,9,2] [14] [] t230422 = true := by
  dsimp only [t230422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230579_ok,t230580_ok]
  decide +kernel
def t230006 : CertTree := (.advance 5 7 t230422)
theorem t230006_ok : checkTreeNode 11 72 18 [1,3,0,7,5,8,10,6,9,2] [14] [] t230006 = true := by
  dsimp only [t230006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230422_ok]
  decide +kernel
def t229013 : CertTree := (.advance 7 10 t230006)
theorem t229013_ok : checkTreeNode 11 72 17 [1,3,0,7,5,8,10,6,9,2] [14] [] t229013 = true := by
  dsimp only [t229013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230006_ok]
  decide +kernel
def t229012 : CertTree := (.conflictDup 3 6 6 10)
theorem t229012_ok : checkTreeNode 11 72 17 [1,3,7,16,5,8,9,6,12,2] [] [] t229012 = true := by
  decide +kernel
def t229011 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t229011_ok : checkTreeNode 11 72 17 [1,3,7,0,5,8,9,6,12,2] [16] [] t229011 = true := by
  decide +kernel
def t226788 : CertTree := (.advance 6 8 t229013)
theorem t226788_ok : checkTreeNode 11 72 16 [1,3,0,7,5,8,10,6,9,2] [14] [] t226788 = true := by
  dsimp only [t226788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229013_ok]
  decide +kernel
def t226787 : CertTree := (.branch false t229011 [(3,t229012)])
theorem t226787_ok : checkTreeNode 11 72 16 [1,3,7,0,5,8,9,6,12,2] [] [] t226787 = true := by
  dsimp only [t226787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229011_ok,t229012_ok]
  decide +kernel
def t226786 : CertTree := (.conflictDup 1 3 7 10)
theorem t226786_ok : checkTreeNode 11 72 16 [1,3,15,8,5,9,11,6,10,2] [7] [] t226786 = true := by
  decide +kernel
def t226785 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226785_ok : checkTreeNode 11 72 16 [1,3,0,8,5,9,11,6,10,2] [15,7] [] t226785 = true := by
  decide +kernel
def t222468 : CertTree := (.conflictDup 3 6 6 8)
theorem t222468_ok : checkTreeNode 11 72 15 [1,3,0,8,5,7,14,6,9,2] [10] [] t222468 = true := by
  decide +kernel
def t222467 : CertTree := (.conflictDup 1 3 7 10)
theorem t222467_ok : checkTreeNode 11 72 15 [1,3,14,8,5,7,0,6,9,2] [10] [] t222467 = true := by
  decide +kernel
def t222466 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222466_ok : checkTreeNode 11 72 15 [1,3,0,8,5,7,0,6,9,2] [14,10] [] t222466 = true := by
  decide +kernel
def t222465 : CertTree := (.conflictDup 1 3 7 10)
theorem t222465_ok : checkTreeNode 11 72 15 [1,3,14,7,5,8,10,6,9,2] [] [] t222465 = true := by
  decide +kernel
def t222464 : CertTree := (.advance 7 9 t226788)
theorem t222464_ok : checkTreeNode 11 72 15 [1,3,0,7,5,8,10,6,9,2] [14] [] t222464 = true := by
  dsimp only [t222464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226788_ok]
  decide +kernel
def t222463 : CertTree := (.conflictDup 3 6 6 8)
theorem t222463_ok : checkTreeNode 11 72 15 [1,3,0,7,5,8,14,6,9,2] [10] [] t222463 = true := by
  decide +kernel
def t222462 : CertTree := (.conflictDup 1 3 7 10)
theorem t222462_ok : checkTreeNode 11 72 15 [1,3,14,7,5,8,0,6,9,2] [10] [] t222462 = true := by
  decide +kernel
def t222461 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222461_ok : checkTreeNode 11 72 15 [1,3,0,7,5,8,0,6,9,2] [14,10] [] t222461 = true := by
  decide +kernel
def t222460 : CertTree := (.advance 6 8 t226787)
theorem t222460_ok : checkTreeNode 11 72 15 [1,3,7,0,5,8,9,6,12,2] [] [] t222460 = true := by
  dsimp only [t222460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226787_ok]
  decide +kernel
def t222459 : CertTree := (.branch false t226785 [(2,t226786)])
theorem t222459_ok : checkTreeNode 11 72 15 [1,3,0,8,5,9,11,6,10,2] [7] [] t222459 = true := by
  dsimp only [t222459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226785_ok,t226786_ok]
  decide +kernel
def t212395 : CertTree := (.branch false t222466 [(2,t222467),(6,t222468)])
theorem t212395_ok : checkTreeNode 11 72 14 [1,3,0,8,5,7,0,6,9,2] [10] [] t212395 = true := by
  dsimp only [t212395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222466_ok,t222467_ok,t222468_ok]
  decide +kernel
def t212394 : CertTree := (.conflictDup 3 6 6 10)
theorem t212394_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,9,6,8,2] [11] [] t212394 = true := by
  decide +kernel
def t212393 : CertTree := (.conflictDup 1 3 7 10)
theorem t212393_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,9,6,8,2] [11] [] t212393 = true := by
  decide +kernel
def t212392 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212392_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,9,6,8,2] [13,11] [] t212392 = true := by
  decide +kernel
def t212391 : CertTree := (.conflictDup 3 6 6 10)
theorem t212391_ok : checkTreeNode 11 72 14 [1,3,0,7,5,13,8,6,9,2] [10] [] t212391 = true := by
  decide +kernel
def t212390 : CertTree := (.conflictDup 0 3 7 10)
theorem t212390_ok : checkTreeNode 11 72 14 [1,3,13,7,5,0,8,6,9,2] [10] [] t212390 = true := by
  decide +kernel
def t212389 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212389_ok : checkTreeNode 11 72 14 [1,3,0,7,5,0,8,6,9,2] [13,10] [] t212389 = true := by
  decide +kernel
def t212388 : CertTree := (.branch false t222464 [(2,t222465)])
theorem t212388_ok : checkTreeNode 11 72 14 [1,3,0,7,5,8,10,6,9,2] [] [] t212388 = true := by
  dsimp only [t212388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222464_ok,t222465_ok]
  decide +kernel
def t212387 : CertTree := (.branch false t222461 [(2,t222462),(6,t222463)])
theorem t212387_ok : checkTreeNode 11 72 14 [1,3,0,7,5,8,0,6,9,2] [10] [] t212387 = true := by
  dsimp only [t212387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222461_ok,t222462_ok,t222463_ok]
  decide +kernel
def t212386 : CertTree := (.advance 8 10 t222460)
theorem t212386_ok : checkTreeNode 11 72 14 [1,3,7,0,5,8,9,6,12,2] [] [] t212386 = true := by
  dsimp only [t212386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222460_ok]
  decide +kernel
def t212385 : CertTree := (.advance 4 6 t222459)
theorem t212385_ok : checkTreeNode 11 72 14 [1,3,0,8,5,9,11,6,10,2] [7] [] t212385 = true := by
  dsimp only [t212385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222459_ok]
  decide +kernel
def t192596 : CertTree := (.advance 3 5 t212395)
theorem t192596_ok : checkTreeNode 11 72 13 [1,3,0,8,5,7,0,6,9,2] [10] [] t192596 = true := by
  dsimp only [t192596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212395_ok]
  decide +kernel
def t192595 : CertTree := (.branch false t212392 [(2,t212393),(5,t212394)])
theorem t192595_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,9,6,8,2] [11] [] t192595 = true := by
  dsimp only [t192595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212392_ok,t212393_ok,t212394_ok]
  decide +kernel
def t192594 : CertTree := (.branch false t212389 [(2,t212390),(5,t212391)])
theorem t192594_ok : checkTreeNode 11 72 13 [1,3,0,7,5,0,8,6,9,2] [10] [] t192594 = true := by
  dsimp only [t192594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212389_ok,t212390_ok,t212391_ok]
  decide +kernel
def t192593 : CertTree := (.advance 4 6 t212388)
theorem t192593_ok : checkTreeNode 11 72 13 [1,3,0,7,5,8,10,6,9,2] [] [] t192593 = true := by
  dsimp only [t192593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212388_ok]
  decide +kernel
def t192592 : CertTree := (.advance 4 6 t212387)
theorem t192592_ok : checkTreeNode 11 72 13 [1,3,0,7,5,8,0,6,9,2] [10] [] t192592 = true := by
  dsimp only [t192592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212387_ok]
  decide +kernel
def t192591 : CertTree := (.advance 4 6 t212386)
theorem t192591_ok : checkTreeNode 11 72 13 [1,3,7,0,5,8,9,6,12,2] [] [] t192591 = true := by
  dsimp only [t192591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212386_ok]
  decide +kernel
def t192590 : CertTree := (.conflictDup 0 4 5 8)
theorem t192590_ok : checkTreeNode 11 72 13 [1,3,7,12,5,8,9,6,0,2] [] [] t192590 = true := by
  decide +kernel
def t192589 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192589_ok : checkTreeNode 11 72 13 [1,3,7,0,5,8,9,6,0,2] [12] [] t192589 = true := by
  decide +kernel
def t192588 : CertTree := (.advance 3 5 t212385)
theorem t192588_ok : checkTreeNode 11 72 13 [1,3,0,8,5,9,11,6,10,2] [7] [] t192588 = true := by
  dsimp only [t192588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212385_ok]
  decide +kernel
def t163374 : CertTree := (.conflictDup 5 7 7 10)
theorem t163374_ok : checkTreeNode 11 72 12 [1,3,0,9,5,11,7,6,10,2] [8] [] t163374 = true := by
  decide +kernel
def t163373 : CertTree := (.conflictDup 2 5 6 10)
theorem t163373_ok : checkTreeNode 11 72 12 [1,3,11,9,5,0,7,6,10,2] [8] [] t163373 = true := by
  decide +kernel
def t163372 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t163372_ok : checkTreeNode 11 72 12 [1,3,0,9,5,0,7,6,10,2] [11,8] [] t163372 = true := by
  decide +kernel
def t163371 : CertTree := (.advance 4 6 t192596)
theorem t163371_ok : checkTreeNode 11 72 12 [1,3,0,8,5,7,0,6,9,2] [10] [] t163371 = true := by
  dsimp only [t163371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192596_ok]
  decide +kernel
def t163370 : CertTree := (.conflictDup 4 6 7 10)
theorem t163370_ok : checkTreeNode 11 72 12 [1,3,0,7,5,11,9,6,8,2] [] [] t163370 = true := by
  decide +kernel
def t163369 : CertTree := (.conflictDup 1 3 7 9)
theorem t163369_ok : checkTreeNode 11 72 12 [1,3,11,7,5,0,9,6,8,2] [] [] t163369 = true := by
  decide +kernel
def t163368 : CertTree := (.advance 3 5 t192595)
theorem t163368_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,9,6,8,2] [11] [] t163368 = true := by
  dsimp only [t163368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192595_ok]
  decide +kernel
def t163367 : CertTree := (.advance 3 5 t192594)
theorem t163367_ok : checkTreeNode 11 72 12 [1,3,0,7,5,0,8,6,9,2] [10] [] t163367 = true := by
  dsimp only [t163367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192594_ok]
  decide +kernel
def t163366 : CertTree := (.advance 3 5 t192593)
theorem t163366_ok : checkTreeNode 11 72 12 [1,3,0,7,5,8,10,6,9,2] [] [] t163366 = true := by
  dsimp only [t163366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192593_ok]
  decide +kernel
def t163365 : CertTree := (.advance 3 5 t192592)
theorem t163365_ok : checkTreeNode 11 72 12 [1,3,0,7,5,8,0,6,9,2] [10] [] t163365 = true := by
  dsimp only [t163365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192592_ok]
  decide +kernel
def t163364 : CertTree := (.branch false t192589 [(3,t192590),(8,t192591)])
theorem t163364_ok : checkTreeNode 11 72 12 [1,3,7,0,5,8,9,6,0,2] [] [] t163364 = true := by
  dsimp only [t163364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192589_ok,t192590_ok,t192591_ok]
  decide +kernel
def t163363 : CertTree := (.conflictDup 4 6 8 10)
theorem t163363_ok : checkTreeNode 11 72 12 [1,3,0,9,5,8,10,6,11,2] [7] [] t163363 = true := by
  decide +kernel
def t163362 : CertTree := (.conflictDup 0 4 5 8)
theorem t163362_ok : checkTreeNode 11 72 12 [1,3,11,9,5,8,10,6,0,2] [7] [] t163362 = true := by
  decide +kernel
def t163361 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t163361_ok : checkTreeNode 11 72 12 [1,3,0,9,5,8,10,6,0,2] [11,7] [] t163361 = true := by
  decide +kernel
def t163360 : CertTree := (.conflictDup 4 6 7 9)
theorem t163360_ok : checkTreeNode 11 72 12 [1,3,0,8,5,11,9,6,10,2] [7] [] t163360 = true := by
  decide +kernel
def t163359 : CertTree := (.conflictDup 1 5 6 10)
theorem t163359_ok : checkTreeNode 11 72 12 [1,3,11,8,5,0,9,6,10,2] [7] [] t163359 = true := by
  decide +kernel
def t163358 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t163358_ok : checkTreeNode 11 72 12 [1,3,0,8,5,0,9,6,10,2] [11,7] [] t163358 = true := by
  decide +kernel
def t163357 : CertTree := (.advance 8 10 t192588)
theorem t163357_ok : checkTreeNode 11 72 12 [1,3,0,8,5,9,11,6,10,2] [7] [] t163357 = true := by
  dsimp only [t163357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192588_ok]
  decide +kernel
def t163356 : CertTree := (.conflictDup 1 3 4 6)
theorem t163356_ok : checkTreeNode 11 72 12 [1,3,11,8,5,9,0,6,10,2] [7] [] t163356 = true := by
  decide +kernel
def t163355 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163355_ok : checkTreeNode 11 72 12 [1,3,0,8,5,9,0,6,10,2] [11,7] [] t163355 = true := by
  decide +kernel
def t126873 : CertTree := (.conflictDup 4 6 7 10)
theorem t126873_ok : checkTreeNode 11 72 11 [1,3,0,0,5,10,8,6,7,2] [] [] t126873 = true := by
  decide +kernel
def t126872 : CertTree := (.conflictDup 3 5 7 10)
theorem t126872_ok : checkTreeNode 11 72 11 [1,3,0,10,5,0,8,6,7,2] [] [] t126872 = true := by
  decide +kernel
def t126871 : CertTree := (.conflictDup 1 3 7 9)
theorem t126871_ok : checkTreeNode 11 72 11 [1,3,10,0,5,0,8,6,7,2] [] [] t126871 = true := by
  decide +kernel
def t126870 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t126870_ok : checkTreeNode 11 72 11 [1,3,0,0,5,0,8,6,7,2] [10] [] t126870 = true := by
  decide +kernel
def t126869 : CertTree := (.conflictDup 0 3 8 10)
theorem t126869_ok : checkTreeNode 11 72 11 [1,3,8,0,5,9,7,6,10,2] [] [] t126869 = true := by
  decide +kernel
def t126868 : CertTree := (.conflictDup 0 4 5 8)
theorem t126868_ok : checkTreeNode 11 72 11 [1,3,8,10,5,9,7,6,0,2] [] [] t126868 = true := by
  decide +kernel
def t126867 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t126867_ok : checkTreeNode 11 72 11 [1,3,8,0,5,9,7,6,0,2] [10] [] t126867 = true := by
  decide +kernel
def t126866 : CertTree := (.conflictDup 0 3 8 10)
theorem t126866_ok : checkTreeNode 11 72 11 [1,3,8,9,5,0,7,6,10,2] [] [] t126866 = true := by
  decide +kernel
def t126865 : CertTree := (.conflictDup 2 4 5 7)
theorem t126865_ok : checkTreeNode 11 72 11 [1,3,8,9,5,10,7,6,0,2] [] [] t126865 = true := by
  decide +kernel
def t126864 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t126864_ok : checkTreeNode 11 72 11 [1,3,8,9,5,0,7,6,0,2] [10] [] t126864 = true := by
  decide +kernel
def t126863 : CertTree := (.branch false t163372 [(2,t163373),(5,t163374)])
theorem t126863_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,7,6,10,2] [8] [] t126863 = true := by
  dsimp only [t126863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163372_ok,t163373_ok,t163374_ok]
  decide +kernel
def t126862 : CertTree := (.dual 7 [(1,p 0x54a4a0524e2c418820c2)] [])
theorem t126862_ok : checkTreeNode 11 72 11 [1,3,0,9,5,10,7,6,0,2] [8] [] t126862 = true := by
  decide +kernel
def t126861 : CertTree := (.conflictDup 1 3 6 8)
theorem t126861_ok : checkTreeNode 11 72 11 [1,3,10,9,5,0,7,6,0,2] [8] [] t126861 = true := by
  decide +kernel
def t126860 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t126860_ok : checkTreeNode 11 72 11 [1,3,0,9,5,0,7,6,0,2] [10,8] [] t126860 = true := by
  decide +kernel
def t126859 : CertTree := (.conflictDup 5 7 7 10)
theorem t126859_ok : checkTreeNode 11 72 11 [1,3,0,8,5,7,10,6,9,2] [] [] t126859 = true := by
  decide +kernel
def t126858 : CertTree := (.conflictDup 1 3 3 5)
theorem t126858_ok : checkTreeNode 11 72 11 [1,3,10,8,5,7,0,6,9,2] [] [] t126858 = true := by
  decide +kernel
def t126857 : CertTree := (.advance 8 10 t163371)
theorem t126857_ok : checkTreeNode 11 72 11 [1,3,0,8,5,7,0,6,9,2] [10] [] t126857 = true := by
  dsimp only [t126857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163371_ok]
  decide +kernel
def t126856 : CertTree := (.conflictDup 4 6 8 10)
theorem t126856_ok : checkTreeNode 11 72 11 [1,3,0,8,5,7,9,6,10,2] [] [] t126856 = true := by
  decide +kernel
def t126855 : CertTree := (.conflictDup 0 4 5 8)
theorem t126855_ok : checkTreeNode 11 72 11 [1,3,10,8,5,7,9,6,0,2] [] [] t126855 = true := by
  decide +kernel
def t126854 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126854_ok : checkTreeNode 11 72 11 [1,3,0,8,5,7,9,6,0,2] [10] [] t126854 = true := by
  decide +kernel
def t126853 : CertTree := (.conflictDup 4 6 8 10)
theorem t126853_ok : checkTreeNode 11 72 11 [1,3,0,8,5,7,0,6,10,2] [9] [] t126853 = true := by
  decide +kernel
def t126852 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x2a52501c318818c2)] [])
theorem t126852_ok : checkTreeNode 11 72 11 [1,3,0,8,5,7,10,6,0,2] [9] [] t126852 = true := by
  decide +kernel
def t126851 : CertTree := (.conflictDup 1 3 3 5)
theorem t126851_ok : checkTreeNode 11 72 11 [1,3,10,8,5,7,0,6,0,2] [9] [] t126851 = true := by
  decide +kernel
def t126850 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126850_ok : checkTreeNode 11 72 11 [1,3,0,8,5,7,0,6,0,2] [10,9] [] t126850 = true := by
  decide +kernel
def t126849 : CertTree := (.conflictDup 4 6 8 10)
theorem t126849_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,6,10,2] [8] [] t126849 = true := by
  decide +kernel
def t126848 : CertTree := (.dual 10005 [(556,p 0x15292814938a498524a34618830c2),(1111,p 0x2a52501c318818c2)] [])
theorem t126848_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,10,6,0,2] [8] [] t126848 = true := by
  decide +kernel
def t126847 : CertTree := (.conflictDup 0 3 3 5)
theorem t126847_ok : checkTreeNode 11 72 11 [1,3,10,9,5,7,0,6,0,2] [8] [] t126847 = true := by
  decide +kernel
def t126846 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126846_ok : checkTreeNode 11 72 11 [1,3,0,9,5,7,0,6,0,2] [10,8] [] t126846 = true := by
  decide +kernel
def t126845 : CertTree := (.branch false t163368 [(2,t163369),(5,t163370)])
theorem t126845_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,9,6,8,2] [] [] t126845 = true := by
  dsimp only [t126845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163368_ok,t163369_ok,t163370_ok]
  decide +kernel
def t126844 : CertTree := (.conflictDup 4 6 7 9)
theorem t126844_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,8,6,9,2] [] [] t126844 = true := by
  decide +kernel
def t126843 : CertTree := (.conflictDup 2 4 7 10)
theorem t126843_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,8,6,9,2] [] [] t126843 = true := by
  decide +kernel
def t126842 : CertTree := (.advance 8 10 t163367)
theorem t126842_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,8,6,9,2] [10] [] t126842 = true := by
  dsimp only [t126842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163367_ok]
  decide +kernel
def t126841 : CertTree := (.conflictDup 3 5 8 10)
theorem t126841_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,8,6,10,2] [9] [] t126841 = true := by
  decide +kernel
def t126840 : CertTree := (.dual 10000 [(1111,p 0x54a4a0524e2c518828c2),(1667,p 0x5252)] [])
theorem t126840_ok : checkTreeNode 11 72 11 [1,3,0,7,5,10,8,6,0,2] [9] [] t126840 = true := by
  decide +kernel
def t126839 : CertTree := (.conflictDup 0 3 6 8)
theorem t126839_ok : checkTreeNode 11 72 11 [1,3,10,7,5,0,8,6,0,2] [9] [] t126839 = true := by
  decide +kernel
def t126838 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t126838_ok : checkTreeNode 11 72 11 [1,3,0,7,5,0,8,6,0,2] [10,9] [] t126838 = true := by
  decide +kernel
def t126837 : CertTree := (.advance 8 10 t163366)
theorem t126837_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,10,6,9,2] [] [] t126837 = true := by
  dsimp only [t126837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163366_ok]
  decide +kernel
def t126836 : CertTree := (.conflictDup 2 4 7 10)
theorem t126836_ok : checkTreeNode 11 72 11 [1,3,10,7,5,8,0,6,9,2] [] [] t126836 = true := by
  decide +kernel
def t126835 : CertTree := (.advance 8 10 t163365)
theorem t126835_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,0,6,9,2] [10] [] t126835 = true := by
  dsimp only [t126835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163365_ok]
  decide +kernel
def t126834 : CertTree := (.conflictDup 3 5 8 10)
theorem t126834_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,9,6,10,2] [] [] t126834 = true := by
  decide +kernel
def t126833 : CertTree := (.conflictDup 2 4 5 7)
theorem t126833_ok : checkTreeNode 11 72 11 [1,3,10,7,5,8,9,6,0,2] [] [] t126833 = true := by
  decide +kernel
def t126832 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t126832_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,9,6,0,2] [10] [] t126832 = true := by
  decide +kernel
def t126831 : CertTree := (.conflictDup 3 5 8 10)
theorem t126831_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,0,6,10,2] [9] [] t126831 = true := by
  decide +kernel
def t126830 : CertTree := (.dual 10000 [(1111,p 0x54a4a0524e2c518828c2),(1667,p 0x5252)] [])
theorem t126830_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,10,6,0,2] [9] [] t126830 = true := by
  decide +kernel
def t126829 : CertTree := (.conflictDup 1 3 4 6)
theorem t126829_ok : checkTreeNode 11 72 11 [1,3,10,7,5,8,0,6,0,2] [9] [] t126829 = true := by
  decide +kernel
def t126828 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126828_ok : checkTreeNode 11 72 11 [1,3,0,7,5,8,0,6,0,2] [10,9] [] t126828 = true := by
  decide +kernel
def t126827 : CertTree := (.conflictDup 3 5 8 10)
theorem t126827_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,6,10,2] [8] [] t126827 = true := by
  decide +kernel
def t126826 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t126826_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,10,6,0,2] [8] [] t126826 = true := by
  decide +kernel
def t126825 : CertTree := (.conflictDup 0 3 4 6)
theorem t126825_ok : checkTreeNode 11 72 11 [1,3,10,7,5,9,0,6,0,2] [8] [] t126825 = true := by
  decide +kernel
def t126824 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126824_ok : checkTreeNode 11 72 11 [1,3,0,7,5,9,0,6,0,2] [10,8] [] t126824 = true := by
  decide +kernel
def t126823 : CertTree := (.advance 0 3 t163364)
theorem t126823_ok : checkTreeNode 11 72 11 [1,3,7,0,5,8,9,6,0,2] [] [] t126823 = true := by
  dsimp only [t126823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163364_ok]
  decide +kernel
def t126822 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t126822_ok : checkTreeNode 11 72 11 [1,3,0,9,5,8,0,6,10,2] [7] [] t126822 = true := by
  decide +kernel
def t126821 : CertTree := (.branch false t163361 [(2,t163362),(8,t163363)])
theorem t126821_ok : checkTreeNode 11 72 11 [1,3,0,9,5,8,10,6,0,2] [7] [] t126821 = true := by
  dsimp only [t126821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163361_ok,t163362_ok,t163363_ok]
  decide +kernel
def t126820 : CertTree := (.conflictDup 1 3 4 6)
theorem t126820_ok : checkTreeNode 11 72 11 [1,3,10,9,5,8,0,6,0,2] [7] [] t126820 = true := by
  decide +kernel
def t126819 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126819_ok : checkTreeNode 11 72 11 [1,3,0,9,5,8,0,6,0,2] [10,7] [] t126819 = true := by
  decide +kernel
def t126818 : CertTree := (.branch false t163358 [(2,t163359),(5,t163360)])
theorem t126818_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,9,6,10,2] [7] [] t126818 = true := by
  dsimp only [t126818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163358_ok,t163359_ok,t163360_ok]
  decide +kernel
def t126817 : CertTree := (.conflictDup 4 6 6 8)
theorem t126817_ok : checkTreeNode 11 72 11 [1,3,0,8,5,10,9,6,0,2] [7] [] t126817 = true := by
  decide +kernel
def t126816 : CertTree := (.conflictDup 1 3 3 5)
theorem t126816_ok : checkTreeNode 11 72 11 [1,3,10,8,5,0,9,6,0,2] [7] [] t126816 = true := by
  decide +kernel
def t126815 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t126815_ok : checkTreeNode 11 72 11 [1,3,0,8,5,0,9,6,0,2] [10,7] [] t126815 = true := by
  decide +kernel
def t126814 : CertTree := (.branch false t163355 [(2,t163356),(6,t163357)])
theorem t126814_ok : checkTreeNode 11 72 11 [1,3,0,8,5,9,0,6,10,2] [7] [] t126814 = true := by
  dsimp only [t126814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163355_ok,t163356_ok,t163357_ok]
  decide +kernel
def t126813 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t126813_ok : checkTreeNode 11 72 11 [1,3,0,8,5,9,10,6,0,2] [7] [] t126813 = true := by
  decide +kernel
def t126812 : CertTree := (.conflictDup 0 3 4 6)
theorem t126812_ok : checkTreeNode 11 72 11 [1,3,10,8,5,9,0,6,0,2] [7] [] t126812 = true := by
  decide +kernel
def t126811 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126811_ok : checkTreeNode 11 72 11 [1,3,0,8,5,9,0,6,0,2] [10,7] [] t126811 = true := by
  decide +kernel
def t87690 : CertTree := (.branch false t126870 [(2,t126871),(3,t126872),(5,t126873)])
theorem t87690_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,8,6,7,2] [] [] t87690 = true := by
  dsimp only [t87690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126870_ok,t126871_ok,t126872_ok,t126873_ok]
  decide +kernel
def t87689 : CertTree := (.conflictDup 5 7 7 10)
theorem t87689_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,7,6,8,2] [] [] t87689 = true := by
  decide +kernel
def t87688 : CertTree := (.conflictDup 3 5 7 9)
theorem t87688_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,7,6,8,2] [] [] t87688 = true := by
  decide +kernel
def t87687 : CertTree := (.conflictDup 0 3 6 8)
theorem t87687_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,7,6,8,2] [] [] t87687 = true := by
  decide +kernel
def t87686 : CertTree := (.dual 10000 [(1429,p 0x78c628b24318818c2),(1428,p 0x68c628b1c318818c2),(2857,p 0x63182108)] [])
theorem t87686_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,6,8,2] [9] [] t87686 = true := by
  decide +kernel
def t87685 : CertTree := (.conflictDup 1 3 8 10)
theorem t87685_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,7,6,9,2] [] [] t87685 = true := by
  decide +kernel
def t87684 : CertTree := (.branch false t126867 [(3,t126868),(8,t126869)])
theorem t87684_ok : checkTreeNode 11 72 10 [1,3,8,0,5,9,7,6,0,2] [] [] t87684 = true := by
  dsimp only [t87684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126867_ok,t126868_ok,t126869_ok]
  decide +kernel
def t87683 : CertTree := (.branch false t126864 [(5,t126865),(8,t126866)])
theorem t87683_ok : checkTreeNode 11 72 10 [1,3,8,9,5,0,7,6,0,2] [] [] t87683 = true := by
  dsimp only [t87683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126864_ok,t126865_ok,t126866_ok]
  decide +kernel
def t87682 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44731468a41842082102),(1,p 0x52523463142108)] [])
theorem t87682_ok : checkTreeNode 11 72 10 [1,3,8,0,5,0,7,6,0,2] [9] [] t87682 = true := by
  decide +kernel
def t87681 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t87681_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,6,9,2] [8] [] t87681 = true := by
  decide +kernel
def t87680 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87680_ok : checkTreeNode 11 72 10 [1,3,0,0,5,9,7,6,0,2] [8] [] t87680 = true := by
  decide +kernel
def t87679 : CertTree := (.branch false t126860 [(2,t126861),(5,t126862),(8,t126863)])
theorem t87679_ok : checkTreeNode 11 72 10 [1,3,0,9,5,0,7,6,0,2] [8] [] t87679 = true := by
  dsimp only [t87679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126860_ok,t126861_ok,t126862_ok,t126863_ok]
  decide +kernel
def t87678 : CertTree := (.conflictDup 0 3 6 8)
theorem t87678_ok : checkTreeNode 11 72 10 [1,3,9,0,5,0,7,6,0,2] [8] [] t87678 = true := by
  decide +kernel
def t87677 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t87677_ok : checkTreeNode 11 72 10 [1,3,0,0,5,0,7,6,0,2] [9,8] [] t87677 = true := by
  decide +kernel
def t87676 : CertTree := (.conflictDup 5 7 7 10)
theorem t87676_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,9,6,8,2] [] [] t87676 = true := by
  decide +kernel
def t87675 : CertTree := (.conflictDup 3 5 7 9)
theorem t87675_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,0,6,8,2] [] [] t87675 = true := by
  decide +kernel
def t87674 : CertTree := (.conflictDup 1 3 4 6)
theorem t87674_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,0,6,8,2] [] [] t87674 = true := by
  decide +kernel
def t87673 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t87673_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,6,8,2] [9] [] t87673 = true := by
  decide +kernel
def t87672 : CertTree := (.conflictDup 5 7 7 9)
theorem t87672_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,8,6,9,2] [] [] t87672 = true := by
  decide +kernel
def t87671 : CertTree := (.conflictDup 3 5 6 8)
theorem t87671_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,8,6,0,2] [] [] t87671 = true := by
  decide +kernel
def t87670 : CertTree := (.conflictDup 1 3 4 6)
theorem t87670_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,8,6,0,2] [] [] t87670 = true := by
  decide +kernel
def t87669 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87669_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,8,6,0,2] [9] [] t87669 = true := by
  decide +kernel
def t87668 : CertTree := (.branch false t126857 [(2,t126858),(6,t126859)])
theorem t87668_ok : checkTreeNode 11 72 10 [1,3,0,8,5,7,0,6,9,2] [] [] t87668 = true := by
  dsimp only [t87668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126857_ok,t126858_ok,t126859_ok]
  decide +kernel
def t87667 : CertTree := (.branch false t126854 [(2,t126855),(8,t126856)])
theorem t87667_ok : checkTreeNode 11 72 10 [1,3,0,8,5,7,9,6,0,2] [] [] t87667 = true := by
  dsimp only [t87667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126854_ok,t126855_ok,t126856_ok]
  decide +kernel
def t87666 : CertTree := (.conflictDup 1 3 4 6)
theorem t87666_ok : checkTreeNode 11 72 10 [1,3,9,8,5,7,0,6,0,2] [] [] t87666 = true := by
  decide +kernel
def t87665 : CertTree := (.branch false t126850 [(2,t126851),(6,t126852),(8,t126853)])
theorem t87665_ok : checkTreeNode 11 72 10 [1,3,0,8,5,7,0,6,0,2] [9] [] t87665 = true := by
  dsimp only [t87665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126850_ok,t126851_ok,t126852_ok,t126853_ok]
  decide +kernel
def t87664 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t87664_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,6,9,2] [8] [] t87664 = true := by
  decide +kernel
def t87663 : CertTree := (.dual 10 [(1,p 0x15292814938d2c418820c2),(1,p 0xa94940b1c318818c2)] [])
theorem t87663_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,9,6,0,2] [8] [] t87663 = true := by
  decide +kernel
def t87662 : CertTree := (.branch false t126846 [(2,t126847),(6,t126848),(8,t126849)])
theorem t87662_ok : checkTreeNode 11 72 10 [1,3,0,9,5,7,0,6,0,2] [8] [] t87662 = true := by
  dsimp only [t87662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126846_ok,t126847_ok,t126848_ok,t126849_ok]
  decide +kernel
def t87661 : CertTree := (.conflictDup 1 3 4 6)
theorem t87661_ok : checkTreeNode 11 72 10 [1,3,9,0,5,7,0,6,0,2] [8] [] t87661 = true := by
  decide +kernel
def t87660 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t87660_ok : checkTreeNode 11 72 10 [1,3,0,0,5,7,0,6,0,2] [9,8] [] t87660 = true := by
  decide +kernel
def t87659 : CertTree := (.advance 8 10 t126845)
theorem t87659_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,9,6,8,2] [] [] t87659 = true := by
  dsimp only [t87659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126845_ok]
  decide +kernel
def t87658 : CertTree := (.conflictDup 4 6 7 9)
theorem t87658_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,0,6,8,2] [] [] t87658 = true := by
  decide +kernel
def t87657 : CertTree := (.conflictDup 2 4 7 10)
theorem t87657_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,0,6,8,2] [] [] t87657 = true := by
  decide +kernel
def t87656 : CertTree := (.dual 10000 [(3333,p 0x89a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t87656_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,6,8,2] [9] [] t87656 = true := by
  decide +kernel
def t87655 : CertTree := (.branch false t126842 [(2,t126843),(5,t126844)])
theorem t87655_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,8,6,9,2] [] [] t87655 = true := by
  dsimp only [t87655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126842_ok,t126843_ok,t126844_ok]
  decide +kernel
def t87654 : CertTree := (.conflictDup 4 6 6 8)
theorem t87654_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,8,6,0,2] [] [] t87654 = true := by
  decide +kernel
def t87653 : CertTree := (.conflictDup 1 3 3 5)
theorem t87653_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,8,6,0,2] [] [] t87653 = true := by
  decide +kernel
def t87652 : CertTree := (.branch false t126838 [(2,t126839),(5,t126840),(8,t126841)])
theorem t87652_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,8,6,0,2] [9] [] t87652 = true := by
  dsimp only [t87652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126838_ok,t126839_ok,t126840_ok,t126841_ok]
  decide +kernel
def t87651 : CertTree := (.branch false t126835 [(2,t126836),(6,t126837)])
theorem t87651_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,0,6,9,2] [] [] t87651 = true := by
  dsimp only [t87651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126835_ok,t126836_ok,t126837_ok]
  decide +kernel
def t87650 : CertTree := (.branch false t126832 [(2,t126833),(8,t126834)])
theorem t87650_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,9,6,0,2] [] [] t87650 = true := by
  dsimp only [t87650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126832_ok,t126833_ok,t126834_ok]
  decide +kernel
def t87649 : CertTree := (.conflictDup 0 3 4 6)
theorem t87649_ok : checkTreeNode 11 72 10 [1,3,9,7,5,8,0,6,0,2] [] [] t87649 = true := by
  decide +kernel
def t87648 : CertTree := (.branch false t126828 [(2,t126829),(6,t126830),(8,t126831)])
theorem t87648_ok : checkTreeNode 11 72 10 [1,3,0,7,5,8,0,6,0,2] [9] [] t87648 = true := by
  dsimp only [t87648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126828_ok,t126829_ok,t126830_ok,t126831_ok]
  decide +kernel
def t87647 : CertTree := (.dual 10000 [(3333,p 0x89a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t87647_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,6,9,2] [8] [] t87647 = true := by
  decide +kernel
def t87646 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87646_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,9,6,0,2] [8] [] t87646 = true := by
  decide +kernel
def t87645 : CertTree := (.branch false t126824 [(2,t126825),(6,t126826),(8,t126827)])
theorem t87645_ok : checkTreeNode 11 72 10 [1,3,0,7,5,9,0,6,0,2] [8] [] t87645 = true := by
  dsimp only [t87645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126824_ok,t126825_ok,t126826_ok,t126827_ok]
  decide +kernel
def t87644 : CertTree := (.conflictDup 1 3 3 5)
theorem t87644_ok : checkTreeNode 11 72 10 [1,3,9,7,5,0,0,6,0,2] [8] [] t87644 = true := by
  decide +kernel
def t87643 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t87643_ok : checkTreeNode 11 72 10 [1,3,0,7,5,0,0,6,0,2] [9,8] [] t87643 = true := by
  decide +kernel
def t87642 : CertTree := (.conflictDup 0 3 8 10)
theorem t87642_ok : checkTreeNode 11 72 10 [1,3,7,0,5,0,8,6,9,2] [] [] t87642 = true := by
  decide +kernel
def t87641 : CertTree := (.conflictDup 4 6 6 8)
theorem t87641_ok : checkTreeNode 11 72 10 [1,3,7,0,5,9,8,6,0,2] [] [] t87641 = true := by
  decide +kernel
def t87640 : CertTree := (.conflictDup 3 5 6 8)
theorem t87640_ok : checkTreeNode 11 72 10 [1,3,7,9,5,0,8,6,0,2] [] [] t87640 = true := by
  decide +kernel
def t87639 : CertTree := (.dual 10001 [(667,p 0x54a4a0524e44831468a41852082902),(666,p 0x2a525025271e398a2c520c2904),(1334,p 0x29291a318a)] [])
theorem t87639_ok : checkTreeNode 11 72 10 [1,3,7,0,5,0,8,6,0,2] [9] [] t87639 = true := by
  decide +kernel
def t87638 : CertTree := (.conflictDup 0 3 8 10)
theorem t87638_ok : checkTreeNode 11 72 10 [1,3,7,0,5,8,0,6,9,2] [] [] t87638 = true := by
  decide +kernel
def t87637 : CertTree := (.advance 1 3 t126823)
theorem t87637_ok : checkTreeNode 11 72 10 [1,3,7,0,5,8,9,6,0,2] [] [] t87637 = true := by
  dsimp only [t87637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126823_ok]
  decide +kernel
def t87636 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t87636_ok : checkTreeNode 11 72 10 [1,3,7,9,5,8,0,6,0,2] [] [] t87636 = true := by
  decide +kernel
def t87635 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730839478c41852082902),(2143,p 0x14948739c2108)] [])
theorem t87635_ok : checkTreeNode 11 72 10 [1,3,7,0,5,8,0,6,0,2] [9] [] t87635 = true := by
  decide +kernel
def t87634 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t87634_ok : checkTreeNode 11 72 10 [1,3,0,0,5,8,0,6,9,2] [7] [] t87634 = true := by
  decide +kernel
def t87633 : CertTree := (.dual 10 [(1,p 0x15292814938d2c418820c2),(1,p 0xa94940b1c318818c2)] [])
theorem t87633_ok : checkTreeNode 11 72 10 [1,3,0,0,5,8,9,6,0,2] [7] [] t87633 = true := by
  decide +kernel
def t87632 : CertTree := (.branch false t126819 [(2,t126820),(6,t126821),(8,t126822)])
theorem t87632_ok : checkTreeNode 11 72 10 [1,3,0,9,5,8,0,6,0,2] [7] [] t87632 = true := by
  dsimp only [t87632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126819_ok,t126820_ok,t126821_ok,t126822_ok]
  decide +kernel
def t87631 : CertTree := (.conflictDup 0 3 4 6)
theorem t87631_ok : checkTreeNode 11 72 10 [1,3,9,0,5,8,0,6,0,2] [7] [] t87631 = true := by
  decide +kernel
def t87630 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t87630_ok : checkTreeNode 11 72 10 [1,3,0,0,5,8,0,6,0,2] [9,7] [] t87630 = true := by
  decide +kernel
def t87629 : CertTree := (.dual 10000 [(3333,p 0x89a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t87629_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,0,6,9,2] [7] [] t87629 = true := by
  decide +kernel
def t87628 : CertTree := (.branch false t126815 [(2,t126816),(5,t126817),(8,t126818)])
theorem t87628_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,9,6,0,2] [7] [] t87628 = true := by
  dsimp only [t87628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126815_ok,t126816_ok,t126817_ok,t126818_ok]
  decide +kernel
def t87627 : CertTree := (.branch false t126811 [(2,t126812),(6,t126813),(8,t126814)])
theorem t87627_ok : checkTreeNode 11 72 10 [1,3,0,8,5,9,0,6,0,2] [7] [] t87627 = true := by
  dsimp only [t87627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126811_ok,t126812_ok,t126813_ok,t126814_ok]
  decide +kernel
def t87626 : CertTree := (.conflictDup 0 3 3 5)
theorem t87626_ok : checkTreeNode 11 72 10 [1,3,9,8,5,0,0,6,0,2] [7] [] t87626 = true := by
  decide +kernel
def t87625 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t87625_ok : checkTreeNode 11 72 10 [1,3,0,8,5,0,0,6,0,2] [9,7] [] t87625 = true := by
  decide +kernel
def t52620 : CertTree := (.advance 8 10 t87690)
theorem t52620_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,8,6,7,2] [] [] t52620 = true := by
  dsimp only [t52620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87690_ok]
  decide +kernel
def t52619 : CertTree := (.conflictDup 4 6 7 9)
theorem t52619_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,0,6,7,2] [] [] t52619 = true := by
  decide +kernel
def t52618 : CertTree := (.conflictDup 3 5 7 9)
theorem t52618_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,0,6,7,2] [] [] t52618 = true := by
  decide +kernel
def t52617 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t52617_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,0,6,7,2] [] [] t52617 = true := by
  decide +kernel
def t52616 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t52616_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,6,7,2] [8] [] t52616 = true := by
  decide +kernel
def t52615 : CertTree := (.branch false t87686 [(2,t87687),(3,t87688),(5,t87689)])
theorem t52615_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,7,6,8,2] [] [] t52615 = true := by
  dsimp only [t52615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87686_ok,t87687_ok,t87688_ok,t87689_ok]
  decide +kernel
def t52614 : CertTree := (.conflictDup 4 6 6 8)
theorem t52614_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,7,6,0,2] [] [] t52614 = true := by
  decide +kernel
def t52613 : CertTree := (.conflictDup 3 5 6 8)
theorem t52613_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,7,6,0,2] [] [] t52613 = true := by
  decide +kernel
def t52612 : CertTree := (.branch false t87682 [(3,t87683),(5,t87684),(8,t87685)])
theorem t52612_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,7,6,0,2] [] [] t52612 = true := by
  dsimp only [t52612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87682_ok,t87683_ok,t87684_ok,t87685_ok]
  decide +kernel
def t52611 : CertTree := (.branch false t87677 [(2,t87678),(3,t87679),(5,t87680),(8,t87681)])
theorem t52611_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,7,6,0,2] [8] [] t52611 = true := by
  dsimp only [t52611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87677_ok,t87678_ok,t87679_ok,t87680_ok,t87681_ok]
  decide +kernel
def t52610 : CertTree := (.branch false t87673 [(2,t87674),(3,t87675),(6,t87676)])
theorem t52610_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,0,6,8,2] [] [] t52610 = true := by
  dsimp only [t52610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87673_ok,t87674_ok,t87675_ok,t87676_ok]
  decide +kernel
def t52609 : CertTree := (.branch false t87669 [(2,t87670),(3,t87671),(8,t87672)])
theorem t52609_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,8,6,0,2] [] [] t52609 = true := by
  dsimp only [t52609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87669_ok,t87670_ok,t87671_ok,t87672_ok]
  decide +kernel
def t52608 : CertTree := (.branch false t87665 [(2,t87666),(6,t87667),(8,t87668)])
theorem t52608_ok : checkTreeNode 11 72 9 [1,3,0,8,5,7,0,6,0,2] [] [] t52608 = true := by
  dsimp only [t52608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87665_ok,t87666_ok,t87667_ok,t87668_ok]
  decide +kernel
def t52607 : CertTree := (.conflictDup 0 3 4 6)
theorem t52607_ok : checkTreeNode 11 72 9 [1,3,8,0,5,7,0,6,0,2] [] [] t52607 = true := by
  decide +kernel
def t52606 : CertTree := (.branch false t87660 [(2,t87661),(3,t87662),(6,t87663),(8,t87664)])
theorem t52606_ok : checkTreeNode 11 72 9 [1,3,0,0,5,7,0,6,0,2] [8] [] t52606 = true := by
  dsimp only [t52606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87660_ok,t87661_ok,t87662_ok,t87663_ok,t87664_ok]
  decide +kernel
def t52605 : CertTree := (.branch false t87656 [(2,t87657),(5,t87658),(6,t87659)])
theorem t52605_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,0,6,8,2] [] [] t52605 = true := by
  dsimp only [t52605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87656_ok,t87657_ok,t87658_ok,t87659_ok]
  decide +kernel
def t52604 : CertTree := (.branch false t87652 [(2,t87653),(5,t87654),(8,t87655)])
theorem t52604_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,8,6,0,2] [] [] t52604 = true := by
  dsimp only [t52604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87652_ok,t87653_ok,t87654_ok,t87655_ok]
  decide +kernel
def t52603 : CertTree := (.branch false t87648 [(2,t87649),(6,t87650),(8,t87651)])
theorem t52603_ok : checkTreeNode 11 72 9 [1,3,0,7,5,8,0,6,0,2] [] [] t52603 = true := by
  dsimp only [t52603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87648_ok,t87649_ok,t87650_ok,t87651_ok]
  decide +kernel
def t52602 : CertTree := (.conflictDup 0 3 3 5)
theorem t52602_ok : checkTreeNode 11 72 9 [1,3,8,7,5,0,0,6,0,2] [] [] t52602 = true := by
  decide +kernel
def t52601 : CertTree := (.branch false t87643 [(2,t87644),(5,t87645),(6,t87646),(8,t87647)])
theorem t52601_ok : checkTreeNode 11 72 9 [1,3,0,7,5,0,0,6,0,2] [8] [] t52601 = true := by
  dsimp only [t52601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87643_ok,t87644_ok,t87645_ok,t87646_ok,t87647_ok]
  decide +kernel
def t52600 : CertTree := (.conflictDup 1 3 8 10)
theorem t52600_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,0,6,8,2] [] [] t52600 = true := by
  decide +kernel
def t52599 : CertTree := (.branch false t87639 [(3,t87640),(5,t87641),(8,t87642)])
theorem t52599_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,8,6,0,2] [] [] t52599 = true := by
  dsimp only [t52599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87639_ok,t87640_ok,t87641_ok,t87642_ok]
  decide +kernel
def t52598 : CertTree := (.branch false t87635 [(3,t87636),(6,t87637),(8,t87638)])
theorem t52598_ok : checkTreeNode 11 72 9 [1,3,7,0,5,8,0,6,0,2] [] [] t52598 = true := by
  dsimp only [t52598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87635_ok,t87636_ok,t87637_ok,t87638_ok]
  decide +kernel
def t52597 : CertTree := (.dual 10 [(1,p 0xa9494154473143188),(1,p 0xa9494113c63143188)] [])
theorem t52597_ok : checkTreeNode 11 72 9 [1,3,7,8,5,0,0,6,0,2] [] [] t52597 = true := by
  decide +kernel
def t52596 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t52596_ok : checkTreeNode 11 72 9 [1,3,7,0,5,0,0,6,0,2] [8] [] t52596 = true := by
  decide +kernel
def t52595 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t52595_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,6,8,2] [7] [] t52595 = true := by
  decide +kernel
def t52594 : CertTree := (.dual 10003 [(667,p 0xa94940a49c890628f2c518828c2),(1333,p 0x54a4a078c628b1c318818c2),(667,p 0x1294863182108)] [])
theorem t52594_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,8,6,0,2] [7] [] t52594 = true := by
  decide +kernel
def t52593 : CertTree := (.branch false t87630 [(2,t87631),(3,t87632),(6,t87633),(8,t87634)])
theorem t52593_ok : checkTreeNode 11 72 9 [1,3,0,0,5,8,0,6,0,2] [7] [] t52593 = true := by
  dsimp only [t52593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87630_ok,t87631_ok,t87632_ok,t87633_ok,t87634_ok]
  decide +kernel
def t52592 : CertTree := (.branch false t87625 [(2,t87626),(5,t87627),(6,t87628),(8,t87629)])
theorem t52592_ok : checkTreeNode 11 72 9 [1,3,0,8,5,0,0,6,0,2] [7] [] t52592 = true := by
  dsimp only [t52592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87625_ok,t87626_ok,t87627_ok,t87628_ok,t87629_ok]
  decide +kernel
def t52591 : CertTree := (.dual 8 [(1,p 0xa94941544731468a41842082102),(1,p 0x14948f3463142108)] [])
theorem t52591_ok : checkTreeNode 11 72 9 [1,3,8,0,5,0,0,6,0,2] [7] [] t52591 = true := by
  decide +kernel
def t52590 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t52590_ok : checkTreeNode 11 72 9 [1,3,0,0,5,0,0,6,0,2] [8,7] [] t52590 = true := by
  decide +kernel
def t26932 : CertTree := (.branch false t52616 [(2,t52617),(3,t52618),(5,t52619),(6,t52620)])
theorem t26932_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,6,7,2] [] [] t26932 = true := by
  dsimp only [t26932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52616_ok,t52617_ok,t52618_ok,t52619_ok,t52620_ok]
  decide +kernel
def t26931 : CertTree := (.branch false t52611 [(2,t52612),(3,t52613),(5,t52614),(8,t52615)])
theorem t26931_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,7,6,0,2] [] [] t26931 = true := by
  dsimp only [t26931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52611_ok,t52612_ok,t52613_ok,t52614_ok,t52615_ok]
  decide +kernel
def t26930 : CertTree := (.branch false t52606 [(2,t52607),(3,t52608),(6,t52609),(8,t52610)])
theorem t26930_ok : checkTreeNode 11 72 8 [1,3,0,0,5,7,0,6,0,2] [] [] t26930 = true := by
  dsimp only [t26930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52606_ok,t52607_ok,t52608_ok,t52609_ok,t52610_ok]
  decide +kernel
def t26929 : CertTree := (.branch false t52601 [(2,t52602),(5,t52603),(6,t52604),(8,t52605)])
theorem t26929_ok : checkTreeNode 11 72 8 [1,3,0,7,5,0,0,6,0,2] [] [] t26929 = true := by
  dsimp only [t26929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52601_ok,t52602_ok,t52603_ok,t52604_ok,t52605_ok]
  decide +kernel
def t26928 : CertTree := (.branch false t52596 [(3,t52597),(5,t52598),(6,t52599),(8,t52600)])
theorem t26928_ok : checkTreeNode 11 72 8 [1,3,7,0,5,0,0,6,0,2] [] [] t26928 = true := by
  dsimp only [t26928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52596_ok,t52597_ok,t52598_ok,t52599_ok,t52600_ok]
  decide +kernel
def t26927 : CertTree := (.branch false t52590 [(2,t52591),(3,t52592),(5,t52593),(6,t52594),(8,t52595)])
theorem t26927_ok : checkTreeNode 11 72 8 [1,3,0,0,5,0,0,6,0,2] [7] [] t26927 = true := by
  dsimp only [t26927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52590_ok,t52591_ok,t52592_ok,t52593_ok,t52594_ok,t52595_ok]
  decide +kernel
def t11078 : CertTree := (.branch false t26927 [(2,t26928),(3,t26929),(5,t26930),(6,t26931),(8,t26932)])
theorem t11078_ok : checkTreeNode 11 72 7 [1,3,0,0,5,0,0,6,0,2] [] [] t11078 = true := by
  dsimp only [t11078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26927_ok,t26928_ok,t26929_ok,t26930_ok,t26931_ok,t26932_ok]
  decide +kernel
end Pure11L72
