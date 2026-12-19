import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209957 : CertTree := (.conflictDup 2 4 8 10)
theorem t209957_ok : checkTreeNode 12 85 16 [2,1,13,8,9,11,7,5,15,6,4] [] [] t209957 = true := by
  decide +kernel
def t209956 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209956_ok : checkTreeNode 12 85 16 [2,1,13,8,9,11,7,5,0,6,4] [15] [] t209956 = true := by
  decide +kernel
def t207100 : CertTree := (.branch false t209956 [(8,t209957)])
theorem t207100_ok : checkTreeNode 12 85 15 [2,1,13,8,9,11,7,5,0,6,4] [] [] t207100 = true := by
  dsimp only [t207100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209956_ok,t209957_ok]
  decide +kernel
def t198863 : CertTree := (.conflictDup 3 5 8 10)
theorem t198863_ok : checkTreeNode 12 85 14 [2,1,0,11,8,9,7,5,13,6,4] [] [] t198863 = true := by
  decide +kernel
def t198862 : CertTree := (.conflictDup 0 3 5 7)
theorem t198862_ok : checkTreeNode 12 85 14 [2,1,13,11,8,9,7,5,0,6,4] [] [] t198862 = true := by
  decide +kernel
def t198861 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198861_ok : checkTreeNode 12 85 14 [2,1,0,11,8,9,7,5,0,6,4] [13] [] t198861 = true := by
  decide +kernel
def t198860 : CertTree := (.conflictDup 5 8 8 11)
theorem t198860_ok : checkTreeNode 12 85 14 [2,1,0,9,8,11,7,5,13,6,4] [] [] t198860 = true := by
  decide +kernel
def t198859 : CertTree := (.conflictDup 1 4 5 8)
theorem t198859_ok : checkTreeNode 12 85 14 [2,1,13,9,8,11,7,5,0,6,4] [] [] t198859 = true := by
  decide +kernel
def t198858 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198858_ok : checkTreeNode 12 85 14 [2,1,0,9,8,11,7,5,0,6,4] [13] [] t198858 = true := by
  decide +kernel
def t198857 : CertTree := (.conflictDup 3 5 8 10)
theorem t198857_ok : checkTreeNode 12 85 14 [2,1,0,8,11,9,7,5,13,6,4] [] [] t198857 = true := by
  decide +kernel
def t198856 : CertTree := (.conflictDup 2 4 5 8)
theorem t198856_ok : checkTreeNode 12 85 14 [2,1,13,8,11,9,7,5,0,6,4] [] [] t198856 = true := by
  decide +kernel
def t198855 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198855_ok : checkTreeNode 12 85 14 [2,1,0,8,11,9,7,5,0,6,4] [13] [] t198855 = true := by
  decide +kernel
def t198854 : CertTree := (.conflictDup 5 8 8 11)
theorem t198854_ok : checkTreeNode 12 85 14 [2,1,0,8,9,11,7,5,13,6,4] [] [] t198854 = true := by
  decide +kernel
def t198853 : CertTree := (.advance 1 3 t207100)
theorem t198853_ok : checkTreeNode 12 85 14 [2,1,13,8,9,11,7,5,0,6,4] [] [] t198853 = true := by
  dsimp only [t198853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207100_ok]
  decide +kernel
def t198852 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198852_ok : checkTreeNode 12 85 14 [2,1,0,8,9,11,7,5,0,6,4] [13] [] t198852 = true := by
  decide +kernel
def t180555 : CertTree := (.branch false t198861 [(2,t198862),(8,t198863)])
theorem t180555_ok : checkTreeNode 12 85 13 [2,1,0,11,8,9,7,5,0,6,4] [] [] t180555 = true := by
  dsimp only [t180555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198861_ok,t198862_ok,t198863_ok]
  decide +kernel
def t180554 : CertTree := (.branch false t198858 [(2,t198859),(8,t198860)])
theorem t180554_ok : checkTreeNode 12 85 13 [2,1,0,9,8,11,7,5,0,6,4] [] [] t180554 = true := by
  dsimp only [t180554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198858_ok,t198859_ok,t198860_ok]
  decide +kernel
def t180553 : CertTree := (.branch false t198855 [(2,t198856),(8,t198857)])
theorem t180553_ok : checkTreeNode 12 85 13 [2,1,0,8,11,9,7,5,0,6,4] [] [] t180553 = true := by
  dsimp only [t180553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198855_ok,t198856_ok,t198857_ok]
  decide +kernel
def t180552 : CertTree := (.branch false t198852 [(2,t198853),(8,t198854)])
theorem t180552_ok : checkTreeNode 12 85 13 [2,1,0,8,9,11,7,5,0,6,4] [] [] t180552 = true := by
  dsimp only [t180552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198852_ok,t198853_ok,t198854_ok]
  decide +kernel
def t180551 : CertTree := (.conflictDup 3 6 6 9)
theorem t180551_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,9,5,12,6,4] [] [] t180551 = true := by
  decide +kernel
def t180550 : CertTree := (.conflictDup 1 4 4 7)
theorem t180550_ok : checkTreeNode 12 85 13 [2,1,12,11,8,7,9,5,0,6,4] [] [] t180550 = true := by
  decide +kernel
def t180549 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180549_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,9,5,0,6,4] [12] [] t180549 = true := by
  decide +kernel
def t180548 : CertTree := (.conflictDup 5 7 8 10)
theorem t180548_ok : checkTreeNode 12 85 13 [2,1,0,9,8,7,11,5,12,6,4] [] [] t180548 = true := by
  decide +kernel
def t180547 : CertTree := (.conflictDup 0 3 4 6)
theorem t180547_ok : checkTreeNode 12 85 13 [2,1,12,9,8,7,11,5,0,6,4] [] [] t180547 = true := by
  decide +kernel
def t180546 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180546_ok : checkTreeNode 12 85 13 [2,1,0,9,8,7,11,5,0,6,4] [12] [] t180546 = true := by
  decide +kernel
def t180545 : CertTree := (.conflictDup 4 6 8 10)
theorem t180545_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,9,5,12,6,4] [] [] t180545 = true := by
  decide +kernel
def t180544 : CertTree := (.conflictDup 1 4 5 8)
theorem t180544_ok : checkTreeNode 12 85 13 [2,1,12,8,11,7,9,5,0,6,4] [] [] t180544 = true := by
  decide +kernel
def t180543 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180543_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,9,5,0,6,4] [12] [] t180543 = true := by
  decide +kernel
def t180542 : CertTree := (.conflictDup 5 8 8 11)
theorem t180542_ok : checkTreeNode 12 85 13 [2,1,0,11,7,9,8,5,12,6,4] [] [] t180542 = true := by
  decide +kernel
def t180541 : CertTree := (.conflictDup 1 3 6 8)
theorem t180541_ok : checkTreeNode 12 85 13 [2,1,12,11,7,9,8,5,0,6,4] [] [] t180541 = true := by
  decide +kernel
def t180540 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180540_ok : checkTreeNode 12 85 13 [2,1,0,11,7,9,8,5,0,6,4] [12] [] t180540 = true := by
  decide +kernel
def t180539 : CertTree := (.conflictDup 4 6 8 10)
theorem t180539_ok : checkTreeNode 12 85 13 [2,1,0,9,7,11,8,5,12,6,4] [] [] t180539 = true := by
  decide +kernel
def t180538 : CertTree := (.conflictDup 1 3 6 8)
theorem t180538_ok : checkTreeNode 12 85 13 [2,1,12,9,7,11,8,5,0,6,4] [] [] t180538 = true := by
  decide +kernel
def t180537 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180537_ok : checkTreeNode 12 85 13 [2,1,0,9,7,11,8,5,0,6,4] [12] [] t180537 = true := by
  decide +kernel
def t180536 : CertTree := (.conflictDup 5 8 8 11)
theorem t180536_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,9,5,12,6,4] [] [] t180536 = true := by
  decide +kernel
def t180535 : CertTree := (.conflictDup 1 4 4 7)
theorem t180535_ok : checkTreeNode 12 85 13 [2,1,12,11,7,8,9,5,0,6,4] [] [] t180535 = true := by
  decide +kernel
def t180534 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180534_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,9,5,0,6,4] [12] [] t180534 = true := by
  decide +kernel
def t180533 : CertTree := (.conflictDup 4 6 8 10)
theorem t180533_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,9,5,12,6,4] [] [] t180533 = true := by
  decide +kernel
def t180532 : CertTree := (.conflictDup 2 4 5 7)
theorem t180532_ok : checkTreeNode 12 85 13 [2,1,12,8,7,11,9,5,0,6,4] [] [] t180532 = true := by
  decide +kernel
def t180531 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180531_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,9,5,0,6,4] [12] [] t180531 = true := by
  decide +kernel
def t180530 : CertTree := (.conflictDup 5 8 8 11)
theorem t180530_ok : checkTreeNode 12 85 13 [2,1,0,7,11,9,8,5,12,6,4] [] [] t180530 = true := by
  decide +kernel
def t180529 : CertTree := (.conflictDup 1 3 6 8)
theorem t180529_ok : checkTreeNode 12 85 13 [2,1,12,7,11,9,8,5,0,6,4] [] [] t180529 = true := by
  decide +kernel
def t180528 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180528_ok : checkTreeNode 12 85 13 [2,1,0,7,11,9,8,5,0,6,4] [12] [] t180528 = true := by
  decide +kernel
def t180527 : CertTree := (.conflictDup 3 6 7 11)
theorem t180527_ok : checkTreeNode 12 85 13 [2,1,0,7,9,11,8,5,12,6,4] [] [] t180527 = true := by
  decide +kernel
def t180526 : CertTree := (.conflictDup 1 3 6 8)
theorem t180526_ok : checkTreeNode 12 85 13 [2,1,12,7,9,11,8,5,0,6,4] [] [] t180526 = true := by
  decide +kernel
def t180525 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180525_ok : checkTreeNode 12 85 13 [2,1,0,7,9,11,8,5,0,6,4] [12] [] t180525 = true := by
  decide +kernel
def t180524 : CertTree := (.conflictDup 5 8 8 11)
theorem t180524_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,9,5,12,6,4] [] [] t180524 = true := by
  decide +kernel
def t180523 : CertTree := (.conflictDup 0 4 5 8)
theorem t180523_ok : checkTreeNode 12 85 13 [2,1,12,7,11,8,9,5,0,6,4] [] [] t180523 = true := by
  decide +kernel
def t180522 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180522_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,9,5,0,6,4] [12] [] t180522 = true := by
  decide +kernel
def t180521 : CertTree := (.conflictDup 3 6 6 9)
theorem t180521_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,9,5,12,6,4] [] [] t180521 = true := by
  decide +kernel
def t180520 : CertTree := (.conflictDup 1 4 5 7)
theorem t180520_ok : checkTreeNode 12 85 13 [2,1,12,7,8,11,9,5,0,6,4] [] [] t180520 = true := by
  decide +kernel
def t180519 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180519_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,9,5,0,6,4] [12] [] t180519 = true := by
  decide +kernel
def t180518 : CertTree := (.conflictDup 4 6 7 9)
theorem t180518_ok : checkTreeNode 12 85 13 [2,1,0,7,8,9,11,5,12,6,4] [] [] t180518 = true := by
  decide +kernel
def t180517 : CertTree := (.conflictDup 1 4 5 7)
theorem t180517_ok : checkTreeNode 12 85 13 [2,1,12,7,8,9,11,5,0,6,4] [] [] t180517 = true := by
  decide +kernel
def t180516 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180516_ok : checkTreeNode 12 85 13 [2,1,0,7,8,9,11,5,0,6,4] [12] [] t180516 = true := by
  decide +kernel
def t149168 : CertTree := (.conflictDup 4 6 8 10)
theorem t149168_ok : checkTreeNode 12 85 12 [2,1,0,0,9,8,7,5,11,6,4] [] [] t149168 = true := by
  decide +kernel
def t149167 : CertTree := (.conflictDup 3 5 5 8)
theorem t149167_ok : checkTreeNode 12 85 12 [2,1,0,11,9,8,7,5,0,6,4] [] [] t149167 = true := by
  decide +kernel
def t149166 : CertTree := (.conflictDup 1 3 6 8)
theorem t149166_ok : checkTreeNode 12 85 12 [2,1,11,0,9,8,7,5,0,6,4] [] [] t149166 = true := by
  decide +kernel
def t149165 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149165_ok : checkTreeNode 12 85 12 [2,1,0,0,9,8,7,5,0,6,4] [11] [] t149165 = true := by
  decide +kernel
def t149164 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t149164_ok : checkTreeNode 12 85 12 [2,1,0,9,0,8,7,5,11,6,4] [] [] t149164 = true := by
  decide +kernel
def t149163 : CertTree := (.conflictDup 3 5 5 8)
theorem t149163_ok : checkTreeNode 12 85 12 [2,1,0,9,11,8,7,5,0,6,4] [] [] t149163 = true := by
  decide +kernel
def t149162 : CertTree := (.conflictDup 1 3 6 8)
theorem t149162_ok : checkTreeNode 12 85 12 [2,1,11,9,0,8,7,5,0,6,4] [] [] t149162 = true := by
  decide +kernel
def t149161 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149161_ok : checkTreeNode 12 85 12 [2,1,0,9,0,8,7,5,0,6,4] [11] [] t149161 = true := by
  decide +kernel
def t149160 : CertTree := (.conflictDup 5 8 8 11)
theorem t149160_ok : checkTreeNode 12 85 12 [2,1,0,0,8,9,7,5,11,6,4] [] [] t149160 = true := by
  decide +kernel
def t149159 : CertTree := (.advance 6 8 t180555)
theorem t149159_ok : checkTreeNode 12 85 12 [2,1,0,11,8,9,7,5,0,6,4] [] [] t149159 = true := by
  dsimp only [t149159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180555_ok]
  decide +kernel
def t149158 : CertTree := (.conflictDup 1 3 6 8)
theorem t149158_ok : checkTreeNode 12 85 12 [2,1,11,0,8,9,7,5,0,6,4] [] [] t149158 = true := by
  decide +kernel
def t149157 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149157_ok : checkTreeNode 12 85 12 [2,1,0,0,8,9,7,5,0,6,4] [11] [] t149157 = true := by
  decide +kernel
def t149156 : CertTree := (.conflictDup 3 5 8 10)
theorem t149156_ok : checkTreeNode 12 85 12 [2,1,0,9,8,0,7,5,11,6,4] [] [] t149156 = true := by
  decide +kernel
def t149155 : CertTree := (.advance 6 8 t180554)
theorem t149155_ok : checkTreeNode 12 85 12 [2,1,0,9,8,11,7,5,0,6,4] [] [] t149155 = true := by
  dsimp only [t149155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180554_ok]
  decide +kernel
def t149154 : CertTree := (.conflictDup 1 3 6 8)
theorem t149154_ok : checkTreeNode 12 85 12 [2,1,11,9,8,0,7,5,0,6,4] [] [] t149154 = true := by
  decide +kernel
def t149153 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149153_ok : checkTreeNode 12 85 12 [2,1,0,9,8,0,7,5,0,6,4] [11] [] t149153 = true := by
  decide +kernel
def t149152 : CertTree := (.conflictDup 5 8 8 11)
theorem t149152_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,7,5,11,6,4] [] [] t149152 = true := by
  decide +kernel
def t149151 : CertTree := (.advance 6 8 t180553)
theorem t149151_ok : checkTreeNode 12 85 12 [2,1,0,8,11,9,7,5,0,6,4] [] [] t149151 = true := by
  dsimp only [t149151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180553_ok]
  decide +kernel
def t149150 : CertTree := (.conflictDup 1 3 6 8)
theorem t149150_ok : checkTreeNode 12 85 12 [2,1,11,8,0,9,7,5,0,6,4] [] [] t149150 = true := by
  decide +kernel
def t149149 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149149_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,7,5,0,6,4] [11] [] t149149 = true := by
  decide +kernel
def t149148 : CertTree := (.conflictDup 3 5 8 10)
theorem t149148_ok : checkTreeNode 12 85 12 [2,1,0,8,9,0,7,5,11,6,4] [] [] t149148 = true := by
  decide +kernel
def t149147 : CertTree := (.advance 6 8 t180552)
theorem t149147_ok : checkTreeNode 12 85 12 [2,1,0,8,9,11,7,5,0,6,4] [] [] t149147 = true := by
  dsimp only [t149147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180552_ok]
  decide +kernel
def t149146 : CertTree := (.conflictDup 1 3 6 8)
theorem t149146_ok : checkTreeNode 12 85 12 [2,1,11,8,9,0,7,5,0,6,4] [] [] t149146 = true := by
  decide +kernel
def t149145 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149145_ok : checkTreeNode 12 85 12 [2,1,0,8,9,0,7,5,0,6,4] [11] [] t149145 = true := by
  decide +kernel
def t149144 : CertTree := (.conflictDup 4 6 7 9)
theorem t149144_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,8,5,11,6,4] [] [] t149144 = true := by
  decide +kernel
def t149143 : CertTree := (.conflictDup 3 5 5 8)
theorem t149143_ok : checkTreeNode 12 85 12 [2,1,0,11,9,7,8,5,0,6,4] [] [] t149143 = true := by
  decide +kernel
def t149142 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t149142_ok : checkTreeNode 12 85 12 [2,1,11,0,9,7,8,5,0,6,4] [] [] t149142 = true := by
  decide +kernel
def t149141 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149141_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,8,5,0,6,4] [11] [] t149141 = true := by
  decide +kernel
def t149140 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t149140_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,8,5,11,6,4] [] [] t149140 = true := by
  decide +kernel
def t149139 : CertTree := (.conflictDup 3 5 5 8)
theorem t149139_ok : checkTreeNode 12 85 12 [2,1,0,9,11,7,8,5,0,6,4] [] [] t149139 = true := by
  decide +kernel
def t149138 : CertTree := (.conflictDup 2 4 5 8)
theorem t149138_ok : checkTreeNode 12 85 12 [2,1,11,9,0,7,8,5,0,6,4] [] [] t149138 = true := by
  decide +kernel
def t149137 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149137_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,8,5,0,6,4] [11] [] t149137 = true := by
  decide +kernel
def t149136 : CertTree := (.conflictDup 5 8 8 11)
theorem t149136_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,9,5,11,6,4] [] [] t149136 = true := by
  decide +kernel
def t149135 : CertTree := (.branch false t180549 [(2,t180550),(8,t180551)])
theorem t149135_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,9,5,0,6,4] [] [] t149135 = true := by
  dsimp only [t149135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180549_ok,t180550_ok,t180551_ok]
  decide +kernel
def t149134 : CertTree := (.conflictDup 0 3 6 8)
theorem t149134_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,9,5,0,6,4] [] [] t149134 = true := by
  decide +kernel
def t149133 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149133_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,9,5,0,6,4] [11] [] t149133 = true := by
  decide +kernel
def t149132 : CertTree := (.conflictDup 3 5 8 10)
theorem t149132_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,0,5,11,6,4] [] [] t149132 = true := by
  decide +kernel
def t149131 : CertTree := (.branch false t180546 [(2,t180547),(8,t180548)])
theorem t149131_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,11,5,0,6,4] [] [] t149131 = true := by
  dsimp only [t149131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180546_ok,t180547_ok,t180548_ok]
  decide +kernel
def t149130 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t149130_ok : checkTreeNode 12 85 12 [2,1,11,9,8,7,0,5,0,6,4] [] [] t149130 = true := by
  decide +kernel
def t149129 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149129_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,0,5,0,6,4] [11] [] t149129 = true := by
  decide +kernel
def t149128 : CertTree := (.conflictDup 5 8 8 11)
theorem t149128_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,9,5,11,6,4] [] [] t149128 = true := by
  decide +kernel
def t149127 : CertTree := (.branch false t180543 [(2,t180544),(8,t180545)])
theorem t149127_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,9,5,0,6,4] [] [] t149127 = true := by
  dsimp only [t149127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180543_ok,t180544_ok,t180545_ok]
  decide +kernel
def t149126 : CertTree := (.conflictDup 0 3 6 8)
theorem t149126_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,9,5,0,6,4] [] [] t149126 = true := by
  decide +kernel
def t149125 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149125_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,9,5,0,6,4] [11] [] t149125 = true := by
  decide +kernel
def t149124 : CertTree := (.conflictDup 3 5 8 10)
theorem t149124_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,0,5,11,6,4] [] [] t149124 = true := by
  decide +kernel
def t149123 : CertTree := (.conflictDup 4 6 6 8)
theorem t149123_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,11,5,0,6,4] [] [] t149123 = true := by
  decide +kernel
def t149122 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t149122_ok : checkTreeNode 12 85 12 [2,1,11,8,9,7,0,5,0,6,4] [] [] t149122 = true := by
  decide +kernel
def t149121 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149121_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,0,5,0,6,4] [11] [] t149121 = true := by
  decide +kernel
def t149120 : CertTree := (.conflictDup 3 5 6 8)
theorem t149120_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,11,5,8,6,4] [] [] t149120 = true := by
  decide +kernel
def t149119 : CertTree := (.conflictDup 4 6 8 11)
theorem t149119_ok : checkTreeNode 12 85 12 [2,1,0,9,7,11,0,5,8,6,4] [] [] t149119 = true := by
  decide +kernel
def t149118 : CertTree := (.conflictDup 0 3 8 10)
theorem t149118_ok : checkTreeNode 12 85 12 [2,1,11,9,7,0,0,5,8,6,4] [] [] t149118 = true := by
  decide +kernel
def t149117 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149117_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,0,5,8,6,4] [11] [] t149117 = true := by
  decide +kernel
def t149116 : CertTree := (.conflictDup 5 7 8 10)
theorem t149116_ok : checkTreeNode 12 85 12 [2,1,0,0,7,9,8,5,11,6,4] [] [] t149116 = true := by
  decide +kernel
def t149115 : CertTree := (.branch false t180540 [(2,t180541),(8,t180542)])
theorem t149115_ok : checkTreeNode 12 85 12 [2,1,0,11,7,9,8,5,0,6,4] [] [] t149115 = true := by
  dsimp only [t149115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180540_ok,t180541_ok,t180542_ok]
  decide +kernel
def t149114 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t149114_ok : checkTreeNode 12 85 12 [2,1,11,0,7,9,8,5,0,6,4] [] [] t149114 = true := by
  decide +kernel
def t149113 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149113_ok : checkTreeNode 12 85 12 [2,1,0,0,7,9,8,5,0,6,4] [11] [] t149113 = true := by
  decide +kernel
def t149112 : CertTree := (.conflictDup 3 5 7 9)
theorem t149112_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,8,5,11,6,4] [] [] t149112 = true := by
  decide +kernel
def t149111 : CertTree := (.branch false t180537 [(2,t180538),(8,t180539)])
theorem t149111_ok : checkTreeNode 12 85 12 [2,1,0,9,7,11,8,5,0,6,4] [] [] t149111 = true := by
  dsimp only [t149111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180537_ok,t180538_ok,t180539_ok]
  decide +kernel
def t149110 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t149110_ok : checkTreeNode 12 85 12 [2,1,11,9,7,0,8,5,0,6,4] [] [] t149110 = true := by
  decide +kernel
def t149109 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149109_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,8,5,0,6,4] [11] [] t149109 = true := by
  decide +kernel
def t149108 : CertTree := (.conflictDup 5 7 8 10)
theorem t149108_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,9,5,11,6,4] [] [] t149108 = true := by
  decide +kernel
def t149107 : CertTree := (.branch false t180534 [(2,t180535),(8,t180536)])
theorem t149107_ok : checkTreeNode 12 85 12 [2,1,0,11,7,8,9,5,0,6,4] [] [] t149107 = true := by
  dsimp only [t149107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180534_ok,t180535_ok,t180536_ok]
  decide +kernel
def t149106 : CertTree := (.conflictDup 0 3 6 8)
theorem t149106_ok : checkTreeNode 12 85 12 [2,1,11,0,7,8,9,5,0,6,4] [] [] t149106 = true := by
  decide +kernel
def t149105 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149105_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,9,5,0,6,4] [11] [] t149105 = true := by
  decide +kernel
def t149104 : CertTree := (.conflictDup 3 5 7 9)
theorem t149104_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,0,5,11,6,4] [] [] t149104 = true := by
  decide +kernel
def t149103 : CertTree := (.conflictDup 3 5 6 8)
theorem t149103_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,11,5,0,6,4] [] [] t149103 = true := by
  decide +kernel
def t149102 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t149102_ok : checkTreeNode 12 85 12 [2,1,11,9,7,8,0,5,0,6,4] [] [] t149102 = true := by
  decide +kernel
def t149101 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149101_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,0,5,0,6,4] [11] [] t149101 = true := by
  decide +kernel
def t149100 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t149100_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,9,5,11,6,4] [] [] t149100 = true := by
  decide +kernel
def t149099 : CertTree := (.branch false t180531 [(2,t180532),(8,t180533)])
theorem t149099_ok : checkTreeNode 12 85 12 [2,1,0,8,7,11,9,5,0,6,4] [] [] t149099 = true := by
  dsimp only [t149099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180531_ok,t180532_ok,t180533_ok]
  decide +kernel
def t149098 : CertTree := (.conflictDup 0 3 6 8)
theorem t149098_ok : checkTreeNode 12 85 12 [2,1,11,8,7,0,9,5,0,6,4] [] [] t149098 = true := by
  decide +kernel
def t149097 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149097_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,9,5,0,6,4] [11] [] t149097 = true := by
  decide +kernel
def t149096 : CertTree := (.conflictDup 4 6 7 9)
theorem t149096_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,0,5,11,6,4] [] [] t149096 = true := by
  decide +kernel
def t149095 : CertTree := (.conflictDup 4 6 6 8)
theorem t149095_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,11,5,0,6,4] [] [] t149095 = true := by
  decide +kernel
def t149094 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t149094_ok : checkTreeNode 12 85 12 [2,1,11,8,7,9,0,5,0,6,4] [] [] t149094 = true := by
  decide +kernel
def t149093 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149093_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,0,5,0,6,4] [11] [] t149093 = true := by
  decide +kernel
def t149092 : CertTree := (.conflictDup 5 7 8 10)
theorem t149092_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,8,5,11,6,4] [] [] t149092 = true := by
  decide +kernel
def t149091 : CertTree := (.branch false t180528 [(2,t180529),(8,t180530)])
theorem t149091_ok : checkTreeNode 12 85 12 [2,1,0,7,11,9,8,5,0,6,4] [] [] t149091 = true := by
  dsimp only [t149091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180528_ok,t180529_ok,t180530_ok]
  decide +kernel
def t149090 : CertTree := (.dual 5 [(1,p 0x1729281a2948),(2,p 0x294a)] [])
theorem t149090_ok : checkTreeNode 12 85 12 [2,1,11,7,0,9,8,5,0,6,4] [] [] t149090 = true := by
  decide +kernel
def t149089 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149089_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,8,5,0,6,4] [11] [] t149089 = true := by
  decide +kernel
def t149088 : CertTree := (.conflictDup 3 5 7 9)
theorem t149088_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,8,5,11,6,4] [] [] t149088 = true := by
  decide +kernel
def t149087 : CertTree := (.branch false t180525 [(2,t180526),(8,t180527)])
theorem t149087_ok : checkTreeNode 12 85 12 [2,1,0,7,9,11,8,5,0,6,4] [] [] t149087 = true := by
  dsimp only [t149087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180525_ok,t180526_ok,t180527_ok]
  decide +kernel
def t149086 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t149086_ok : checkTreeNode 12 85 12 [2,1,11,7,9,0,8,5,0,6,4] [] [] t149086 = true := by
  decide +kernel
def t149085 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149085_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,8,5,0,6,4] [11] [] t149085 = true := by
  decide +kernel
def t149084 : CertTree := (.conflictDup 5 7 8 10)
theorem t149084_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,9,5,11,6,4] [] [] t149084 = true := by
  decide +kernel
def t149083 : CertTree := (.branch false t180522 [(2,t180523),(8,t180524)])
theorem t149083_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,9,5,0,6,4] [] [] t149083 = true := by
  dsimp only [t149083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180522_ok,t180523_ok,t180524_ok]
  decide +kernel
def t149082 : CertTree := (.conflictDup 0 3 6 8)
theorem t149082_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,9,5,0,6,4] [] [] t149082 = true := by
  decide +kernel
def t149081 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149081_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,9,5,0,6,4] [11] [] t149081 = true := by
  decide +kernel
def t149080 : CertTree := (.conflictDup 4 6 8 10)
theorem t149080_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,0,5,11,6,4] [] [] t149080 = true := by
  decide +kernel
def t149079 : CertTree := (.conflictDup 3 5 6 8)
theorem t149079_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,11,5,0,6,4] [] [] t149079 = true := by
  decide +kernel
def t149078 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t149078_ok : checkTreeNode 12 85 12 [2,1,11,7,9,8,0,5,0,6,4] [] [] t149078 = true := by
  decide +kernel
def t149077 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149077_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,0,5,0,6,4] [11] [] t149077 = true := by
  decide +kernel
def t149076 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t149076_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,9,5,11,6,4] [] [] t149076 = true := by
  decide +kernel
def t149075 : CertTree := (.branch false t180519 [(2,t180520),(8,t180521)])
theorem t149075_ok : checkTreeNode 12 85 12 [2,1,0,7,8,11,9,5,0,6,4] [] [] t149075 = true := by
  dsimp only [t149075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180519_ok,t180520_ok,t180521_ok]
  decide +kernel
def t149074 : CertTree := (.conflictDup 0 3 6 8)
theorem t149074_ok : checkTreeNode 12 85 12 [2,1,11,7,8,0,9,5,0,6,4] [] [] t149074 = true := by
  decide +kernel
def t149073 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149073_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,9,5,0,6,4] [11] [] t149073 = true := by
  decide +kernel
def t149072 : CertTree := (.conflictDup 4 6 8 10)
theorem t149072_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,0,5,11,6,4] [] [] t149072 = true := by
  decide +kernel
def t149071 : CertTree := (.branch false t180516 [(2,t180517),(8,t180518)])
theorem t149071_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,11,5,0,6,4] [] [] t149071 = true := by
  dsimp only [t149071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180516_ok,t180517_ok,t180518_ok]
  decide +kernel
def t149070 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t149070_ok : checkTreeNode 12 85 12 [2,1,11,7,8,9,0,5,0,6,4] [] [] t149070 = true := by
  decide +kernel
def t149069 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149069_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,0,5,0,6,4] [11] [] t149069 = true := by
  decide +kernel
def t109820 : CertTree := (.branch false t149165 [(2,t149166),(3,t149167),(8,t149168)])
theorem t109820_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,7,5,0,6,4] [] [] t109820 = true := by
  dsimp only [t109820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149165_ok,t149166_ok,t149167_ok,t149168_ok]
  decide +kernel
def t109819 : CertTree := (.branch false t149161 [(2,t149162),(4,t149163),(8,t149164)])
theorem t109819_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,7,5,0,6,4] [] [] t109819 = true := by
  dsimp only [t109819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149161_ok,t149162_ok,t149163_ok,t149164_ok]
  decide +kernel
def t109818 : CertTree := (.branch false t149157 [(2,t149158),(3,t149159),(8,t149160)])
theorem t109818_ok : checkTreeNode 12 85 11 [2,1,0,0,8,9,7,5,0,6,4] [] [] t109818 = true := by
  dsimp only [t109818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149157_ok,t149158_ok,t149159_ok,t149160_ok]
  decide +kernel
def t109817 : CertTree := (.branch false t149153 [(2,t149154),(5,t149155),(8,t149156)])
theorem t109817_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,7,5,0,6,4] [] [] t109817 = true := by
  dsimp only [t109817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149153_ok,t149154_ok,t149155_ok,t149156_ok]
  decide +kernel
def t109816 : CertTree := (.branch false t149149 [(2,t149150),(4,t149151),(8,t149152)])
theorem t109816_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,7,5,0,6,4] [] [] t109816 = true := by
  dsimp only [t109816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149149_ok,t149150_ok,t149151_ok,t149152_ok]
  decide +kernel
def t109815 : CertTree := (.branch false t149145 [(2,t149146),(5,t149147),(8,t149148)])
theorem t109815_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,7,5,0,6,4] [] [] t109815 = true := by
  dsimp only [t109815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149145_ok,t149146_ok,t149147_ok,t149148_ok]
  decide +kernel
def t109814 : CertTree := (.branch false t149141 [(2,t149142),(3,t149143),(8,t149144)])
theorem t109814_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,8,5,0,6,4] [] [] t109814 = true := by
  dsimp only [t109814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149141_ok,t149142_ok,t149143_ok,t149144_ok]
  decide +kernel
def t109813 : CertTree := (.branch false t149137 [(2,t149138),(4,t149139),(8,t149140)])
theorem t109813_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,8,5,0,6,4] [] [] t109813 = true := by
  dsimp only [t109813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149137_ok,t149138_ok,t149139_ok,t149140_ok]
  decide +kernel
def t109812 : CertTree := (.branch false t149133 [(2,t149134),(3,t149135),(8,t149136)])
theorem t109812_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,9,5,0,6,4] [] [] t109812 = true := by
  dsimp only [t109812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149133_ok,t149134_ok,t149135_ok,t149136_ok]
  decide +kernel
def t109811 : CertTree := (.branch false t149129 [(2,t149130),(6,t149131),(8,t149132)])
theorem t109811_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,0,5,0,6,4] [] [] t109811 = true := by
  dsimp only [t109811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149129_ok,t149130_ok,t149131_ok,t149132_ok]
  decide +kernel
def t109810 : CertTree := (.branch false t149125 [(2,t149126),(4,t149127),(8,t149128)])
theorem t109810_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,9,5,0,6,4] [] [] t109810 = true := by
  dsimp only [t109810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149125_ok,t149126_ok,t149127_ok,t149128_ok]
  decide +kernel
def t109809 : CertTree := (.branch false t149121 [(2,t149122),(6,t149123),(8,t149124)])
theorem t109809_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,0,5,0,6,4] [] [] t109809 = true := by
  dsimp only [t109809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149121_ok,t149122_ok,t149123_ok,t149124_ok]
  decide +kernel
def t109808 : CertTree := (.branch false t149117 [(2,t149118),(5,t149119),(6,t149120)])
theorem t109808_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,0,5,8,6,4] [] [] t109808 = true := by
  dsimp only [t109808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149117_ok,t149118_ok,t149119_ok,t149120_ok]
  decide +kernel
def t109807 : CertTree := (.branch false t149113 [(2,t149114),(3,t149115),(8,t149116)])
theorem t109807_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,8,5,0,6,4] [] [] t109807 = true := by
  dsimp only [t109807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149113_ok,t149114_ok,t149115_ok,t149116_ok]
  decide +kernel
def t109806 : CertTree := (.branch false t149109 [(2,t149110),(5,t149111),(8,t149112)])
theorem t109806_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,8,5,0,6,4] [] [] t109806 = true := by
  dsimp only [t109806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149109_ok,t149110_ok,t149111_ok,t149112_ok]
  decide +kernel
def t109805 : CertTree := (.branch false t149105 [(2,t149106),(3,t149107),(8,t149108)])
theorem t109805_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,9,5,0,6,4] [] [] t109805 = true := by
  dsimp only [t109805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149105_ok,t149106_ok,t149107_ok,t149108_ok]
  decide +kernel
def t109804 : CertTree := (.branch false t149101 [(2,t149102),(6,t149103),(8,t149104)])
theorem t109804_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,5,0,6,4] [] [] t109804 = true := by
  dsimp only [t109804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149101_ok,t149102_ok,t149103_ok,t149104_ok]
  decide +kernel
def t109803 : CertTree := (.branch false t149097 [(2,t149098),(5,t149099),(8,t149100)])
theorem t109803_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,9,5,0,6,4] [] [] t109803 = true := by
  dsimp only [t109803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149097_ok,t149098_ok,t149099_ok,t149100_ok]
  decide +kernel
def t109802 : CertTree := (.branch false t149093 [(2,t149094),(6,t149095),(8,t149096)])
theorem t109802_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,0,5,0,6,4] [] [] t109802 = true := by
  dsimp only [t109802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149093_ok,t149094_ok,t149095_ok,t149096_ok]
  decide +kernel
def t109801 : CertTree := (.branch false t149089 [(2,t149090),(4,t149091),(8,t149092)])
theorem t109801_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,8,5,0,6,4] [] [] t109801 = true := by
  dsimp only [t109801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149089_ok,t149090_ok,t149091_ok,t149092_ok]
  decide +kernel
def t109800 : CertTree := (.branch false t149085 [(2,t149086),(5,t149087),(8,t149088)])
theorem t109800_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,8,5,0,6,4] [] [] t109800 = true := by
  dsimp only [t109800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149085_ok,t149086_ok,t149087_ok,t149088_ok]
  decide +kernel
def t109799 : CertTree := (.branch false t149081 [(2,t149082),(4,t149083),(8,t149084)])
theorem t109799_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,9,5,0,6,4] [] [] t109799 = true := by
  dsimp only [t109799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149081_ok,t149082_ok,t149083_ok,t149084_ok]
  decide +kernel
def t109798 : CertTree := (.branch false t149077 [(2,t149078),(6,t149079),(8,t149080)])
theorem t109798_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,0,5,0,6,4] [] [] t109798 = true := by
  dsimp only [t109798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149077_ok,t149078_ok,t149079_ok,t149080_ok]
  decide +kernel
def t109797 : CertTree := (.branch false t149073 [(2,t149074),(5,t149075),(8,t149076)])
theorem t109797_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,9,5,0,6,4] [] [] t109797 = true := by
  dsimp only [t109797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149073_ok,t149074_ok,t149075_ok,t149076_ok]
  decide +kernel
def t109796 : CertTree := (.branch false t149069 [(2,t149070),(6,t149071),(8,t149072)])
theorem t109796_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,0,5,0,6,4] [] [] t109796 = true := by
  dsimp only [t109796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149069_ok,t149070_ok,t149071_ok,t149072_ok]
  decide +kernel
def t72104 : CertTree := (.conflictDup 5 7 8 10)
theorem t72104_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,7,5,9,6,4] [] [] t72104 = true := by
  decide +kernel
def t72103 : CertTree := (.advance 9 11 t109820)
theorem t72103_ok : checkTreeNode 12 85 10 [2,1,0,0,9,8,7,5,0,6,4] [] [] t72103 = true := by
  dsimp only [t72103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109820_ok]
  decide +kernel
def t72102 : CertTree := (.advance 9 11 t109819)
theorem t72102_ok : checkTreeNode 12 85 10 [2,1,0,9,0,8,7,5,0,6,4] [] [] t72102 = true := by
  dsimp only [t72102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109819_ok]
  decide +kernel
def t72101 : CertTree := (.conflictDup 1 3 9 11)
theorem t72101_ok : checkTreeNode 12 85 10 [2,1,9,0,0,8,7,5,0,6,4] [] [] t72101 = true := by
  decide +kernel
def t72100 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t72100_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,7,5,0,6,4] [9] [] t72100 = true := by
  decide +kernel
def t72099 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72099_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,5,9,6,4] [] [] t72099 = true := by
  decide +kernel
def t72098 : CertTree := (.advance 9 11 t109818)
theorem t72098_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,7,5,0,6,4] [] [] t72098 = true := by
  dsimp only [t72098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109818_ok]
  decide +kernel
def t72097 : CertTree := (.advance 9 11 t109817)
theorem t72097_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,7,5,0,6,4] [] [] t72097 = true := by
  dsimp only [t72097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109817_ok]
  decide +kernel
def t72096 : CertTree := (.conflictDup 1 3 9 11)
theorem t72096_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,7,5,0,6,4] [] [] t72096 = true := by
  decide +kernel
def t72095 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72095_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,5,0,6,4] [9] [] t72095 = true := by
  decide +kernel
def t72094 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72094_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,5,9,6,4] [] [] t72094 = true := by
  decide +kernel
def t72093 : CertTree := (.advance 9 11 t109816)
theorem t72093_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,7,5,0,6,4] [] [] t72093 = true := by
  dsimp only [t72093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109816_ok]
  decide +kernel
def t72092 : CertTree := (.advance 9 11 t109815)
theorem t72092_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,7,5,0,6,4] [] [] t72092 = true := by
  dsimp only [t72092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109815_ok]
  decide +kernel
def t72091 : CertTree := (.conflictDup 1 3 9 11)
theorem t72091_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,7,5,0,6,4] [] [] t72091 = true := by
  decide +kernel
def t72090 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72090_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,5,0,6,4] [9] [] t72090 = true := by
  decide +kernel
def t72089 : CertTree := (.conflictDup 5 7 8 10)
theorem t72089_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,5,9,6,4] [] [] t72089 = true := by
  decide +kernel
def t72088 : CertTree := (.advance 9 11 t109814)
theorem t72088_ok : checkTreeNode 12 85 10 [2,1,0,0,9,7,8,5,0,6,4] [] [] t72088 = true := by
  dsimp only [t72088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109814_ok]
  decide +kernel
def t72087 : CertTree := (.advance 9 11 t109813)
theorem t72087_ok : checkTreeNode 12 85 10 [2,1,0,9,0,7,8,5,0,6,4] [] [] t72087 = true := by
  dsimp only [t72087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109813_ok]
  decide +kernel
def t72086 : CertTree := (.conflictDup 1 3 9 11)
theorem t72086_ok : checkTreeNode 12 85 10 [2,1,9,0,0,7,8,5,0,6,4] [] [] t72086 = true := by
  decide +kernel
def t72085 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t72085_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,5,0,6,4] [9] [] t72085 = true := by
  decide +kernel
def t72084 : CertTree := (.conflictDup 4 6 8 10)
theorem t72084_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,5,9,6,4] [] [] t72084 = true := by
  decide +kernel
def t72083 : CertTree := (.advance 9 11 t109812)
theorem t72083_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,9,5,0,6,4] [] [] t72083 = true := by
  dsimp only [t72083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109812_ok]
  decide +kernel
def t72082 : CertTree := (.advance 9 11 t109811)
theorem t72082_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,0,5,0,6,4] [] [] t72082 = true := by
  dsimp only [t72082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109811_ok]
  decide +kernel
def t72081 : CertTree := (.conflictDup 1 3 9 11)
theorem t72081_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,0,5,0,6,4] [] [] t72081 = true := by
  decide +kernel
def t72080 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72080_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,5,0,6,4] [9] [] t72080 = true := by
  decide +kernel
def t72079 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t72079_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,5,9,6,4] [] [] t72079 = true := by
  decide +kernel
def t72078 : CertTree := (.advance 9 11 t109810)
theorem t72078_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,9,5,0,6,4] [] [] t72078 = true := by
  dsimp only [t72078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109810_ok]
  decide +kernel
def t72077 : CertTree := (.advance 9 11 t109809)
theorem t72077_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,0,5,0,6,4] [] [] t72077 = true := by
  dsimp only [t72077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109809_ok]
  decide +kernel
def t72076 : CertTree := (.conflictDup 1 3 9 11)
theorem t72076_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,0,5,0,6,4] [] [] t72076 = true := by
  decide +kernel
def t72075 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72075_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,5,0,6,4] [9] [] t72075 = true := by
  decide +kernel
def t72074 : CertTree := (.conflictDup 6 8 8 10)
theorem t72074_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,9,5,8,6,4] [] [] t72074 = true := by
  decide +kernel
def t72073 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t72073_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,0,5,8,6,4] [] [] t72073 = true := by
  decide +kernel
def t72072 : CertTree := (.advance 9 11 t109808)
theorem t72072_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,0,5,8,6,4] [] [] t72072 = true := by
  dsimp only [t72072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109808_ok]
  decide +kernel
def t72071 : CertTree := (.conflictDup 1 3 9 11)
theorem t72071_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,0,5,8,6,4] [] [] t72071 = true := by
  decide +kernel
def t72070 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t72070_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,0,5,8,6,4] [9] [] t72070 = true := by
  decide +kernel
def t72069 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t72069_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,5,9,6,4] [] [] t72069 = true := by
  decide +kernel
def t72068 : CertTree := (.advance 9 11 t109807)
theorem t72068_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,8,5,0,6,4] [] [] t72068 = true := by
  dsimp only [t72068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109807_ok]
  decide +kernel
def t72067 : CertTree := (.advance 9 11 t109806)
theorem t72067_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,8,5,0,6,4] [] [] t72067 = true := by
  dsimp only [t72067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109806_ok]
  decide +kernel
def t72066 : CertTree := (.conflictDup 1 3 9 11)
theorem t72066_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,8,5,0,6,4] [] [] t72066 = true := by
  decide +kernel
def t72065 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72065_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,5,0,6,4] [9] [] t72065 = true := by
  decide +kernel
def t72064 : CertTree := (.conflictDup 4 6 8 10)
theorem t72064_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,5,9,6,4] [] [] t72064 = true := by
  decide +kernel
def t72063 : CertTree := (.advance 9 11 t109805)
theorem t72063_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,9,5,0,6,4] [] [] t72063 = true := by
  dsimp only [t72063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109805_ok]
  decide +kernel
def t72062 : CertTree := (.advance 9 11 t109804)
theorem t72062_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,0,5,0,6,4] [] [] t72062 = true := by
  dsimp only [t72062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109804_ok]
  decide +kernel
def t72061 : CertTree := (.conflictDup 1 3 9 11)
theorem t72061_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,0,5,0,6,4] [] [] t72061 = true := by
  decide +kernel
def t72060 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72060_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,5,0,6,4] [9] [] t72060 = true := by
  decide +kernel
def t72059 : CertTree := (.conflictDup 3 5 8 10)
theorem t72059_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,5,9,6,4] [] [] t72059 = true := by
  decide +kernel
def t72058 : CertTree := (.advance 9 11 t109803)
theorem t72058_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,9,5,0,6,4] [] [] t72058 = true := by
  dsimp only [t72058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109803_ok]
  decide +kernel
def t72057 : CertTree := (.advance 9 11 t109802)
theorem t72057_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,0,5,0,6,4] [] [] t72057 = true := by
  dsimp only [t72057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109802_ok]
  decide +kernel
def t72056 : CertTree := (.conflictDup 1 3 9 11)
theorem t72056_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,0,5,0,6,4] [] [] t72056 = true := by
  decide +kernel
def t72055 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t72055_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,5,0,6,4] [9] [] t72055 = true := by
  decide +kernel
def t72054 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t72054_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,5,9,6,4] [] [] t72054 = true := by
  decide +kernel
def t72053 : CertTree := (.advance 9 11 t109801)
theorem t72053_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,8,5,0,6,4] [] [] t72053 = true := by
  dsimp only [t72053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109801_ok]
  decide +kernel
def t72052 : CertTree := (.advance 9 11 t109800)
theorem t72052_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,8,5,0,6,4] [] [] t72052 = true := by
  dsimp only [t72052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109800_ok]
  decide +kernel
def t72051 : CertTree := (.conflictDup 1 3 9 11)
theorem t72051_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,8,5,0,6,4] [] [] t72051 = true := by
  decide +kernel
def t72050 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t72050_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,5,0,6,4] [9] [] t72050 = true := by
  decide +kernel
def t72049 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t72049_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,5,9,6,4] [] [] t72049 = true := by
  decide +kernel
def t72048 : CertTree := (.advance 9 11 t109799)
theorem t72048_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,9,5,0,6,4] [] [] t72048 = true := by
  dsimp only [t72048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109799_ok]
  decide +kernel
def t72047 : CertTree := (.advance 9 11 t109798)
theorem t72047_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,0,5,0,6,4] [] [] t72047 = true := by
  dsimp only [t72047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109798_ok]
  decide +kernel
def t72046 : CertTree := (.conflictDup 1 3 9 11)
theorem t72046_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,0,5,0,6,4] [] [] t72046 = true := by
  decide +kernel
def t72045 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72045_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,5,0,6,4] [9] [] t72045 = true := by
  decide +kernel
def t72044 : CertTree := (.conflictDup 3 5 8 10)
theorem t72044_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,0,5,9,6,4] [] [] t72044 = true := by
  decide +kernel
def t72043 : CertTree := (.advance 9 11 t109797)
theorem t72043_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,9,5,0,6,4] [] [] t72043 = true := by
  dsimp only [t72043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109797_ok]
  decide +kernel
def t72042 : CertTree := (.advance 9 11 t109796)
theorem t72042_ok : checkTreeNode 12 85 10 [2,1,0,7,8,9,0,5,0,6,4] [] [] t72042 = true := by
  dsimp only [t72042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109796_ok]
  decide +kernel
def t72041 : CertTree := (.conflictDup 1 3 9 11)
theorem t72041_ok : checkTreeNode 12 85 10 [2,1,9,7,8,0,0,5,0,6,4] [] [] t72041 = true := by
  decide +kernel
def t72040 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t72040_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,0,5,0,6,4] [9] [] t72040 = true := by
  decide +kernel
def t38691 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t38691_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,5,8,6,4] [] [] t38691 = true := by
  decide +kernel
def t38690 : CertTree := (.branch false t72100 [(2,t72101),(3,t72102),(4,t72103),(8,t72104)])
theorem t38690_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,7,5,0,6,4] [] [] t38690 = true := by
  dsimp only [t38690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72100_ok,t72101_ok,t72102_ok,t72103_ok,t72104_ok]
  decide +kernel
def t38689 : CertTree := (.branch false t72095 [(2,t72096),(3,t72097),(5,t72098),(8,t72099)])
theorem t38689_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,7,5,0,6,4] [] [] t38689 = true := by
  dsimp only [t38689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72095_ok,t72096_ok,t72097_ok,t72098_ok,t72099_ok]
  decide +kernel
def t38688 : CertTree := (.branch false t72090 [(2,t72091),(4,t72092),(5,t72093),(8,t72094)])
theorem t38688_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,7,5,0,6,4] [] [] t38688 = true := by
  dsimp only [t38688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72090_ok,t72091_ok,t72092_ok,t72093_ok,t72094_ok]
  decide +kernel
def t38687 : CertTree := (.dual 10002 [(667,p 0xb96940b49c89e58a41842082102),(333,p 0xb96940a49c89e2108),(667,p 0x4c94a06962108),(4333,p 0x6962108),(667,p 0x162108)] [])
theorem t38687_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,7,5,0,6,4] [] [] t38687 = true := by
  decide +kernel
def t38686 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t38686_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,5,0,6,4] [8] [] t38686 = true := by
  decide +kernel
def t38685 : CertTree := (.dual 8 [(1,p 0x2641cc34d24418818c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t38685_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,5,8,6,4] [] [] t38685 = true := by
  decide +kernel
def t38684 : CertTree := (.branch false t72085 [(2,t72086),(3,t72087),(4,t72088),(8,t72089)])
theorem t38684_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,5,0,6,4] [] [] t38684 = true := by
  dsimp only [t38684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72085_ok,t72086_ok,t72087_ok,t72088_ok,t72089_ok]
  decide +kernel
def t38683 : CertTree := (.branch false t72080 [(2,t72081),(3,t72082),(6,t72083),(8,t72084)])
theorem t38683_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,5,0,6,4] [] [] t38683 = true := by
  dsimp only [t38683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72080_ok,t72081_ok,t72082_ok,t72083_ok,t72084_ok]
  decide +kernel
def t38682 : CertTree := (.branch false t72075 [(2,t72076),(4,t72077),(6,t72078),(8,t72079)])
theorem t38682_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,5,0,6,4] [] [] t38682 = true := by
  dsimp only [t38682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72075_ok,t72076_ok,t72077_ok,t72078_ok,t72079_ok]
  decide +kernel
def t38681 : CertTree := (.dual 8 [(1,p 0xb94941120e61a58841842082102),(1,p 0x264a5020e71a2108),(1,p 0x4a521ce71a2108),(1,p 0x1ce7162108)] [])
theorem t38681_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,5,0,6,4] [] [] t38681 = true := by
  decide +kernel
def t38680 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t38680_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,5,0,6,4] [8] [] t38680 = true := by
  decide +kernel
def t38679 : CertTree := (.branch false t72070 [(2,t72071),(3,t72072),(5,t72073),(6,t72074)])
theorem t38679_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,5,8,6,4] [] [] t38679 = true := by
  dsimp only [t38679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72070_ok,t72071_ok,t72072_ok,t72073_ok,t72074_ok]
  decide +kernel
def t38678 : CertTree := (.branch false t72065 [(2,t72066),(3,t72067),(5,t72068),(8,t72069)])
theorem t38678_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,5,0,6,4] [] [] t38678 = true := by
  dsimp only [t38678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72065_ok,t72066_ok,t72067_ok,t72068_ok,t72069_ok]
  decide +kernel
def t38677 : CertTree := (.branch false t72060 [(2,t72061),(3,t72062),(6,t72063),(8,t72064)])
theorem t38677_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,5,0,6,4] [] [] t38677 = true := by
  dsimp only [t38677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72060_ok,t72061_ok,t72062_ok,t72063_ok,t72064_ok]
  decide +kernel
def t38676 : CertTree := (.branch false t72055 [(2,t72056),(5,t72057),(6,t72058),(8,t72059)])
theorem t38676_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,5,0,6,4] [] [] t38676 = true := by
  dsimp only [t38676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72055_ok,t72056_ok,t72057_ok,t72058_ok,t72059_ok]
  decide +kernel
def t38675 : CertTree := (.dual 1 [(1,p 0x4a523c63182108)] [])
theorem t38675_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,5,0,6,4] [] [] t38675 = true := by
  decide +kernel
def t38674 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38674_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,5,0,6,4] [8] [] t38674 = true := by
  decide +kernel
def t38673 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t38673_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,5,8,6,4] [] [] t38673 = true := by
  decide +kernel
def t38672 : CertTree := (.branch false t72050 [(2,t72051),(4,t72052),(5,t72053),(8,t72054)])
theorem t38672_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,8,5,0,6,4] [] [] t38672 = true := by
  dsimp only [t38672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72050_ok,t72051_ok,t72052_ok,t72053_ok,t72054_ok]
  decide +kernel
def t38671 : CertTree := (.branch false t72045 [(2,t72046),(4,t72047),(6,t72048),(8,t72049)])
theorem t38671_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,0,5,0,6,4] [] [] t38671 = true := by
  dsimp only [t38671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72045_ok,t72046_ok,t72047_ok,t72048_ok,t72049_ok]
  decide +kernel
def t38670 : CertTree := (.branch false t72040 [(2,t72041),(5,t72042),(6,t72043),(8,t72044)])
theorem t38670_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,0,5,0,6,4] [] [] t38670 = true := by
  dsimp only [t38670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72040_ok,t72041_ok,t72042_ok,t72043_ok,t72044_ok]
  decide +kernel
def t38669 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x79a294a),(1667,p 0x39ce)] [])
theorem t38669_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,0,5,0,6,4] [] [] t38669 = true := by
  decide +kernel
def t38668 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t38668_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,5,0,6,4] [8] [] t38668 = true := by
  decide +kernel
def t19252 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19252_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,5,7,6,4] [] [] t19252 = true := by
  decide +kernel
def t19251 : CertTree := (.branch false t38686 [(2,t38687),(3,t38688),(4,t38689),(5,t38690),(8,t38691)])
theorem t19251_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,5,0,6,4] [] [] t19251 = true := by
  dsimp only [t19251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38686_ok,t38687_ok,t38688_ok,t38689_ok,t38690_ok,t38691_ok]
  decide +kernel
def t19250 : CertTree := (.branch false t38680 [(2,t38681),(3,t38682),(4,t38683),(6,t38684),(8,t38685)])
theorem t19250_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,5,0,6,4] [] [] t19250 = true := by
  dsimp only [t19250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38680_ok,t38681_ok,t38682_ok,t38683_ok,t38684_ok,t38685_ok]
  decide +kernel
def t19249 : CertTree := (.branch false t38674 [(2,t38675),(3,t38676),(5,t38677),(6,t38678),(8,t38679)])
theorem t19249_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,5,0,6,4] [] [] t19249 = true := by
  dsimp only [t19249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38674_ok,t38675_ok,t38676_ok,t38677_ok,t38678_ok,t38679_ok]
  decide +kernel
def t19248 : CertTree := (.branch false t38668 [(2,t38669),(4,t38670),(5,t38671),(6,t38672),(8,t38673)])
theorem t19248_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,5,0,6,4] [] [] t19248 = true := by
  dsimp only [t19248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38668_ok,t38669_ok,t38670_ok,t38671_ok,t38672_ok,t38673_ok]
  decide +kernel
def t19247 : CertTree := (.conflictDup 0 3 9 11)
theorem t19247_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,5,0,6,4] [] [] t19247 = true := by
  decide +kernel
def t19246 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19246_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,5,0,6,4] [7] [] t19246 = true := by
  decide +kernel
def t8885 : CertTree := (.dual 10001 [(1667,p 0x5cb5249a279a58841842082102),(1666,p 0xb52889e6962108),(3334,p 0x2279a294a)] [])
theorem t8885_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,0,0,5,0,4] [] [] t8885 = true := by
  decide +kernel
def t8884 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t8884_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,0,5,0,4] [6] [] t8884 = true := by
  decide +kernel
def t8883 : CertTree := (.branch false t19246 [(2,t19247),(3,t19248),(4,t19249),(5,t19250),(6,t19251),(8,t19252)])
theorem t8883_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,5,0,6,4] [] [] t8883 = true := by
  dsimp only [t8883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19246_ok,t19247_ok,t19248_ok,t19249_ok,t19250_ok,t19251_ok,t19252_ok]
  decide +kernel
end Pure12L85
