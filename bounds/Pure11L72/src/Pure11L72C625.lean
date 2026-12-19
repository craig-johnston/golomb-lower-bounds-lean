import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220383 : CertTree := (.conflictDup 2 4 6 10)
theorem t220383_ok : checkTreeNode 11 72 15 [1,2,14,9,7,13,8,4,6,5] [] [] t220383 = true := by
  decide +kernel
def t220382 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220382_ok : checkTreeNode 11 72 15 [1,2,0,9,7,13,8,4,6,5] [14] [] t220382 = true := by
  decide +kernel
def t220381 : CertTree := (.conflictDup 1 4 6 10)
theorem t220381_ok : checkTreeNode 11 72 15 [1,2,14,7,13,9,8,4,6,5] [] [] t220381 = true := by
  decide +kernel
def t220380 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220380_ok : checkTreeNode 11 72 15 [1,2,0,7,13,9,8,4,6,5] [14] [] t220380 = true := by
  decide +kernel
def t220379 : CertTree := (.conflictDup 1 4 6 10)
theorem t220379_ok : checkTreeNode 11 72 15 [1,2,14,7,9,13,8,4,6,5] [] [] t220379 = true := by
  decide +kernel
def t220378 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t220378_ok : checkTreeNode 11 72 15 [1,2,0,7,9,13,8,4,6,5] [14] [] t220378 = true := by
  decide +kernel
def t207817 : CertTree := (.conflictDup 1 5 6 10)
theorem t207817_ok : checkTreeNode 11 72 14 [1,2,13,5,9,6,10,8,4,7] [] [] t207817 = true := by
  decide +kernel
def t207816 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207816_ok : checkTreeNode 11 72 14 [1,2,0,5,9,6,10,8,4,7] [13] [] t207816 = true := by
  decide +kernel
def t207815 : CertTree := (.conflictDup 1 5 6 10)
theorem t207815_ok : checkTreeNode 11 72 14 [1,2,13,5,9,6,10,7,4,8] [] [] t207815 = true := by
  decide +kernel
def t207814 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207814_ok : checkTreeNode 11 72 14 [1,2,0,5,9,6,10,7,4,8] [13] [] t207814 = true := by
  decide +kernel
def t207813 : CertTree := (.branch false t220382 [(2,t220383)])
theorem t207813_ok : checkTreeNode 11 72 14 [1,2,0,9,7,13,8,4,6,5] [] [] t207813 = true := by
  dsimp only [t207813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220382_ok,t220383_ok]
  decide +kernel
def t207812 : CertTree := (.conflictDup 1 3 7 10)
theorem t207812_ok : checkTreeNode 11 72 14 [1,2,13,9,7,0,8,4,6,5] [] [] t207812 = true := by
  decide +kernel
def t207811 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207811_ok : checkTreeNode 11 72 14 [1,2,0,9,7,0,8,4,6,5] [13] [] t207811 = true := by
  decide +kernel
def t207810 : CertTree := (.branch false t220380 [(2,t220381)])
theorem t207810_ok : checkTreeNode 11 72 14 [1,2,0,7,13,9,8,4,6,5] [] [] t207810 = true := by
  dsimp only [t207810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220380_ok,t220381_ok]
  decide +kernel
def t207809 : CertTree := (.conflictDup 1 3 7 10)
theorem t207809_ok : checkTreeNode 11 72 14 [1,2,13,7,0,9,8,4,6,5] [] [] t207809 = true := by
  decide +kernel
def t207808 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t207808_ok : checkTreeNode 11 72 14 [1,2,0,7,0,9,8,4,6,5] [13] [] t207808 = true := by
  decide +kernel
def t207807 : CertTree := (.branch false t220378 [(2,t220379)])
theorem t207807_ok : checkTreeNode 11 72 14 [1,2,0,7,9,13,8,4,6,5] [] [] t207807 = true := by
  dsimp only [t207807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220378_ok,t220379_ok]
  decide +kernel
def t207806 : CertTree := (.conflictDup 1 3 7 10)
theorem t207806_ok : checkTreeNode 11 72 14 [1,2,13,7,9,0,8,4,6,5] [] [] t207806 = true := by
  decide +kernel
def t207805 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207805_ok : checkTreeNode 11 72 14 [1,2,0,7,9,0,8,4,6,5] [13] [] t207805 = true := by
  decide +kernel
def t207804 : CertTree := (.conflictDup 4 6 6 10)
theorem t207804_ok : checkTreeNode 11 72 14 [1,2,0,8,13,9,6,4,7,5] [] [] t207804 = true := by
  decide +kernel
def t207803 : CertTree := (.conflictDup 0 3 7 10)
theorem t207803_ok : checkTreeNode 11 72 14 [1,2,13,8,0,9,6,4,7,5] [] [] t207803 = true := by
  decide +kernel
def t207802 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t207802_ok : checkTreeNode 11 72 14 [1,2,0,8,0,9,6,4,7,5] [13] [] t207802 = true := by
  decide +kernel
def t207801 : CertTree := (.conflictDup 5 8 8 10)
theorem t207801_ok : checkTreeNode 11 72 14 [1,2,9,0,7,8,6,4,13,5] [] [] t207801 = true := by
  decide +kernel
def t207800 : CertTree := (.conflictDup 0 4 4 8)
theorem t207800_ok : checkTreeNode 11 72 14 [1,2,9,13,7,8,6,4,0,5] [] [] t207800 = true := by
  decide +kernel
def t207799 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207799_ok : checkTreeNode 11 72 14 [1,2,9,0,7,8,6,4,0,5] [13] [] t207799 = true := by
  decide +kernel
def t183738 : CertTree := (.branch false t207816 [(2,t207817)])
theorem t183738_ok : checkTreeNode 11 72 13 [1,2,0,5,9,6,10,8,4,7] [] [] t183738 = true := by
  dsimp only [t183738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207816_ok,t207817_ok]
  decide +kernel
def t183737 : CertTree := (.branch false t207814 [(2,t207815)])
theorem t183737_ok : checkTreeNode 11 72 13 [1,2,0,5,9,6,10,7,4,8] [] [] t183737 = true := by
  dsimp only [t183737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207814_ok,t207815_ok]
  decide +kernel
def t183736 : CertTree := (.conflictDup 4 6 6 9)
theorem t183736_ok : checkTreeNode 11 72 13 [1,2,0,8,12,7,9,4,6,5] [] [] t183736 = true := by
  decide +kernel
def t183735 : CertTree := (.conflictDup 0 3 7 10)
theorem t183735_ok : checkTreeNode 11 72 13 [1,2,12,8,0,7,9,4,6,5] [] [] t183735 = true := by
  decide +kernel
def t183734 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183734_ok : checkTreeNode 11 72 13 [1,2,0,8,0,7,9,4,6,5] [12] [] t183734 = true := by
  decide +kernel
def t183733 : CertTree := (.conflictDup 4 6 6 8)
theorem t183733_ok : checkTreeNode 11 72 13 [1,2,0,8,9,7,12,4,6,5] [] [] t183733 = true := by
  decide +kernel
def t183732 : CertTree := (.conflictDup 0 3 7 10)
theorem t183732_ok : checkTreeNode 11 72 13 [1,2,12,8,9,7,0,4,6,5] [] [] t183732 = true := by
  decide +kernel
def t183731 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183731_ok : checkTreeNode 11 72 13 [1,2,0,8,9,7,0,4,6,5] [12] [] t183731 = true := by
  decide +kernel
def t183730 : CertTree := (.branch false t207811 [(2,t207812),(5,t207813)])
theorem t183730_ok : checkTreeNode 11 72 13 [1,2,0,9,7,0,8,4,6,5] [] [] t183730 = true := by
  dsimp only [t183730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207811_ok,t207812_ok,t207813_ok]
  decide +kernel
def t183729 : CertTree := (.branch false t207808 [(2,t207809),(4,t207810)])
theorem t183729_ok : checkTreeNode 11 72 13 [1,2,0,7,0,9,8,4,6,5] [] [] t183729 = true := by
  dsimp only [t183729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207808_ok,t207809_ok,t207810_ok]
  decide +kernel
def t183728 : CertTree := (.branch false t207805 [(2,t207806),(5,t207807)])
theorem t183728_ok : checkTreeNode 11 72 13 [1,2,0,7,9,0,8,4,6,5] [] [] t183728 = true := by
  dsimp only [t183728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207805_ok,t207806_ok,t207807_ok]
  decide +kernel
def t183727 : CertTree := (.conflictDup 3 5 6 9)
theorem t183727_ok : checkTreeNode 11 72 13 [1,2,0,7,12,8,9,4,6,5] [] [] t183727 = true := by
  decide +kernel
def t183726 : CertTree := (.conflictDup 0 3 7 10)
theorem t183726_ok : checkTreeNode 11 72 13 [1,2,12,7,0,8,9,4,6,5] [] [] t183726 = true := by
  decide +kernel
def t183725 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183725_ok : checkTreeNode 11 72 13 [1,2,0,7,0,8,9,4,6,5] [12] [] t183725 = true := by
  decide +kernel
def t183724 : CertTree := (.conflictDup 3 5 6 8)
theorem t183724_ok : checkTreeNode 11 72 13 [1,2,0,7,9,8,12,4,6,5] [] [] t183724 = true := by
  decide +kernel
def t183723 : CertTree := (.conflictDup 0 3 7 10)
theorem t183723_ok : checkTreeNode 11 72 13 [1,2,12,7,9,8,0,4,6,5] [] [] t183723 = true := by
  decide +kernel
def t183722 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183722_ok : checkTreeNode 11 72 13 [1,2,0,7,9,8,0,4,6,5] [12] [] t183722 = true := by
  decide +kernel
def t183721 : CertTree := (.branch false t207802 [(2,t207803),(4,t207804)])
theorem t183721_ok : checkTreeNode 11 72 13 [1,2,0,8,0,9,6,4,7,5] [] [] t183721 = true := by
  dsimp only [t183721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207802_ok,t207803_ok,t207804_ok]
  decide +kernel
def t183720 : CertTree := (.branch false t207799 [(3,t207800),(8,t207801)])
theorem t183720_ok : checkTreeNode 11 72 13 [1,2,9,0,7,8,6,4,0,5] [] [] t183720 = true := by
  dsimp only [t183720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207799_ok,t207800_ok,t207801_ok]
  decide +kernel
def t151434 : CertTree := (.advance 7 9 t183738)
theorem t151434_ok : checkTreeNode 11 72 12 [1,2,0,5,9,6,10,8,4,7] [] [] t151434 = true := by
  dsimp only [t151434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183738_ok]
  decide +kernel
def t151433 : CertTree := (.advance 8 10 t183737)
theorem t151433_ok : checkTreeNode 11 72 12 [1,2,0,5,9,6,10,7,4,8] [] [] t151433 = true := by
  dsimp only [t151433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183737_ok]
  decide +kernel
def t151432 : CertTree := (.branch false t183734 [(2,t183735),(4,t183736)])
theorem t151432_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,9,4,6,5] [] [] t151432 = true := by
  dsimp only [t151432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183734_ok,t183735_ok,t183736_ok]
  decide +kernel
def t151431 : CertTree := (.branch false t183731 [(2,t183732),(6,t183733)])
theorem t151431_ok : checkTreeNode 11 72 12 [1,2,0,8,9,7,0,4,6,5] [] [] t151431 = true := by
  dsimp only [t151431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183731_ok,t183732_ok,t183733_ok]
  decide +kernel
def t151430 : CertTree := (.advance 6 8 t183730)
theorem t151430_ok : checkTreeNode 11 72 12 [1,2,0,9,7,0,8,4,6,5] [] [] t151430 = true := by
  dsimp only [t151430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183730_ok]
  decide +kernel
def t151429 : CertTree := (.advance 6 8 t183729)
theorem t151429_ok : checkTreeNode 11 72 12 [1,2,0,7,0,9,8,4,6,5] [] [] t151429 = true := by
  dsimp only [t151429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183729_ok]
  decide +kernel
def t151428 : CertTree := (.advance 6 8 t183728)
theorem t151428_ok : checkTreeNode 11 72 12 [1,2,0,7,9,0,8,4,6,5] [] [] t151428 = true := by
  dsimp only [t151428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183728_ok]
  decide +kernel
def t151427 : CertTree := (.branch false t183725 [(2,t183726),(4,t183727)])
theorem t151427_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,9,4,6,5] [] [] t151427 = true := by
  dsimp only [t151427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183725_ok,t183726_ok,t183727_ok]
  decide +kernel
def t151426 : CertTree := (.branch false t183722 [(2,t183723),(6,t183724)])
theorem t151426_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,0,4,6,5] [] [] t151426 = true := by
  dsimp only [t151426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183722_ok,t183723_ok,t183724_ok]
  decide +kernel
def t151425 : CertTree := (.advance 8 10 t183721)
theorem t151425_ok : checkTreeNode 11 72 12 [1,2,0,8,0,9,6,4,7,5] [] [] t151425 = true := by
  dsimp only [t151425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183721_ok]
  decide +kernel
def t151424 : CertTree := (.conflictDup 5 7 7 10)
theorem t151424_ok : checkTreeNode 11 72 12 [1,2,0,9,7,11,6,4,8,5] [] [] t151424 = true := by
  decide +kernel
def t151423 : CertTree := (.conflictDup 1 3 8 10)
theorem t151423_ok : checkTreeNode 11 72 12 [1,2,11,9,7,0,6,4,8,5] [] [] t151423 = true := by
  decide +kernel
def t151422 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151422_ok : checkTreeNode 11 72 12 [1,2,0,9,7,0,6,4,8,5] [11] [] t151422 = true := by
  decide +kernel
def t151421 : CertTree := (.conflictDup 3 5 8 10)
theorem t151421_ok : checkTreeNode 11 72 12 [1,2,0,9,7,8,6,4,11,5] [] [] t151421 = true := by
  decide +kernel
def t151420 : CertTree := (.conflictDup 0 3 5 7)
theorem t151420_ok : checkTreeNode 11 72 12 [1,2,11,9,7,8,6,4,0,5] [] [] t151420 = true := by
  decide +kernel
def t151419 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151419_ok : checkTreeNode 11 72 12 [1,2,0,9,7,8,6,4,0,5] [11] [] t151419 = true := by
  decide +kernel
def t151418 : CertTree := (.advance 0 3 t183720)
theorem t151418_ok : checkTreeNode 11 72 12 [1,2,9,0,7,8,6,4,0,5] [] [] t151418 = true := by
  dsimp only [t151418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183720_ok]
  decide +kernel
def t151417 : CertTree := (.conflictDup 4 6 7 10)
theorem t151417_ok : checkTreeNode 11 72 12 [1,2,0,8,7,11,6,4,9,5] [] [] t151417 = true := by
  decide +kernel
def t151416 : CertTree := (.conflictDup 0 3 8 10)
theorem t151416_ok : checkTreeNode 11 72 12 [1,2,11,8,7,0,6,4,9,5] [] [] t151416 = true := by
  decide +kernel
def t151415 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151415_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,6,4,9,5] [11] [] t151415 = true := by
  decide +kernel
def t151414 : CertTree := (.conflictDup 3 5 6 9)
theorem t151414_ok : checkTreeNode 11 72 12 [1,2,0,7,11,9,6,4,8,5] [] [] t151414 = true := by
  decide +kernel
def t151413 : CertTree := (.conflictDup 1 3 8 10)
theorem t151413_ok : checkTreeNode 11 72 12 [1,2,11,7,0,9,6,4,8,5] [] [] t151413 = true := by
  decide +kernel
def t151412 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151412_ok : checkTreeNode 11 72 12 [1,2,0,7,0,9,6,4,8,5] [11] [] t151412 = true := by
  decide +kernel
def t151411 : CertTree := (.conflictDup 5 7 7 10)
theorem t151411_ok : checkTreeNode 11 72 12 [1,2,0,7,9,11,6,4,8,5] [] [] t151411 = true := by
  decide +kernel
def t151410 : CertTree := (.conflictDup 1 3 8 10)
theorem t151410_ok : checkTreeNode 11 72 12 [1,2,11,7,9,0,6,4,8,5] [] [] t151410 = true := by
  decide +kernel
def t151409 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151409_ok : checkTreeNode 11 72 12 [1,2,0,7,9,0,6,4,8,5] [11] [] t151409 = true := by
  decide +kernel
def t151408 : CertTree := (.conflictDup 3 5 8 10)
theorem t151408_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,6,4,11,5] [] [] t151408 = true := by
  decide +kernel
def t151407 : CertTree := (.conflictDup 2 4 5 8)
theorem t151407_ok : checkTreeNode 11 72 12 [1,2,11,7,9,8,6,4,0,5] [] [] t151407 = true := by
  decide +kernel
def t151406 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151406_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,6,4,0,5] [11] [] t151406 = true := by
  decide +kernel
def t151405 : CertTree := (.conflictDup 4 6 6 9)
theorem t151405_ok : checkTreeNode 11 72 12 [1,2,0,7,8,11,6,4,9,5] [] [] t151405 = true := by
  decide +kernel
def t151404 : CertTree := (.conflictDup 0 3 8 10)
theorem t151404_ok : checkTreeNode 11 72 12 [1,2,11,7,8,0,6,4,9,5] [] [] t151404 = true := by
  decide +kernel
def t151403 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151403_ok : checkTreeNode 11 72 12 [1,2,0,7,8,0,6,4,9,5] [11] [] t151403 = true := by
  decide +kernel
def t113138 : CertTree := (.conflictDup 3 6 6 9)
theorem t113138_ok : checkTreeNode 11 72 11 [1,2,0,5,10,6,9,8,4,7] [] [] t113138 = true := by
  decide +kernel
def t113137 : CertTree := (.conflictDup 1 3 7 9)
theorem t113137_ok : checkTreeNode 11 72 11 [1,2,10,5,0,6,9,8,4,7] [] [] t113137 = true := by
  decide +kernel
def t113136 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113136_ok : checkTreeNode 11 72 11 [1,2,0,5,0,6,9,8,4,7] [10] [] t113136 = true := by
  decide +kernel
def t113135 : CertTree := (.advance 8 10 t151434)
theorem t113135_ok : checkTreeNode 11 72 11 [1,2,0,5,9,6,10,8,4,7] [] [] t113135 = true := by
  dsimp only [t113135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151434_ok]
  decide +kernel
def t113134 : CertTree := (.conflictDup 1 3 7 9)
theorem t113134_ok : checkTreeNode 11 72 11 [1,2,10,5,9,6,0,8,4,7] [] [] t113134 = true := by
  decide +kernel
def t113133 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t113133_ok : checkTreeNode 11 72 11 [1,2,0,5,9,6,0,8,4,7] [10] [] t113133 = true := by
  decide +kernel
def t113132 : CertTree := (.conflictDup 3 6 6 9)
theorem t113132_ok : checkTreeNode 11 72 11 [1,2,0,5,10,6,8,9,4,7] [] [] t113132 = true := by
  decide +kernel
def t113131 : CertTree := (.conflictDup 0 3 7 9)
theorem t113131_ok : checkTreeNode 11 72 11 [1,2,10,5,0,6,8,9,4,7] [] [] t113131 = true := by
  decide +kernel
def t113130 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113130_ok : checkTreeNode 11 72 11 [1,2,0,5,0,6,8,9,4,7] [10] [] t113130 = true := by
  decide +kernel
def t113129 : CertTree := (.conflictDup 4 6 7 9)
theorem t113129_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,9,10,4,7] [] [] t113129 = true := by
  decide +kernel
def t113128 : CertTree := (.conflictDup 2 4 5 7)
theorem t113128_ok : checkTreeNode 11 72 11 [1,2,10,5,8,6,9,0,4,7] [] [] t113128 = true := by
  decide +kernel
def t113127 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113127_ok : checkTreeNode 11 72 11 [1,2,0,5,8,6,9,0,4,7] [10] [] t113127 = true := by
  decide +kernel
def t113126 : CertTree := (.conflictDup 4 6 6 8)
theorem t113126_ok : checkTreeNode 11 72 11 [1,2,0,5,10,6,9,7,4,8] [] [] t113126 = true := by
  decide +kernel
def t113125 : CertTree := (.conflictDup 1 3 8 10)
theorem t113125_ok : checkTreeNode 11 72 11 [1,2,10,5,0,6,9,7,4,8] [] [] t113125 = true := by
  decide +kernel
def t113124 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113124_ok : checkTreeNode 11 72 11 [1,2,0,5,0,6,9,7,4,8] [10] [] t113124 = true := by
  decide +kernel
def t113123 : CertTree := (.advance 7 9 t151433)
theorem t113123_ok : checkTreeNode 11 72 11 [1,2,0,5,9,6,10,7,4,8] [] [] t113123 = true := by
  dsimp only [t113123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151433_ok]
  decide +kernel
def t113122 : CertTree := (.conflictDup 1 3 8 10)
theorem t113122_ok : checkTreeNode 11 72 11 [1,2,10,5,9,6,0,7,4,8] [] [] t113122 = true := by
  decide +kernel
def t113121 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t113121_ok : checkTreeNode 11 72 11 [1,2,0,5,9,6,0,7,4,8] [10] [] t113121 = true := by
  decide +kernel
def t113120 : CertTree := (.conflictDup 3 5 6 8)
theorem t113120_ok : checkTreeNode 11 72 11 [1,2,0,5,10,6,8,7,4,9] [] [] t113120 = true := by
  decide +kernel
def t113119 : CertTree := (.conflictDup 0 3 8 10)
theorem t113119_ok : checkTreeNode 11 72 11 [1,2,10,5,0,6,8,7,4,9] [] [] t113119 = true := by
  decide +kernel
def t113118 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113118_ok : checkTreeNode 11 72 11 [1,2,0,5,0,6,8,7,4,9] [10] [] t113118 = true := by
  decide +kernel
def t113117 : CertTree := (.conflictDup 4 7 7 10)
theorem t113117_ok : checkTreeNode 11 72 11 [1,2,0,5,9,6,7,10,4,8] [] [] t113117 = true := by
  decide +kernel
def t113116 : CertTree := (.conflictDup 1 3 8 10)
theorem t113116_ok : checkTreeNode 11 72 11 [1,2,10,5,9,6,7,0,4,8] [] [] t113116 = true := by
  decide +kernel
def t113115 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113115_ok : checkTreeNode 11 72 11 [1,2,0,5,9,6,7,0,4,8] [10] [] t113115 = true := by
  decide +kernel
def t113114 : CertTree := (.conflictDup 3 6 7 10)
theorem t113114_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,7,9,4,8] [] [] t113114 = true := by
  decide +kernel
def t113113 : CertTree := (.conflictDup 1 3 8 10)
theorem t113113_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,7,9,4,8] [] [] t113113 = true := by
  decide +kernel
def t113112 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113112_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,7,9,4,8] [10] [] t113112 = true := by
  decide +kernel
def t113111 : CertTree := (.conflictDup 4 7 7 10)
theorem t113111_ok : checkTreeNode 11 72 11 [1,2,0,5,6,9,7,10,4,8] [] [] t113111 = true := by
  decide +kernel
def t113110 : CertTree := (.conflictDup 1 3 8 10)
theorem t113110_ok : checkTreeNode 11 72 11 [1,2,10,5,6,9,7,0,4,8] [] [] t113110 = true := by
  decide +kernel
def t113109 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113109_ok : checkTreeNode 11 72 11 [1,2,0,5,6,9,7,0,4,8] [10] [] t113109 = true := by
  decide +kernel
def t113108 : CertTree := (.conflictDup 3 6 7 10)
theorem t113108_ok : checkTreeNode 11 72 11 [1,2,0,5,6,10,7,8,4,9] [] [] t113108 = true := by
  decide +kernel
def t113107 : CertTree := (.conflictDup 0 3 8 10)
theorem t113107_ok : checkTreeNode 11 72 11 [1,2,10,5,6,0,7,8,4,9] [] [] t113107 = true := by
  decide +kernel
def t113106 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113106_ok : checkTreeNode 11 72 11 [1,2,0,5,6,0,7,8,4,9] [10] [] t113106 = true := by
  decide +kernel
def t113105 : CertTree := (.conflictDup 4 6 7 9)
theorem t113105_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,7,10,4,9] [] [] t113105 = true := by
  decide +kernel
def t113104 : CertTree := (.conflictDup 0 3 8 10)
theorem t113104_ok : checkTreeNode 11 72 11 [1,2,10,5,6,8,7,0,4,9] [] [] t113104 = true := by
  decide +kernel
def t113103 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113103_ok : checkTreeNode 11 72 11 [1,2,0,5,6,8,7,0,4,9] [10] [] t113103 = true := by
  decide +kernel
def t113102 : CertTree := (.conflictDup 4 7 7 10)
theorem t113102_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,9,10,4,8] [] [] t113102 = true := by
  decide +kernel
def t113101 : CertTree := (.conflictDup 1 3 8 10)
theorem t113101_ok : checkTreeNode 11 72 11 [1,2,10,5,6,7,9,0,4,8] [] [] t113101 = true := by
  decide +kernel
def t113100 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113100_ok : checkTreeNode 11 72 11 [1,2,0,5,6,7,9,0,4,8] [10] [] t113100 = true := by
  decide +kernel
def t113099 : CertTree := (.advance 8 10 t151432)
theorem t113099_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,9,4,6,5] [] [] t113099 = true := by
  dsimp only [t113099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151432_ok]
  decide +kernel
def t113098 : CertTree := (.advance 8 10 t151431)
theorem t113098_ok : checkTreeNode 11 72 11 [1,2,0,8,9,7,0,4,6,5] [] [] t113098 = true := by
  dsimp only [t113098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151431_ok]
  decide +kernel
def t113097 : CertTree := (.advance 8 10 t151430)
theorem t113097_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,8,4,6,5] [] [] t113097 = true := by
  dsimp only [t113097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151430_ok]
  decide +kernel
def t113096 : CertTree := (.advance 8 10 t151429)
theorem t113096_ok : checkTreeNode 11 72 11 [1,2,0,7,0,9,8,4,6,5] [] [] t113096 = true := by
  dsimp only [t113096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151429_ok]
  decide +kernel
def t113095 : CertTree := (.advance 8 10 t151428)
theorem t113095_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,8,4,6,5] [] [] t113095 = true := by
  dsimp only [t113095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151428_ok]
  decide +kernel
def t113094 : CertTree := (.advance 8 10 t151427)
theorem t113094_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,9,4,6,5] [] [] t113094 = true := by
  dsimp only [t113094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151427_ok]
  decide +kernel
def t113093 : CertTree := (.advance 8 10 t151426)
theorem t113093_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,0,4,6,5] [] [] t113093 = true := by
  dsimp only [t113093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151426_ok]
  decide +kernel
def t113092 : CertTree := (.advance 7 9 t151425)
theorem t113092_ok : checkTreeNode 11 72 11 [1,2,0,8,0,9,6,4,7,5] [] [] t113092 = true := by
  dsimp only [t113092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151425_ok]
  decide +kernel
def t113091 : CertTree := (.branch false t151422 [(2,t151423),(5,t151424)])
theorem t113091_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,6,4,8,5] [] [] t113091 = true := by
  dsimp only [t113091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151422_ok,t151423_ok,t151424_ok]
  decide +kernel
def t113090 : CertTree := (.branch false t151419 [(2,t151420),(8,t151421)])
theorem t113090_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,6,4,0,5] [] [] t113090 = true := by
  dsimp only [t113090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151419_ok,t151420_ok,t151421_ok]
  decide +kernel
def t113089 : CertTree := (.advance 1 3 t151418)
theorem t113089_ok : checkTreeNode 11 72 11 [1,2,9,0,7,8,6,4,0,5] [] [] t113089 = true := by
  dsimp only [t113089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151418_ok]
  decide +kernel
def t113088 : CertTree := (.branch false t151415 [(2,t151416),(5,t151417)])
theorem t113088_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,6,4,9,5] [] [] t113088 = true := by
  dsimp only [t113088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151415_ok,t151416_ok,t151417_ok]
  decide +kernel
def t113087 : CertTree := (.branch false t151412 [(2,t151413),(4,t151414)])
theorem t113087_ok : checkTreeNode 11 72 11 [1,2,0,7,0,9,6,4,8,5] [] [] t113087 = true := by
  dsimp only [t113087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151412_ok,t151413_ok,t151414_ok]
  decide +kernel
def t113086 : CertTree := (.branch false t151409 [(2,t151410),(5,t151411)])
theorem t113086_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,6,4,8,5] [] [] t113086 = true := by
  dsimp only [t113086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151409_ok,t151410_ok,t151411_ok]
  decide +kernel
def t113085 : CertTree := (.branch false t151406 [(2,t151407),(8,t151408)])
theorem t113085_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,6,4,0,5] [] [] t113085 = true := by
  dsimp only [t113085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151406_ok,t151407_ok,t151408_ok]
  decide +kernel
def t113084 : CertTree := (.branch false t151403 [(2,t151404),(5,t151405)])
theorem t113084_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,6,4,9,5] [] [] t113084 = true := by
  dsimp only [t113084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151403_ok,t151404_ok,t151405_ok]
  decide +kernel
def t74086 : CertTree := (.branch false t113136 [(2,t113137),(4,t113138)])
theorem t74086_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,9,8,4,7] [] [] t74086 = true := by
  dsimp only [t74086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113136_ok,t113137_ok,t113138_ok]
  decide +kernel
def t74085 : CertTree := (.branch false t113133 [(2,t113134),(6,t113135)])
theorem t74085_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,0,8,4,7] [] [] t74085 = true := by
  dsimp only [t74085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113133_ok,t113134_ok,t113135_ok]
  decide +kernel
def t74084 : CertTree := (.conflictDup 1 3 8 10)
theorem t74084_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,0,8,4,7] [] [] t74084 = true := by
  decide +kernel
def t74083 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74083_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,0,8,4,7] [9] [] t74083 = true := by
  decide +kernel
def t74082 : CertTree := (.branch false t113130 [(2,t113131),(4,t113132)])
theorem t74082_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,9,4,7] [] [] t74082 = true := by
  dsimp only [t74082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113130_ok,t113131_ok,t113132_ok]
  decide +kernel
def t74081 : CertTree := (.conflictDup 3 5 5 7)
theorem t74081_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,8,0,4,7] [] [] t74081 = true := by
  decide +kernel
def t74080 : CertTree := (.conflictDup 1 3 8 10)
theorem t74080_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,8,0,4,7] [] [] t74080 = true := by
  decide +kernel
def t74079 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t74079_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,0,4,7] [9] [] t74079 = true := by
  decide +kernel
def t74078 : CertTree := (.conflictDup 3 5 7 9)
theorem t74078_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,9,4,7] [] [] t74078 = true := by
  decide +kernel
def t74077 : CertTree := (.branch false t113127 [(2,t113128),(7,t113129)])
theorem t74077_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,9,0,4,7] [] [] t74077 = true := by
  dsimp only [t74077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113127_ok,t113128_ok,t113129_ok]
  decide +kernel
def t74076 : CertTree := (.conflictDup 1 3 8 10)
theorem t74076_ok : checkTreeNode 11 72 10 [1,2,9,5,8,6,0,0,4,7] [] [] t74076 = true := by
  decide +kernel
def t74075 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t74075_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,0,4,7] [9] [] t74075 = true := by
  decide +kernel
def t74074 : CertTree := (.branch false t113124 [(2,t113125),(4,t113126)])
theorem t74074_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,9,7,4,8] [] [] t74074 = true := by
  dsimp only [t74074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113124_ok,t113125_ok,t113126_ok]
  decide +kernel
def t74073 : CertTree := (.branch false t113121 [(2,t113122),(6,t113123)])
theorem t74073_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,0,7,4,8] [] [] t74073 = true := by
  dsimp only [t74073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113121_ok,t113122_ok,t113123_ok]
  decide +kernel
def t74072 : CertTree := (.conflictDup 0 3 8 10)
theorem t74072_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,0,7,4,8] [] [] t74072 = true := by
  decide +kernel
def t74071 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74071_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,0,7,4,8] [9] [] t74071 = true := by
  decide +kernel
def t74070 : CertTree := (.branch false t113118 [(2,t113119),(4,t113120)])
theorem t74070_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,7,4,9] [] [] t74070 = true := by
  dsimp only [t74070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113118_ok,t113119_ok,t113120_ok]
  decide +kernel
def t74069 : CertTree := (.conflictDup 4 6 6 8)
theorem t74069_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,8,7,4,0] [] [] t74069 = true := by
  decide +kernel
def t74068 : CertTree := (.conflictDup 1 3 7 9)
theorem t74068_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,8,7,4,0] [] [] t74068 = true := by
  decide +kernel
def t74067 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t74067_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,8,7,4,0] [9] [] t74067 = true := by
  decide +kernel
def t74066 : CertTree := (.conflictDup 3 5 8 10)
theorem t74066_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,7,4,9] [] [] t74066 = true := by
  decide +kernel
def t74065 : CertTree := (.dual 10 [(1,p 0x15294914a40a51c528c34518828c2)] [])
theorem t74065_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,9,7,4,0] [] [] t74065 = true := by
  decide +kernel
def t74064 : CertTree := (.conflictDup 1 3 7 9)
theorem t74064_ok : checkTreeNode 11 72 10 [1,2,9,5,8,6,0,7,4,0] [] [] t74064 = true := by
  decide +kernel
def t74063 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74063_ok : checkTreeNode 11 72 10 [1,2,0,5,8,6,0,7,4,0] [9] [] t74063 = true := by
  decide +kernel
def t74062 : CertTree := (.conflictDup 5 7 7 9)
theorem t74062_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,7,9,4,8] [] [] t74062 = true := by
  decide +kernel
def t74061 : CertTree := (.branch false t113115 [(2,t113116),(7,t113117)])
theorem t74061_ok : checkTreeNode 11 72 10 [1,2,0,5,9,6,7,0,4,8] [] [] t74061 = true := by
  dsimp only [t74061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113115_ok,t113116_ok,t113117_ok]
  decide +kernel
def t74060 : CertTree := (.conflictDup 0 3 8 10)
theorem t74060_ok : checkTreeNode 11 72 10 [1,2,9,5,0,6,7,0,4,8] [] [] t74060 = true := by
  decide +kernel
def t74059 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t74059_ok : checkTreeNode 11 72 10 [1,2,0,5,0,6,7,0,4,8] [9] [] t74059 = true := by
  decide +kernel
def t74058 : CertTree := (.conflictDup 4 6 8 10)
theorem t74058_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,8,0,4,9] [] [] t74058 = true := by
  decide +kernel
def t74057 : CertTree := (.conflictDup 4 6 7 9)
theorem t74057_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,8,9,4,0] [] [] t74057 = true := by
  decide +kernel
def t74056 : CertTree := (.conflictDup 2 4 5 7)
theorem t74056_ok : checkTreeNode 11 72 10 [1,2,9,5,7,6,8,0,4,0] [] [] t74056 = true := by
  decide +kernel
def t74055 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74055_ok : checkTreeNode 11 72 10 [1,2,0,5,7,6,8,0,4,0] [9] [] t74055 = true := by
  decide +kernel
def t74054 : CertTree := (.branch false t113112 [(2,t113113),(5,t113114)])
theorem t74054_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,7,9,4,8] [] [] t74054 = true := by
  dsimp only [t74054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113112_ok,t113113_ok,t113114_ok]
  decide +kernel
def t74053 : CertTree := (.branch false t113109 [(2,t113110),(7,t113111)])
theorem t74053_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,7,0,4,8] [] [] t74053 = true := by
  dsimp only [t74053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113109_ok,t113110_ok,t113111_ok]
  decide +kernel
def t74052 : CertTree := (.conflictDup 0 3 8 10)
theorem t74052_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,7,0,4,8] [] [] t74052 = true := by
  decide +kernel
def t74051 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t74051_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,7,0,4,8] [9] [] t74051 = true := by
  decide +kernel
def t74050 : CertTree := (.branch false t113106 [(2,t113107),(5,t113108)])
theorem t74050_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,7,8,4,9] [] [] t74050 = true := by
  dsimp only [t74050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113106_ok,t113107_ok,t113108_ok]
  decide +kernel
def t74049 : CertTree := (.conflictDup 4 6 6 8)
theorem t74049_ok : checkTreeNode 11 72 10 [1,2,0,5,6,9,7,8,4,0] [] [] t74049 = true := by
  decide +kernel
def t74048 : CertTree := (.conflictDup 0 3 7 9)
theorem t74048_ok : checkTreeNode 11 72 10 [1,2,9,5,6,0,7,8,4,0] [] [] t74048 = true := by
  decide +kernel
def t74047 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t74047_ok : checkTreeNode 11 72 10 [1,2,0,5,6,0,7,8,4,0] [9] [] t74047 = true := by
  decide +kernel
def t74046 : CertTree := (.branch false t113103 [(2,t113104),(7,t113105)])
theorem t74046_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,7,0,4,9] [] [] t74046 = true := by
  dsimp only [t74046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113103_ok,t113104_ok,t113105_ok]
  decide +kernel
def t74045 : CertTree := (.dual 4998 [(345,p 0xa94a48a520528e34518828c2),(172,p 0x54a52452902c518828c2),(345,p 0x5294)] [])
theorem t74045_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,7,9,4,0] [] [] t74045 = true := by
  decide +kernel
def t74044 : CertTree := (.conflictDup 2 4 4 6)
theorem t74044_ok : checkTreeNode 11 72 10 [1,2,9,5,6,8,7,0,4,0] [] [] t74044 = true := by
  decide +kernel
def t74043 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74043_ok : checkTreeNode 11 72 10 [1,2,0,5,6,8,7,0,4,0] [9] [] t74043 = true := by
  decide +kernel
def t74042 : CertTree := (.conflictDup 4 6 7 9)
theorem t74042_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,9,4,8] [] [] t74042 = true := by
  decide +kernel
def t74041 : CertTree := (.branch false t113100 [(2,t113101),(7,t113102)])
theorem t74041_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,9,0,4,8] [] [] t74041 = true := by
  dsimp only [t74041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113100_ok,t113101_ok,t113102_ok]
  decide +kernel
def t74040 : CertTree := (.conflictDup 0 3 8 10)
theorem t74040_ok : checkTreeNode 11 72 10 [1,2,9,5,6,7,0,0,4,8] [] [] t74040 = true := by
  decide +kernel
def t74039 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t74039_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,0,4,8] [9] [] t74039 = true := by
  decide +kernel
def t74038 : CertTree := (.conflictDup 4 6 8 10)
theorem t74038_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,8,4,9] [] [] t74038 = true := by
  decide +kernel
def t74037 : CertTree := (.dual 4998 [(345,p 0xa94a48a520528e34518828c2),(172,p 0x54a52452902c518828c2),(345,p 0x5294)] [])
theorem t74037_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,9,8,4,0] [] [] t74037 = true := by
  decide +kernel
def t74036 : CertTree := (.conflictDup 0 3 7 9)
theorem t74036_ok : checkTreeNode 11 72 10 [1,2,9,5,6,7,0,8,4,0] [] [] t74036 = true := by
  decide +kernel
def t74035 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t74035_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,0,8,4,0] [9] [] t74035 = true := by
  decide +kernel
def t74034 : CertTree := (.conflictDup 4 6 8 10)
theorem t74034_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,8,0,4,9] [] [] t74034 = true := by
  decide +kernel
def t74033 : CertTree := (.conflictDup 4 6 7 9)
theorem t74033_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,8,9,4,0] [] [] t74033 = true := by
  decide +kernel
def t74032 : CertTree := (.conflictDup 1 3 3 5)
theorem t74032_ok : checkTreeNode 11 72 10 [1,2,9,5,6,7,8,0,4,0] [] [] t74032 = true := by
  decide +kernel
def t74031 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74031_ok : checkTreeNode 11 72 10 [1,2,0,5,6,7,8,0,4,0] [9] [] t74031 = true := by
  decide +kernel
def t74030 : CertTree := (.advance 7 9 t113099)
theorem t74030_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,9,4,6,5] [] [] t74030 = true := by
  dsimp only [t74030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113099_ok]
  decide +kernel
def t74029 : CertTree := (.advance 7 9 t113098)
theorem t74029_ok : checkTreeNode 11 72 10 [1,2,0,8,9,7,0,4,6,5] [] [] t74029 = true := by
  dsimp only [t74029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113098_ok]
  decide +kernel
def t74028 : CertTree := (.conflictDup 1 3 8 10)
theorem t74028_ok : checkTreeNode 11 72 10 [1,2,9,8,0,7,0,4,6,5] [] [] t74028 = true := by
  decide +kernel
def t74027 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t74027_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,0,4,6,5] [9] [] t74027 = true := by
  decide +kernel
def t74026 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t74026_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,8,4,6,5] [] [] t74026 = true := by
  decide +kernel
def t74025 : CertTree := (.advance 7 9 t113097)
theorem t74025_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,8,4,6,5] [] [] t74025 = true := by
  dsimp only [t74025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113097_ok]
  decide +kernel
def t74024 : CertTree := (.conflictDup 1 3 8 10)
theorem t74024_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,8,4,6,5] [] [] t74024 = true := by
  decide +kernel
def t74023 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74023_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,8,4,6,5] [9] [] t74023 = true := by
  decide +kernel
def t74022 : CertTree := (.advance 7 9 t113096)
theorem t74022_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,8,4,6,5] [] [] t74022 = true := by
  dsimp only [t74022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113096_ok]
  decide +kernel
def t74021 : CertTree := (.advance 7 9 t113095)
theorem t74021_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,8,4,6,5] [] [] t74021 = true := by
  dsimp only [t74021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113095_ok]
  decide +kernel
def t74020 : CertTree := (.conflictDup 1 3 8 10)
theorem t74020_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,8,4,6,5] [] [] t74020 = true := by
  decide +kernel
def t74019 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74019_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,8,4,6,5] [9] [] t74019 = true := by
  decide +kernel
def t74018 : CertTree := (.advance 7 9 t113094)
theorem t74018_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,9,4,6,5] [] [] t74018 = true := by
  dsimp only [t74018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113094_ok]
  decide +kernel
def t74017 : CertTree := (.advance 7 9 t113093)
theorem t74017_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,0,4,6,5] [] [] t74017 = true := by
  dsimp only [t74017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113093_ok]
  decide +kernel
def t74016 : CertTree := (.conflictDup 1 3 8 10)
theorem t74016_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,0,4,6,5] [] [] t74016 = true := by
  decide +kernel
def t74015 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t74015_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,0,4,6,5] [9] [] t74015 = true := by
  decide +kernel
def t74014 : CertTree := (.conflictDup 4 6 6 9)
theorem t74014_ok : checkTreeNode 11 72 10 [1,2,0,0,8,9,6,4,7,5] [] [] t74014 = true := by
  decide +kernel
def t74013 : CertTree := (.conflictDup 3 5 6 9)
theorem t74013_ok : checkTreeNode 11 72 10 [1,2,0,9,8,0,6,4,7,5] [] [] t74013 = true := by
  decide +kernel
def t74012 : CertTree := (.conflictDup 0 3 8 10)
theorem t74012_ok : checkTreeNode 11 72 10 [1,2,9,0,8,0,6,4,7,5] [] [] t74012 = true := by
  decide +kernel
def t74011 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74011_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,6,4,7,5] [9] [] t74011 = true := by
  decide +kernel
def t74010 : CertTree := (.advance 6 8 t113092)
theorem t74010_ok : checkTreeNode 11 72 10 [1,2,0,8,0,9,6,4,7,5] [] [] t74010 = true := by
  dsimp only [t74010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113092_ok]
  decide +kernel
def t74009 : CertTree := (.conflictDup 3 5 6 9)
theorem t74009_ok : checkTreeNode 11 72 10 [1,2,0,8,9,0,6,4,7,5] [] [] t74009 = true := by
  decide +kernel
def t74008 : CertTree := (.conflictDup 0 3 8 10)
theorem t74008_ok : checkTreeNode 11 72 10 [1,2,9,8,0,0,6,4,7,5] [] [] t74008 = true := by
  decide +kernel
def t74007 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74007_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,6,4,7,5] [9] [] t74007 = true := by
  decide +kernel
def t74006 : CertTree := (.conflictDup 5 7 7 9)
theorem t74006_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,6,4,9,5] [] [] t74006 = true := by
  decide +kernel
def t74005 : CertTree := (.conflictDup 3 5 5 8)
theorem t74005_ok : checkTreeNode 11 72 10 [1,2,0,9,8,7,6,4,0,5] [] [] t74005 = true := by
  decide +kernel
def t74004 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t74004_ok : checkTreeNode 11 72 10 [1,2,9,0,8,7,6,4,0,5] [] [] t74004 = true := by
  decide +kernel
def t74003 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t74003_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,6,4,0,5] [9] [] t74003 = true := by
  decide +kernel
def t74002 : CertTree := (.conflictDup 5 7 7 9)
theorem t74002_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,6,4,9,5] [] [] t74002 = true := by
  decide +kernel
def t74001 : CertTree := (.conflictDup 3 5 5 8)
theorem t74001_ok : checkTreeNode 11 72 10 [1,2,0,8,9,7,6,4,0,5] [] [] t74001 = true := by
  decide +kernel
def t74000 : CertTree := (.conflictDup 2 4 5 8)
theorem t74000_ok : checkTreeNode 11 72 10 [1,2,9,8,0,7,6,4,0,5] [] [] t74000 = true := by
  decide +kernel
def t73999 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73999_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,6,4,0,5] [9] [] t73999 = true := by
  decide +kernel
def t73998 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t73998_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,6,4,8,5] [] [] t73998 = true := by
  decide +kernel
def t73997 : CertTree := (.advance 6 8 t113091)
theorem t73997_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,6,4,8,5] [] [] t73997 = true := by
  dsimp only [t73997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113091_ok]
  decide +kernel
def t73996 : CertTree := (.conflictDup 0 3 7 9)
theorem t73996_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,6,4,8,5] [] [] t73996 = true := by
  decide +kernel
def t73995 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73995_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,6,4,8,5] [9] [] t73995 = true := by
  decide +kernel
def t73994 : CertTree := (.conflictDup 5 7 8 10)
theorem t73994_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,6,4,9,5] [] [] t73994 = true := by
  decide +kernel
def t73993 : CertTree := (.advance 6 8 t113090)
theorem t73993_ok : checkTreeNode 11 72 10 [1,2,0,9,7,8,6,4,0,5] [] [] t73993 = true := by
  dsimp only [t73993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113090_ok]
  decide +kernel
def t73992 : CertTree := (.advance 6 8 t113089)
theorem t73992_ok : checkTreeNode 11 72 10 [1,2,9,0,7,8,6,4,0,5] [] [] t73992 = true := by
  dsimp only [t73992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113089_ok]
  decide +kernel
def t73991 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73991_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,6,4,0,5] [9] [] t73991 = true := by
  decide +kernel
def t73990 : CertTree := (.advance 6 8 t113088)
theorem t73990_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,6,4,9,5] [] [] t73990 = true := by
  dsimp only [t73990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113088_ok]
  decide +kernel
def t73989 : CertTree := (.conflictDup 3 5 5 7)
theorem t73989_ok : checkTreeNode 11 72 10 [1,2,0,8,7,9,6,4,0,5] [] [] t73989 = true := by
  decide +kernel
def t73988 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t73988_ok : checkTreeNode 11 72 10 [1,2,9,8,7,0,6,4,0,5] [] [] t73988 = true := by
  decide +kernel
def t73987 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73987_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,6,4,0,5] [9] [] t73987 = true := by
  decide +kernel
def t73986 : CertTree := (.advance 6 8 t113087)
theorem t73986_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,6,4,8,5] [] [] t73986 = true := by
  dsimp only [t73986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113087_ok]
  decide +kernel
def t73985 : CertTree := (.advance 6 8 t113086)
theorem t73985_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,6,4,8,5] [] [] t73985 = true := by
  dsimp only [t73985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113086_ok]
  decide +kernel
def t73984 : CertTree := (.conflictDup 0 3 7 9)
theorem t73984_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,6,4,8,5] [] [] t73984 = true := by
  decide +kernel
def t73983 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73983_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,6,4,8,5] [9] [] t73983 = true := by
  decide +kernel
def t73982 : CertTree := (.conflictDup 5 7 8 10)
theorem t73982_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,6,4,9,5] [] [] t73982 = true := by
  decide +kernel
def t73981 : CertTree := (.advance 6 8 t113085)
theorem t73981_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,6,4,0,5] [] [] t73981 = true := by
  dsimp only [t73981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113085_ok]
  decide +kernel
def t73980 : CertTree := (.conflictDup 1 4 5 8)
theorem t73980_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,6,4,0,5] [] [] t73980 = true := by
  decide +kernel
def t73979 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t73979_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,6,4,0,5] [9] [] t73979 = true := by
  decide +kernel
def t73978 : CertTree := (.advance 6 8 t113084)
theorem t73978_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,6,4,9,5] [] [] t73978 = true := by
  dsimp only [t73978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113084_ok]
  decide +kernel
def t73977 : CertTree := (.conflictDup 3 5 5 7)
theorem t73977_ok : checkTreeNode 11 72 10 [1,2,0,7,8,9,6,4,0,5] [] [] t73977 = true := by
  decide +kernel
def t73976 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t73976_ok : checkTreeNode 11 72 10 [1,2,9,7,8,0,6,4,0,5] [] [] t73976 = true := by
  decide +kernel
def t73975 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73975_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,6,4,0,5] [9] [] t73975 = true := by
  decide +kernel
def t41518 : CertTree := (.branch false t74083 [(2,t74084),(4,t74085),(6,t74086)])
theorem t41518_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,8,4,7] [] [] t41518 = true := by
  dsimp only [t41518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74083_ok,t74084_ok,t74085_ok,t74086_ok]
  decide +kernel
def t41517 : CertTree := (.branch false t74079 [(2,t74080),(4,t74081),(7,t74082)])
theorem t41517_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,8,0,4,7] [] [] t41517 = true := by
  dsimp only [t41517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74079_ok,t74080_ok,t74081_ok,t74082_ok]
  decide +kernel
def t41516 : CertTree := (.branch false t74075 [(2,t74076),(6,t74077),(7,t74078)])
theorem t41516_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,0,0,4,7] [] [] t41516 = true := by
  dsimp only [t41516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74075_ok,t74076_ok,t74077_ok,t74078_ok]
  decide +kernel
def t41515 : CertTree := (.conflictDup 0 3 8 10)
theorem t41515_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,0,0,4,7] [] [] t41515 = true := by
  decide +kernel
def t41514 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t41514_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,0,4,7] [8] [] t41514 = true := by
  decide +kernel
def t41513 : CertTree := (.branch false t74071 [(2,t74072),(4,t74073),(6,t74074)])
theorem t41513_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,7,4,8] [] [] t41513 = true := by
  dsimp only [t41513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74071_ok,t74072_ok,t74073_ok,t74074_ok]
  decide +kernel
def t41512 : CertTree := (.branch false t74067 [(2,t74068),(4,t74069),(9,t74070)])
theorem t41512_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,8,7,4,0] [] [] t41512 = true := by
  dsimp only [t41512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74067_ok,t74068_ok,t74069_ok,t74070_ok]
  decide +kernel
def t41511 : CertTree := (.branch false t74063 [(2,t74064),(6,t74065),(9,t74066)])
theorem t41511_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,0,7,4,0] [] [] t41511 = true := by
  dsimp only [t41511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74063_ok,t74064_ok,t74065_ok,t74066_ok]
  decide +kernel
def t41510 : CertTree := (.conflictDup 0 3 7 9)
theorem t41510_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,0,7,4,0] [] [] t41510 = true := by
  decide +kernel
def t41509 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41509_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,0,7,4,0] [8] [] t41509 = true := by
  decide +kernel
def t41508 : CertTree := (.branch false t74059 [(2,t74060),(4,t74061),(7,t74062)])
theorem t41508_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,7,0,4,8] [] [] t41508 = true := by
  dsimp only [t41508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74059_ok,t74060_ok,t74061_ok,t74062_ok]
  decide +kernel
def t41507 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t41507_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,7,8,4,0] [] [] t41507 = true := by
  decide +kernel
def t41506 : CertTree := (.conflictDup 3 5 5 7)
theorem t41506_ok : checkTreeNode 11 72 9 [1,2,0,5,8,6,7,0,4,0] [] [] t41506 = true := by
  decide +kernel
def t41505 : CertTree := (.conflictDup 2 4 5 7)
theorem t41505_ok : checkTreeNode 11 72 9 [1,2,8,5,0,6,7,0,4,0] [] [] t41505 = true := by
  decide +kernel
def t41504 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t41504_ok : checkTreeNode 11 72 9 [1,2,0,5,0,6,7,0,4,0] [8] [] t41504 = true := by
  decide +kernel
def t41503 : CertTree := (.conflictDup 3 5 8 10)
theorem t41503_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,0,0,4,8] [] [] t41503 = true := by
  decide +kernel
def t41502 : CertTree := (.conflictDup 3 5 7 9)
theorem t41502_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,0,8,4,0] [] [] t41502 = true := by
  decide +kernel
def t41501 : CertTree := (.branch false t74055 [(2,t74056),(7,t74057),(9,t74058)])
theorem t41501_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,8,0,4,0] [] [] t41501 = true := by
  dsimp only [t41501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74055_ok,t74056_ok,t74057_ok,t74058_ok]
  decide +kernel
def t41500 : CertTree := (.conflictDup 2 4 4 6)
theorem t41500_ok : checkTreeNode 11 72 9 [1,2,8,5,7,6,0,0,4,0] [] [] t41500 = true := by
  decide +kernel
def t41499 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t41499_ok : checkTreeNode 11 72 9 [1,2,0,5,7,6,0,0,4,0] [8] [] t41499 = true := by
  decide +kernel
def t41498 : CertTree := (.branch false t74051 [(2,t74052),(5,t74053),(7,t74054)])
theorem t41498_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,7,0,4,8] [] [] t41498 = true := by
  dsimp only [t41498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74051_ok,t74052_ok,t74053_ok,t74054_ok]
  decide +kernel
def t41497 : CertTree := (.branch false t74047 [(2,t74048),(5,t74049),(9,t74050)])
theorem t41497_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,7,8,4,0] [] [] t41497 = true := by
  dsimp only [t41497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74047_ok,t74048_ok,t74049_ok,t74050_ok]
  decide +kernel
def t41496 : CertTree := (.branch false t74043 [(2,t74044),(7,t74045),(9,t74046)])
theorem t41496_ok : checkTreeNode 11 72 9 [1,2,0,5,6,8,7,0,4,0] [] [] t41496 = true := by
  dsimp only [t41496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74043_ok,t74044_ok,t74045_ok,t74046_ok]
  decide +kernel
def t41495 : CertTree := (.conflictDup 0 3 3 5)
theorem t41495_ok : checkTreeNode 11 72 9 [1,2,8,5,6,0,7,0,4,0] [] [] t41495 = true := by
  decide +kernel
def t41494 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41494_ok : checkTreeNode 11 72 9 [1,2,0,5,6,0,7,0,4,0] [8] [] t41494 = true := by
  decide +kernel
def t41493 : CertTree := (.branch false t74039 [(2,t74040),(6,t74041),(7,t74042)])
theorem t41493_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,0,0,4,8] [] [] t41493 = true := by
  dsimp only [t41493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74039_ok,t74040_ok,t74041_ok,t74042_ok]
  decide +kernel
def t41492 : CertTree := (.branch false t74035 [(2,t74036),(6,t74037),(9,t74038)])
theorem t41492_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,0,8,4,0] [] [] t41492 = true := by
  dsimp only [t41492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74035_ok,t74036_ok,t74037_ok,t74038_ok]
  decide +kernel
def t41491 : CertTree := (.branch false t74031 [(2,t74032),(7,t74033),(9,t74034)])
theorem t41491_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,8,0,4,0] [] [] t41491 = true := by
  dsimp only [t41491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74031_ok,t74032_ok,t74033_ok,t74034_ok]
  decide +kernel
def t41490 : CertTree := (.conflictDup 2 4 4 6)
theorem t41490_ok : checkTreeNode 11 72 9 [1,2,8,5,6,7,0,0,4,0] [] [] t41490 = true := by
  decide +kernel
def t41489 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t41489_ok : checkTreeNode 11 72 9 [1,2,0,5,6,7,0,0,4,0] [8] [] t41489 = true := by
  decide +kernel
def t41488 : CertTree := (.conflictDup 5 7 7 10)
theorem t41488_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,8,4,6,5] [] [] t41488 = true := by
  decide +kernel
def t41487 : CertTree := (.conflictDup 4 6 7 10)
theorem t41487_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,0,4,6,5] [] [] t41487 = true := by
  decide +kernel
def t41486 : CertTree := (.branch false t74027 [(2,t74028),(4,t74029),(6,t74030)])
theorem t41486_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,0,4,6,5] [] [] t41486 = true := by
  dsimp only [t41486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74027_ok,t74028_ok,t74029_ok,t74030_ok]
  decide +kernel
def t41485 : CertTree := (.conflictDup 0 3 8 10)
theorem t41485_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,0,4,6,5] [] [] t41485 = true := by
  decide +kernel
def t41484 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41484_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,0,4,6,5] [8] [] t41484 = true := by
  decide +kernel
def t41483 : CertTree := (.branch false t74023 [(2,t74024),(3,t74025),(5,t74026)])
theorem t41483_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,8,4,6,5] [] [] t41483 = true := by
  dsimp only [t41483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74023_ok,t74024_ok,t74025_ok,t74026_ok]
  decide +kernel
def t41482 : CertTree := (.conflictDup 4 6 7 10)
theorem t41482_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,0,4,6,5] [] [] t41482 = true := by
  decide +kernel
def t41481 : CertTree := (.conflictDup 3 5 7 10)
theorem t41481_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,0,4,6,5] [] [] t41481 = true := by
  decide +kernel
def t41480 : CertTree := (.conflictDup 0 3 8 10)
theorem t41480_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,0,4,6,5] [] [] t41480 = true := by
  decide +kernel
def t41479 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41479_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,0,4,6,5] [8] [] t41479 = true := by
  decide +kernel
def t41478 : CertTree := (.branch false t74019 [(2,t74020),(4,t74021),(5,t74022)])
theorem t41478_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,8,4,6,5] [] [] t41478 = true := by
  dsimp only [t41478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74019_ok,t74020_ok,t74021_ok,t74022_ok]
  decide +kernel
def t41477 : CertTree := (.branch false t74015 [(2,t74016),(4,t74017),(6,t74018)])
theorem t41477_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,0,4,6,5] [] [] t41477 = true := by
  dsimp only [t41477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74015_ok,t74016_ok,t74017_ok,t74018_ok]
  decide +kernel
def t41476 : CertTree := (.conflictDup 3 5 7 10)
theorem t41476_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,0,4,6,5] [] [] t41476 = true := by
  decide +kernel
def t41475 : CertTree := (.conflictDup 0 3 8 10)
theorem t41475_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,0,4,6,5] [] [] t41475 = true := by
  decide +kernel
def t41474 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41474_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,0,4,6,5] [8] [] t41474 = true := by
  decide +kernel
def t41473 : CertTree := (.dual 3 [(1,p 0x34b1c318818c2)] [])
theorem t41473_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,6,4,7,5] [] [] t41473 = true := by
  decide +kernel
def t41472 : CertTree := (.branch false t74011 [(2,t74012),(3,t74013),(5,t74014)])
theorem t41472_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,6,4,7,5] [] [] t41472 = true := by
  dsimp only [t41472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74011_ok,t74012_ok,t74013_ok,t74014_ok]
  decide +kernel
def t41471 : CertTree := (.branch false t74007 [(2,t74008),(4,t74009),(5,t74010)])
theorem t41471_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,6,4,7,5] [] [] t41471 = true := by
  dsimp only [t41471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74007_ok,t74008_ok,t74009_ok,t74010_ok]
  decide +kernel
def t41470 : CertTree := (.conflictDup 0 3 7 9)
theorem t41470_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,6,4,7,5] [] [] t41470 = true := by
  decide +kernel
def t41469 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t41469_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,6,4,7,5] [8] [] t41469 = true := by
  decide +kernel
def t41468 : CertTree := (.conflictDup 5 7 8 10)
theorem t41468_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,6,4,8,5] [] [] t41468 = true := by
  decide +kernel
def t41467 : CertTree := (.branch false t74003 [(2,t74004),(3,t74005),(8,t74006)])
theorem t41467_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,6,4,0,5] [] [] t41467 = true := by
  dsimp only [t41467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74003_ok,t74004_ok,t74005_ok,t74006_ok]
  decide +kernel
def t41466 : CertTree := (.branch false t73999 [(2,t74000),(4,t74001),(8,t74002)])
theorem t41466_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,6,4,0,5] [] [] t41466 = true := by
  dsimp only [t41466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73999_ok,t74000_ok,t74001_ok,t74002_ok]
  decide +kernel
def t41465 : CertTree := (.conflictDup 1 3 6 8)
theorem t41465_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,6,4,0,5] [] [] t41465 = true := by
  decide +kernel
def t41464 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t41464_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,6,4,0,5] [8] [] t41464 = true := by
  decide +kernel
def t41463 : CertTree := (.branch false t73995 [(2,t73996),(3,t73997),(5,t73998)])
theorem t41463_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,4,8,5] [] [] t41463 = true := by
  dsimp only [t41463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73995_ok,t73996_ok,t73997_ok,t73998_ok]
  decide +kernel
def t41462 : CertTree := (.branch false t73991 [(2,t73992),(3,t73993),(8,t73994)])
theorem t41462_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,6,4,0,5] [] [] t41462 = true := by
  dsimp only [t41462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73991_ok,t73992_ok,t73993_ok,t73994_ok]
  decide +kernel
def t41461 : CertTree := (.branch false t73987 [(2,t73988),(5,t73989),(8,t73990)])
theorem t41461_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,6,4,0,5] [] [] t41461 = true := by
  dsimp only [t41461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73987_ok,t73988_ok,t73989_ok,t73990_ok]
  decide +kernel
def t41460 : CertTree := (.conflictDup 1 3 6 8)
theorem t41460_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,6,4,0,5] [] [] t41460 = true := by
  decide +kernel
def t41459 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t41459_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,4,0,5] [8] [] t41459 = true := by
  decide +kernel
def t41458 : CertTree := (.branch false t73983 [(2,t73984),(4,t73985),(5,t73986)])
theorem t41458_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,4,8,5] [] [] t41458 = true := by
  dsimp only [t41458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73983_ok,t73984_ok,t73985_ok,t73986_ok]
  decide +kernel
def t41457 : CertTree := (.branch false t73979 [(2,t73980),(4,t73981),(8,t73982)])
theorem t41457_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,6,4,0,5] [] [] t41457 = true := by
  dsimp only [t41457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73979_ok,t73980_ok,t73981_ok,t73982_ok]
  decide +kernel
def t41456 : CertTree := (.branch false t73975 [(2,t73976),(5,t73977),(8,t73978)])
theorem t41456_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,6,4,0,5] [] [] t41456 = true := by
  dsimp only [t41456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73975_ok,t73976_ok,t73977_ok,t73978_ok]
  decide +kernel
def t41455 : CertTree := (.conflictDup 1 3 6 8)
theorem t41455_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,6,4,0,5] [] [] t41455 = true := by
  decide +kernel
def t41454 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t41454_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,4,0,5] [8] [] t41454 = true := by
  decide +kernel
def t19877 : CertTree := (.branch false t41514 [(2,t41515),(4,t41516),(6,t41517),(7,t41518)])
theorem t19877_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,0,0,4,7] [] [] t19877 = true := by
  dsimp only [t19877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41514_ok,t41515_ok,t41516_ok,t41517_ok,t41518_ok]
  decide +kernel
def t19876 : CertTree := (.branch false t41509 [(2,t41510),(4,t41511),(6,t41512),(9,t41513)])
theorem t19876_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,0,7,4,0] [] [] t19876 = true := by
  dsimp only [t19876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41509_ok,t41510_ok,t41511_ok,t41512_ok,t41513_ok]
  decide +kernel
def t19875 : CertTree := (.branch false t41504 [(2,t41505),(4,t41506),(7,t41507),(9,t41508)])
theorem t19875_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,7,0,4,0] [] [] t19875 = true := by
  dsimp only [t19875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41504_ok,t41505_ok,t41506_ok,t41507_ok,t41508_ok]
  decide +kernel
def t19874 : CertTree := (.branch false t41499 [(2,t41500),(6,t41501),(7,t41502),(9,t41503)])
theorem t19874_ok : checkTreeNode 11 72 8 [1,2,0,5,7,6,0,0,4,0] [] [] t19874 = true := by
  dsimp only [t19874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41499_ok,t41500_ok,t41501_ok,t41502_ok,t41503_ok]
  decide +kernel
def t19873 : CertTree := (.dual 10000 [(294,p 0xa94a49554739878a520528c2944),(1471,p 0x2a52925511ce61e2948),(588,p 0xa94a4953c7398314a),(294,p 0x2a52924c739c294a),(882,p 0xa94a48739c294a)] [])
theorem t19873_ok : checkTreeNode 11 72 8 [1,2,7,5,0,6,0,0,4,0] [] [] t19873 = true := by
  decide +kernel
def t19872 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t19872_ok : checkTreeNode 11 72 8 [1,2,0,5,0,6,0,0,4,0] [7] [] t19872 = true := by
  decide +kernel
def t19871 : CertTree := (.conflictDup 3 5 8 10)
theorem t19871_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,0,0,4,7] [] [] t19871 = true := by
  decide +kernel
def t19870 : CertTree := (.conflictDup 3 5 7 9)
theorem t19870_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,0,7,4,0] [] [] t19870 = true := by
  decide +kernel
def t19869 : CertTree := (.branch false t41494 [(2,t41495),(5,t41496),(7,t41497),(9,t41498)])
theorem t19869_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,7,0,4,0] [] [] t19869 = true := by
  dsimp only [t19869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41494_ok,t41495_ok,t41496_ok,t41497_ok,t41498_ok]
  decide +kernel
def t19868 : CertTree := (.branch false t41489 [(2,t41490),(6,t41491),(7,t41492),(9,t41493)])
theorem t19868_ok : checkTreeNode 11 72 8 [1,2,0,5,6,7,0,0,4,0] [] [] t19868 = true := by
  dsimp only [t19868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41489_ok,t41490_ok,t41491_ok,t41492_ok,t41493_ok]
  decide +kernel
def t19867 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t19867_ok : checkTreeNode 11 72 8 [1,2,7,5,6,0,0,0,4,0] [] [] t19867 = true := by
  decide +kernel
def t19866 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t19866_ok : checkTreeNode 11 72 8 [1,2,0,5,6,0,0,0,4,0] [7] [] t19866 = true := by
  decide +kernel
def t19865 : CertTree := (.conflictDup 6 8 8 10)
theorem t19865_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,7,4,6,5] [] [] t19865 = true := by
  decide +kernel
def t19864 : CertTree := (.branch false t41484 [(2,t41485),(3,t41486),(4,t41487),(6,t41488)])
theorem t19864_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,0,4,6,5] [] [] t19864 = true := by
  dsimp only [t19864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41484_ok,t41485_ok,t41486_ok,t41487_ok,t41488_ok]
  decide +kernel
def t19863 : CertTree := (.branch false t41479 [(2,t41480),(3,t41481),(5,t41482),(6,t41483)])
theorem t19863_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,0,4,6,5] [] [] t19863 = true := by
  dsimp only [t19863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41479_ok,t41480_ok,t41481_ok,t41482_ok,t41483_ok]
  decide +kernel
def t19862 : CertTree := (.branch false t41474 [(2,t41475),(4,t41476),(5,t41477),(6,t41478)])
theorem t19862_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,0,4,6,5] [] [] t19862 = true := by
  dsimp only [t19862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41474_ok,t41475_ok,t41476_ok,t41477_ok,t41478_ok]
  decide +kernel
def t19861 : CertTree := (.conflictDup 0 3 7 9)
theorem t19861_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,0,4,6,5] [] [] t19861 = true := by
  decide +kernel
def t19860 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19860_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,0,4,6,5] [7] [] t19860 = true := by
  decide +kernel
def t19859 : CertTree := (.branch false t41469 [(2,t41470),(3,t41471),(4,t41472),(5,t41473)])
theorem t19859_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,4,7,5] [] [] t19859 = true := by
  dsimp only [t19859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41469_ok,t41470_ok,t41471_ok,t41472_ok,t41473_ok]
  decide +kernel
def t19858 : CertTree := (.branch false t41464 [(2,t41465),(3,t41466),(4,t41467),(8,t41468)])
theorem t19858_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,6,4,0,5] [] [] t19858 = true := by
  dsimp only [t19858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41464_ok,t41465_ok,t41466_ok,t41467_ok,t41468_ok]
  decide +kernel
def t19857 : CertTree := (.branch false t41459 [(2,t41460),(3,t41461),(5,t41462),(8,t41463)])
theorem t19857_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,6,4,0,5] [] [] t19857 = true := by
  dsimp only [t19857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41459_ok,t41460_ok,t41461_ok,t41462_ok,t41463_ok]
  decide +kernel
def t19856 : CertTree := (.branch false t41454 [(2,t41455),(4,t41456),(5,t41457),(8,t41458)])
theorem t19856_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,6,4,0,5] [] [] t19856 = true := by
  dsimp only [t19856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41454_ok,t41455_ok,t41456_ok,t41457_ok,t41458_ok]
  decide +kernel
def t19855 : CertTree := (.conflictDup 0 3 6 8)
theorem t19855_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,6,4,0,5] [] [] t19855 = true := by
  decide +kernel
def t19854 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t19854_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,4,0,5] [7] [] t19854 = true := by
  decide +kernel
def t7132 : CertTree := (.branch false t19872 [(2,t19873),(4,t19874),(6,t19875),(7,t19876),(9,t19877)])
theorem t7132_ok : checkTreeNode 11 72 7 [1,2,0,5,0,6,0,0,4,0] [] [] t7132 = true := by
  dsimp only [t7132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19872_ok,t19873_ok,t19874_ok,t19875_ok,t19876_ok,t19877_ok]
  decide +kernel
def t7131 : CertTree := (.branch false t19866 [(2,t19867),(5,t19868),(6,t19869),(7,t19870),(9,t19871)])
theorem t7131_ok : checkTreeNode 11 72 7 [1,2,0,5,6,0,0,0,4,0] [] [] t7131 = true := by
  dsimp only [t7131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19866_ok,t19867_ok,t19868_ok,t19869_ok,t19870_ok,t19871_ok]
  decide +kernel
def t7130 : CertTree := (.dual 10000 [(1111,p 0x1529492a99e398a18a40a51852882942),(2222,p 0x54a52489e318c),(2223,p 0xa52889e318c)] [])
theorem t7130_ok : checkTreeNode 11 72 7 [1,2,6,5,0,0,0,0,4,0] [] [] t7130 = true := by
  decide +kernel
def t7129 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t7129_ok : checkTreeNode 11 72 7 [1,2,0,5,0,0,0,0,4,0] [6] [] t7129 = true := by
  decide +kernel
def t7128 : CertTree := (.branch false t19860 [(2,t19861),(3,t19862),(4,t19863),(5,t19864),(6,t19865)])
theorem t7128_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,4,6,5] [] [] t7128 = true := by
  dsimp only [t7128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19860_ok,t19861_ok,t19862_ok,t19863_ok,t19864_ok,t19865_ok]
  decide +kernel
def t7127 : CertTree := (.branch false t19854 [(2,t19855),(3,t19856),(4,t19857),(5,t19858),(8,t19859)])
theorem t7127_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,6,4,0,5] [] [] t7127 = true := by
  dsimp only [t7127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19854_ok,t19855_ok,t19856_ok,t19857_ok,t19858_ok,t19859_ok]
  decide +kernel
end Pure11L72
