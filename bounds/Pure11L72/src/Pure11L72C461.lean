import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228858 : CertTree := (.conflictDup 0 3 6 10)
theorem t228858_ok : checkTreeNode 11 72 17 [1,11,14,4,9,6,16,2,5,3] [] [] t228858 = true := by
  decide +kernel
def t228857 : CertTree := (.dual 1 [] [])
theorem t228857_ok : checkTreeNode 11 72 17 [1,11,14,4,9,6,0,2,5,3] [16] [] t228857 = true := by
  decide +kernel
def t226471 : CertTree := (.conflictDup 1 3 6 10)
theorem t226471_ok : checkTreeNode 11 72 16 [1,5,15,12,4,14,7,2,8,3] [] [] t226471 = true := by
  decide +kernel
def t226470 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226470_ok : checkTreeNode 11 72 16 [1,5,0,12,4,14,7,2,8,3] [15] [] t226470 = true := by
  decide +kernel
def t226469 : CertTree := (.branch false t228857 [(6,t228858)])
theorem t226469_ok : checkTreeNode 11 72 16 [1,11,14,4,9,6,0,2,5,3] [] [] t226469 = true := by
  dsimp only [t226469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228857_ok,t228858_ok]
  decide +kernel
def t221740 : CertTree := (.conflictDup 5 8 8 10)
theorem t221740_ok : checkTreeNode 11 72 15 [1,7,5,0,4,6,9,2,14,3] [] [] t221740 = true := by
  decide +kernel
def t221739 : CertTree := (.conflictDup 2 4 4 7)
theorem t221739_ok : checkTreeNode 11 72 15 [1,7,5,14,4,6,9,2,0,3] [] [] t221739 = true := by
  decide +kernel
def t221738 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221738_ok : checkTreeNode 11 72 15 [1,7,5,0,4,6,9,2,0,3] [14] [] t221738 = true := by
  decide +kernel
def t221737 : CertTree := (.conflictDup 5 7 8 10)
theorem t221737_ok : checkTreeNode 11 72 15 [1,6,5,0,4,9,8,2,14,3] [] [] t221737 = true := by
  decide +kernel
def t221736 : CertTree := (.conflictDup 2 4 5 8)
theorem t221736_ok : checkTreeNode 11 72 15 [1,6,5,14,4,9,8,2,0,3] [] [] t221736 = true := by
  decide +kernel
def t221735 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t221735_ok : checkTreeNode 11 72 15 [1,6,5,0,4,9,8,2,0,3] [14] [] t221735 = true := by
  decide +kernel
def t221734 : CertTree := (.branch false t226470 [(2,t226471)])
theorem t221734_ok : checkTreeNode 11 72 15 [1,5,0,12,4,14,7,2,8,3] [] [] t221734 = true := by
  dsimp only [t221734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226470_ok,t226471_ok]
  decide +kernel
def t221733 : CertTree := (.conflictDup 0 3 6 10)
theorem t221733_ok : checkTreeNode 11 72 15 [1,5,14,12,4,0,7,2,8,3] [] [] t221733 = true := by
  decide +kernel
def t221732 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221732_ok : checkTreeNode 11 72 15 [1,5,0,12,4,0,7,2,8,3] [14] [] t221732 = true := by
  decide +kernel
def t221731 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221731_ok : checkTreeNode 11 72 15 [1,11,0,4,9,6,14,2,5,3] [] [] t221731 = true := by
  decide +kernel
def t221730 : CertTree := (.advance 4 6 t226469)
theorem t221730_ok : checkTreeNode 11 72 15 [1,11,14,4,9,6,0,2,5,3] [] [] t221730 = true := by
  dsimp only [t221730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226469_ok]
  decide +kernel
def t221729 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221729_ok : checkTreeNode 11 72 15 [1,11,0,4,9,6,0,2,5,3] [14] [] t221729 = true := by
  decide +kernel
def t221728 : CertTree := (.conflictDup 1 4 6 10)
theorem t221728_ok : checkTreeNode 11 72 15 [1,11,9,4,0,6,14,2,5,3] [] [] t221728 = true := by
  decide +kernel
def t221727 : CertTree := (.conflictDup 1 3 4 6)
theorem t221727_ok : checkTreeNode 11 72 15 [1,11,9,4,14,6,0,2,5,3] [] [] t221727 = true := by
  decide +kernel
def t221726 : CertTree := (.dual 5 [(1,p 0x1320e61a3148),(1,p 0x294a)] [])
theorem t221726_ok : checkTreeNode 11 72 15 [1,11,9,4,0,6,0,2,5,3] [14] [] t221726 = true := by
  decide +kernel
def t210785 : CertTree := (.branch false t221738 [(3,t221739),(8,t221740)])
theorem t210785_ok : checkTreeNode 11 72 14 [1,7,5,0,4,6,9,2,0,3] [] [] t210785 = true := by
  dsimp only [t210785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221738_ok,t221739_ok,t221740_ok]
  decide +kernel
def t210784 : CertTree := (.branch false t221735 [(3,t221736),(8,t221737)])
theorem t210784_ok : checkTreeNode 11 72 14 [1,6,5,0,4,9,8,2,0,3] [] [] t210784 = true := by
  dsimp only [t210784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221735_ok,t221736_ok,t221737_ok]
  decide +kernel
def t210783 : CertTree := (.branch false t221732 [(2,t221733),(5,t221734)])
theorem t210783_ok : checkTreeNode 11 72 14 [1,5,0,12,4,0,7,2,8,3] [] [] t210783 = true := by
  dsimp only [t210783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221732_ok,t221733_ok,t221734_ok]
  decide +kernel
def t210782 : CertTree := (.branch false t221729 [(2,t221730),(6,t221731)])
theorem t210782_ok : checkTreeNode 11 72 14 [1,11,0,4,9,6,0,2,5,3] [] [] t210782 = true := by
  dsimp only [t210782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221729_ok,t221730_ok,t221731_ok]
  decide +kernel
def t210781 : CertTree := (.branch false t221726 [(4,t221727),(6,t221728)])
theorem t210781_ok : checkTreeNode 11 72 14 [1,11,9,4,0,6,0,2,5,3] [] [] t210781 = true := by
  dsimp only [t210781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221726_ok,t221727_ok,t221728_ok]
  decide +kernel
def t189487 : CertTree := (.advance 0 3 t210785)
theorem t189487_ok : checkTreeNode 11 72 13 [1,7,5,0,4,6,9,2,0,3] [] [] t189487 = true := by
  dsimp only [t189487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210785_ok]
  decide +kernel
def t189486 : CertTree := (.advance 4 6 t210784)
theorem t189486_ok : checkTreeNode 11 72 13 [1,6,5,0,4,9,8,2,0,3] [] [] t189486 = true := by
  dsimp only [t189486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210784_ok]
  decide +kernel
def t189485 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t189485_ok : checkTreeNode 11 72 13 [1,5,0,0,4,12,7,2,8,3] [] [] t189485 = true := by
  decide +kernel
def t189484 : CertTree := (.advance 7 10 t210783)
theorem t189484_ok : checkTreeNode 11 72 13 [1,5,0,12,4,0,7,2,8,3] [] [] t189484 = true := by
  dsimp only [t189484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210783_ok]
  decide +kernel
def t189483 : CertTree := (.conflictDup 1 3 6 9)
theorem t189483_ok : checkTreeNode 11 72 13 [1,5,12,0,4,0,7,2,8,3] [] [] t189483 = true := by
  decide +kernel
def t189482 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t189482_ok : checkTreeNode 11 72 13 [1,5,0,0,4,0,7,2,8,3] [12] [] t189482 = true := by
  decide +kernel
def t189481 : CertTree := (.conflictDup 5 7 8 10)
theorem t189481_ok : checkTreeNode 11 72 13 [1,5,0,9,4,7,8,2,12,3] [] [] t189481 = true := by
  decide +kernel
def t189480 : CertTree := (.conflictDup 1 3 5 8)
theorem t189480_ok : checkTreeNode 11 72 13 [1,5,12,9,4,7,8,2,0,3] [] [] t189480 = true := by
  decide +kernel
def t189479 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189479_ok : checkTreeNode 11 72 13 [1,5,0,9,4,7,8,2,0,3] [12] [] t189479 = true := by
  decide +kernel
def t189478 : CertTree := (.conflictDup 5 7 7 10)
theorem t189478_ok : checkTreeNode 11 72 13 [1,5,0,7,4,9,8,2,12,3] [] [] t189478 = true := by
  decide +kernel
def t189477 : CertTree := (.conflictDup 2 4 5 8)
theorem t189477_ok : checkTreeNode 11 72 13 [1,5,12,7,4,9,8,2,0,3] [] [] t189477 = true := by
  decide +kernel
def t189476 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189476_ok : checkTreeNode 11 72 13 [1,5,0,7,4,9,8,2,0,3] [12] [] t189476 = true := by
  decide +kernel
def t189475 : CertTree := (.advance 3 5 t210782)
theorem t189475_ok : checkTreeNode 11 72 13 [1,11,0,4,9,6,0,2,5,3] [] [] t189475 = true := by
  dsimp only [t189475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210782_ok]
  decide +kernel
def t189474 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t189474_ok : checkTreeNode 11 72 13 [1,0,9,4,11,6,12,2,5,3] [] [] t189474 = true := by
  decide +kernel
def t189473 : CertTree := (.conflictDup 1 3 3 6)
theorem t189473_ok : checkTreeNode 11 72 13 [1,12,9,4,11,6,0,2,5,3] [] [] t189473 = true := by
  decide +kernel
def t189472 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189472_ok : checkTreeNode 11 72 13 [1,0,9,4,11,6,0,2,5,3] [12] [] t189472 = true := by
  decide +kernel
def t189471 : CertTree := (.advance 2 4 t210781)
theorem t189471_ok : checkTreeNode 11 72 13 [1,11,9,4,0,6,0,2,5,3] [] [] t189471 = true := by
  dsimp only [t189471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210781_ok]
  decide +kernel
def t189470 : CertTree := (.conflictDup 4 6 6 9)
theorem t189470_ok : checkTreeNode 11 72 13 [1,8,0,4,6,12,5,2,11,3] [] [] t189470 = true := by
  decide +kernel
def t189469 : CertTree := (.conflictDup 2 4 7 10)
theorem t189469_ok : checkTreeNode 11 72 13 [1,8,12,4,6,0,5,2,11,3] [] [] t189469 = true := by
  decide +kernel
def t189468 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189468_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,5,2,11,3] [12] [] t189468 = true := by
  decide +kernel
def t189467 : CertTree := (.conflictDup 2 4 8 10)
theorem t189467_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,5,2,12,3] [] [] t189467 = true := by
  decide +kernel
def t189466 : CertTree := (.conflictDup 1 3 5 8)
theorem t189466_ok : checkTreeNode 11 72 13 [1,8,11,4,6,12,5,2,0,3] [] [] t189466 = true := by
  decide +kernel
def t189465 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t189465_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,5,2,0,3] [12] [] t189465 = true := by
  decide +kernel
def t159389 : CertTree := (.advance 1 3 t189487)
theorem t159389_ok : checkTreeNode 11 72 12 [1,7,5,0,4,6,9,2,0,3] [] [] t159389 = true := by
  dsimp only [t159389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189487_ok]
  decide +kernel
def t159388 : CertTree := (.advance 0 3 t189486)
theorem t159388_ok : checkTreeNode 11 72 12 [1,6,5,0,4,9,8,2,0,3] [] [] t159388 = true := by
  dsimp only [t159388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189486_ok]
  decide +kernel
def t159387 : CertTree := (.branch false t189482 [(2,t189483),(3,t189484),(5,t189485)])
theorem t159387_ok : checkTreeNode 11 72 12 [1,5,0,0,4,0,7,2,8,3] [] [] t159387 = true := by
  dsimp only [t159387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189482_ok,t189483_ok,t189484_ok,t189485_ok]
  decide +kernel
def t159386 : CertTree := (.conflictDup 3 5 8 10)
theorem t159386_ok : checkTreeNode 11 72 12 [1,5,0,10,4,8,7,2,11,3] [] [] t159386 = true := by
  decide +kernel
def t159385 : CertTree := (.conflictDup 0 3 5 8)
theorem t159385_ok : checkTreeNode 11 72 12 [1,5,11,10,4,8,7,2,0,3] [] [] t159385 = true := by
  decide +kernel
def t159384 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159384_ok : checkTreeNode 11 72 12 [1,5,0,10,4,8,7,2,0,3] [11] [] t159384 = true := by
  decide +kernel
def t159383 : CertTree := (.conflictDup 4 6 8 10)
theorem t159383_ok : checkTreeNode 11 72 12 [1,5,0,8,4,10,7,2,11,3] [] [] t159383 = true := by
  decide +kernel
def t159382 : CertTree := (.conflictDup 2 4 5 8)
theorem t159382_ok : checkTreeNode 11 72 12 [1,5,11,8,4,10,7,2,0,3] [] [] t159382 = true := by
  decide +kernel
def t159381 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159381_ok : checkTreeNode 11 72 12 [1,5,0,8,4,10,7,2,0,3] [11] [] t159381 = true := by
  decide +kernel
def t159380 : CertTree := (.conflictDup 0 3 7 10)
theorem t159380_ok : checkTreeNode 11 72 12 [1,5,10,8,4,0,7,2,11,3] [] [] t159380 = true := by
  decide +kernel
def t159379 : CertTree := (.conflictDup 2 4 5 7)
theorem t159379_ok : checkTreeNode 11 72 12 [1,5,10,8,4,11,7,2,0,3] [] [] t159379 = true := by
  decide +kernel
def t159378 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159378_ok : checkTreeNode 11 72 12 [1,5,10,8,4,0,7,2,0,3] [11] [] t159378 = true := by
  decide +kernel
def t159377 : CertTree := (.branch false t189479 [(2,t189480),(8,t189481)])
theorem t159377_ok : checkTreeNode 11 72 12 [1,5,0,9,4,7,8,2,0,3] [] [] t159377 = true := by
  dsimp only [t159377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189479_ok,t189480_ok,t189481_ok]
  decide +kernel
def t159376 : CertTree := (.branch false t189476 [(2,t189477),(8,t189478)])
theorem t159376_ok : checkTreeNode 11 72 12 [1,5,0,7,4,9,8,2,0,3] [] [] t159376 = true := by
  dsimp only [t159376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189476_ok,t189477_ok,t189478_ok]
  decide +kernel
def t159375 : CertTree := (.conflictDup 3 5 6 8)
theorem t159375_ok : checkTreeNode 11 72 12 [1,0,0,4,9,6,11,2,5,3] [] [] t159375 = true := by
  decide +kernel
def t159374 : CertTree := (.conflictDup 2 4 4 6)
theorem t159374_ok : checkTreeNode 11 72 12 [1,0,11,4,9,6,0,2,5,3] [] [] t159374 = true := by
  decide +kernel
def t159373 : CertTree := (.advance 0 2 t189475)
theorem t159373_ok : checkTreeNode 11 72 12 [1,11,0,4,9,6,0,2,5,3] [] [] t159373 = true := by
  dsimp only [t159373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189475_ok]
  decide +kernel
def t159372 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t159372_ok : checkTreeNode 11 72 12 [1,0,0,4,9,6,0,2,5,3] [11] [] t159372 = true := by
  decide +kernel
def t159371 : CertTree := (.conflictDup 2 4 6 8)
theorem t159371_ok : checkTreeNode 11 72 12 [1,0,9,4,0,6,11,2,5,3] [] [] t159371 = true := by
  decide +kernel
def t159370 : CertTree := (.branch false t189472 [(1,t189473),(6,t189474)])
theorem t159370_ok : checkTreeNode 11 72 12 [1,0,9,4,11,6,0,2,5,3] [] [] t159370 = true := by
  dsimp only [t159370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189472_ok,t189473_ok,t189474_ok]
  decide +kernel
def t159369 : CertTree := (.advance 0 2 t189471)
theorem t159369_ok : checkTreeNode 11 72 12 [1,11,9,4,0,6,0,2,5,3] [] [] t159369 = true := by
  dsimp only [t159369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189471_ok]
  decide +kernel
def t159368 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t159368_ok : checkTreeNode 11 72 12 [1,0,9,4,0,6,0,2,5,3] [11] [] t159368 = true := by
  decide +kernel
def t159367 : CertTree := (.branch false t189468 [(2,t189469),(5,t189470)])
theorem t159367_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,5,2,11,3] [] [] t159367 = true := by
  dsimp only [t159367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189468_ok,t189469_ok,t189470_ok]
  decide +kernel
def t159366 : CertTree := (.dual 10002 [(1333,p 0x54a4a0524e2c418820c2),(334,p 0x2a525029270e18c4)] [])
theorem t159366_ok : checkTreeNode 11 72 12 [1,8,0,4,6,11,5,2,0,3] [] [] t159366 = true := by
  decide +kernel
def t159365 : CertTree := (.branch false t189465 [(5,t189466),(8,t189467)])
theorem t159365_ok : checkTreeNode 11 72 12 [1,8,11,4,6,0,5,2,0,3] [] [] t159365 = true := by
  dsimp only [t159365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189465_ok,t189466_ok,t189467_ok]
  decide +kernel
def t159364 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t159364_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,5,2,0,3] [11] [] t159364 = true := by
  decide +kernel
def t122964 : CertTree := (.advance 6 8 t159389)
theorem t122964_ok : checkTreeNode 11 72 11 [1,7,5,0,4,6,9,2,0,3] [] [] t122964 = true := by
  dsimp only [t122964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159389_ok]
  decide +kernel
def t122963 : CertTree := (.advance 1 3 t159388)
theorem t122963_ok : checkTreeNode 11 72 11 [1,6,5,0,4,9,8,2,0,3] [] [] t122963 = true := by
  dsimp only [t122963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159388_ok]
  decide +kernel
def t122962 : CertTree := (.advance 8 10 t159387)
theorem t122962_ok : checkTreeNode 11 72 11 [1,5,0,0,4,0,7,2,8,3] [] [] t122962 = true := by
  dsimp only [t122962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159387_ok]
  decide +kernel
def t122961 : CertTree := (.conflictDup 5 7 7 10)
theorem t122961_ok : checkTreeNode 11 72 11 [1,5,0,0,4,8,7,2,10,3] [] [] t122961 = true := by
  decide +kernel
def t122960 : CertTree := (.branch false t159384 [(2,t159385),(8,t159386)])
theorem t122960_ok : checkTreeNode 11 72 11 [1,5,0,10,4,8,7,2,0,3] [] [] t122960 = true := by
  dsimp only [t122960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159384_ok,t159385_ok,t159386_ok]
  decide +kernel
def t122959 : CertTree := (.conflictDup 1 3 5 7)
theorem t122959_ok : checkTreeNode 11 72 11 [1,5,10,0,4,8,7,2,0,3] [] [] t122959 = true := by
  decide +kernel
def t122958 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t122958_ok : checkTreeNode 11 72 11 [1,5,0,0,4,8,7,2,0,3] [10] [] t122958 = true := by
  decide +kernel
def t122957 : CertTree := (.conflictDup 3 5 7 9)
theorem t122957_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,7,2,10,3] [] [] t122957 = true := by
  decide +kernel
def t122956 : CertTree := (.branch false t159381 [(2,t159382),(8,t159383)])
theorem t122956_ok : checkTreeNode 11 72 11 [1,5,0,8,4,10,7,2,0,3] [] [] t122956 = true := by
  dsimp only [t122956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159381_ok,t159382_ok,t159383_ok]
  decide +kernel
def t122955 : CertTree := (.branch false t159378 [(5,t159379),(8,t159380)])
theorem t122955_ok : checkTreeNode 11 72 11 [1,5,10,8,4,0,7,2,0,3] [] [] t122955 = true := by
  dsimp only [t122955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159378_ok,t159379_ok,t159380_ok]
  decide +kernel
def t122954 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122954_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,7,2,0,3] [10] [] t122954 = true := by
  decide +kernel
def t122953 : CertTree := (.conflictDup 1 3 8 10)
theorem t122953_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,7,2,10,3] [] [] t122953 = true := by
  decide +kernel
def t122952 : CertTree := (.conflictDup 0 3 4 6)
theorem t122952_ok : checkTreeNode 11 72 11 [1,5,8,0,4,10,7,2,0,3] [] [] t122952 = true := by
  decide +kernel
def t122951 : CertTree := (.conflictDup 0 3 3 5)
theorem t122951_ok : checkTreeNode 11 72 11 [1,5,8,10,4,0,7,2,0,3] [] [] t122951 = true := by
  decide +kernel
def t122950 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122950_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,7,2,0,3] [10] [] t122950 = true := by
  decide +kernel
def t122949 : CertTree := (.advance 4 6 t159377)
theorem t122949_ok : checkTreeNode 11 72 11 [1,5,0,9,4,7,8,2,0,3] [] [] t122949 = true := by
  dsimp only [t122949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159377_ok]
  decide +kernel
def t122948 : CertTree := (.conflictDup 0 3 7 10)
theorem t122948_ok : checkTreeNode 11 72 11 [1,5,9,8,4,7,0,2,10,3] [] [] t122948 = true := by
  decide +kernel
def t122947 : CertTree := (.conflictDup 3 5 6 8)
theorem t122947_ok : checkTreeNode 11 72 11 [1,5,9,8,4,7,10,2,0,3] [] [] t122947 = true := by
  decide +kernel
def t122946 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122946_ok : checkTreeNode 11 72 11 [1,5,9,8,4,7,0,2,0,3] [10] [] t122946 = true := by
  decide +kernel
def t122945 : CertTree := (.advance 3 5 t159376)
theorem t122945_ok : checkTreeNode 11 72 11 [1,5,0,7,4,9,8,2,0,3] [] [] t122945 = true := by
  dsimp only [t122945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159376_ok]
  decide +kernel
def t122944 : CertTree := (.branch false t159372 [(1,t159373),(2,t159374),(6,t159375)])
theorem t122944_ok : checkTreeNode 11 72 11 [1,0,0,4,9,6,0,2,5,3] [] [] t122944 = true := by
  dsimp only [t122944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159372_ok,t159373_ok,t159374_ok,t159375_ok]
  decide +kernel
def t122943 : CertTree := (.branch false t159368 [(1,t159369),(4,t159370),(6,t159371)])
theorem t122943_ok : checkTreeNode 11 72 11 [1,0,9,4,0,6,0,2,5,3] [] [] t122943 = true := by
  dsimp only [t122943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159368_ok,t159369_ok,t159370_ok,t159371_ok]
  decide +kernel
def t122942 : CertTree := (.branch false t159364 [(2,t159365),(5,t159366),(8,t159367)])
theorem t122942_ok : checkTreeNode 11 72 11 [1,8,0,4,6,0,5,2,0,3] [] [] t122942 = true := by
  dsimp only [t122942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159364_ok,t159365_ok,t159366_ok,t159367_ok]
  decide +kernel
def t84332 : CertTree := (.conflictDup 2 4 8 10)
theorem t84332_ok : checkTreeNode 11 72 10 [1,0,5,7,4,0,6,2,9,3] [] [] t84332 = true := by
  decide +kernel
def t84331 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t84331_ok : checkTreeNode 11 72 10 [1,0,5,7,4,9,6,2,0,3] [] [] t84331 = true := by
  decide +kernel
def t84330 : CertTree := (.dual 16 [(1,p 0x54a4a0524e4483143188),(2,p 0x2a5250252722318a),(1,p 0x318c)] [])
theorem t84330_ok : checkTreeNode 11 72 10 [1,9,5,7,4,0,6,2,0,3] [] [] t84330 = true := by
  decide +kernel
def t84329 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84329_ok : checkTreeNode 11 72 10 [1,0,5,7,4,0,6,2,0,3] [9] [] t84329 = true := by
  decide +kernel
def t84328 : CertTree := (.conflictDup 1 3 8 10)
theorem t84328_ok : checkTreeNode 11 72 10 [1,7,5,0,4,6,0,2,9,3] [] [] t84328 = true := by
  decide +kernel
def t84327 : CertTree := (.advance 4 6 t122964)
theorem t84327_ok : checkTreeNode 11 72 10 [1,7,5,0,4,6,9,2,0,3] [] [] t84327 = true := by
  dsimp only [t84327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122964_ok]
  decide +kernel
def t84326 : CertTree := (.conflictDup 0 3 3 5)
theorem t84326_ok : checkTreeNode 11 72 10 [1,7,5,9,4,6,0,2,0,3] [] [] t84326 = true := by
  decide +kernel
def t84325 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2906),(833,p 0xa94940839c2908)] [])
theorem t84325_ok : checkTreeNode 11 72 10 [1,7,5,0,4,6,0,2,0,3] [9] [] t84325 = true := by
  decide +kernel
def t84324 : CertTree := (.conflictDup 0 3 8 10)
theorem t84324_ok : checkTreeNode 11 72 10 [1,6,5,0,4,0,8,2,9,3] [] [] t84324 = true := by
  decide +kernel
def t84323 : CertTree := (.advance 6 8 t122963)
theorem t84323_ok : checkTreeNode 11 72 10 [1,6,5,0,4,9,8,2,0,3] [] [] t84323 = true := by
  dsimp only [t84323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122963_ok]
  decide +kernel
def t84322 : CertTree := (.dual 16 [(1,p 0x54a4a0524e4483143188),(2,p 0x2a5250252722318a),(1,p 0x318c)] [])
theorem t84322_ok : checkTreeNode 11 72 10 [1,6,5,9,4,0,8,2,0,3] [] [] t84322 = true := by
  decide +kernel
def t84321 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t84321_ok : checkTreeNode 11 72 10 [1,6,5,0,4,0,8,2,0,3] [9] [] t84321 = true := by
  decide +kernel
def t84320 : CertTree := (.advance 7 9 t122962)
theorem t84320_ok : checkTreeNode 11 72 10 [1,5,0,0,4,0,7,2,8,3] [] [] t84320 = true := by
  dsimp only [t84320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122962_ok]
  decide +kernel
def t84319 : CertTree := (.branch false t122958 [(2,t122959),(3,t122960),(8,t122961)])
theorem t84319_ok : checkTreeNode 11 72 10 [1,5,0,0,4,8,7,2,0,3] [] [] t84319 = true := by
  dsimp only [t84319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122958_ok,t122959_ok,t122960_ok,t122961_ok]
  decide +kernel
def t84318 : CertTree := (.branch false t122954 [(2,t122955),(5,t122956),(8,t122957)])
theorem t84318_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,7,2,0,3] [] [] t84318 = true := by
  dsimp only [t84318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122954_ok,t122955_ok,t122956_ok,t122957_ok]
  decide +kernel
def t84317 : CertTree := (.branch false t122950 [(3,t122951),(5,t122952),(8,t122953)])
theorem t84317_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,7,2,0,3] [] [] t84317 = true := by
  dsimp only [t84317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122950_ok,t122951_ok,t122952_ok,t122953_ok]
  decide +kernel
def t84316 : CertTree := (.conflictDup 4 6 7 9)
theorem t84316_ok : checkTreeNode 11 72 10 [1,5,0,0,4,7,8,2,9,3] [] [] t84316 = true := by
  decide +kernel
def t84315 : CertTree := (.advance 6 8 t122949)
theorem t84315_ok : checkTreeNode 11 72 10 [1,5,0,9,4,7,8,2,0,3] [] [] t84315 = true := by
  dsimp only [t84315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122949_ok]
  decide +kernel
def t84314 : CertTree := (.conflictDup 0 3 5 7)
theorem t84314_ok : checkTreeNode 11 72 10 [1,5,9,0,4,7,8,2,0,3] [] [] t84314 = true := by
  decide +kernel
def t84313 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t84313_ok : checkTreeNode 11 72 10 [1,5,0,0,4,7,8,2,0,3] [9] [] t84313 = true := by
  decide +kernel
def t84312 : CertTree := (.conflictDup 3 5 8 10)
theorem t84312_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,0,2,9,3] [] [] t84312 = true := by
  decide +kernel
def t84311 : CertTree := (.conflictDup 4 6 6 8)
theorem t84311_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,9,2,0,3] [] [] t84311 = true := by
  decide +kernel
def t84310 : CertTree := (.branch false t122946 [(6,t122947),(8,t122948)])
theorem t84310_ok : checkTreeNode 11 72 10 [1,5,9,8,4,7,0,2,0,3] [] [] t84310 = true := by
  dsimp only [t84310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122946_ok,t122947_ok,t122948_ok]
  decide +kernel
def t84309 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84309_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,0,2,0,3] [9] [] t84309 = true := by
  decide +kernel
def t84308 : CertTree := (.conflictDup 0 3 7 10)
theorem t84308_ok : checkTreeNode 11 72 10 [1,5,8,0,4,7,0,2,9,3] [] [] t84308 = true := by
  decide +kernel
def t84307 : CertTree := (.conflictDup 4 6 6 8)
theorem t84307_ok : checkTreeNode 11 72 10 [1,5,8,0,4,7,9,2,0,3] [] [] t84307 = true := by
  decide +kernel
def t84306 : CertTree := (.conflictDup 1 3 3 5)
theorem t84306_ok : checkTreeNode 11 72 10 [1,5,8,9,4,7,0,2,0,3] [] [] t84306 = true := by
  decide +kernel
def t84305 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2906),(833,p 0xa94940839c2908)] [])
theorem t84305_ok : checkTreeNode 11 72 10 [1,5,8,0,4,7,0,2,0,3] [9] [] t84305 = true := by
  decide +kernel
def t84304 : CertTree := (.conflictDup 3 5 7 9)
theorem t84304_ok : checkTreeNode 11 72 10 [1,5,0,7,4,0,8,2,9,3] [] [] t84304 = true := by
  decide +kernel
def t84303 : CertTree := (.advance 6 8 t122945)
theorem t84303_ok : checkTreeNode 11 72 10 [1,5,0,7,4,9,8,2,0,3] [] [] t84303 = true := by
  dsimp only [t84303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122945_ok]
  decide +kernel
def t84302 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t84302_ok : checkTreeNode 11 72 10 [1,5,9,7,4,0,8,2,0,3] [] [] t84302 = true := by
  decide +kernel
def t84301 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t84301_ok : checkTreeNode 11 72 10 [1,5,0,7,4,0,8,2,0,3] [9] [] t84301 = true := by
  decide +kernel
def t84300 : CertTree := (.conflictDup 4 6 8 10)
theorem t84300_ok : checkTreeNode 11 72 10 [1,5,0,7,4,8,0,2,9,3] [] [] t84300 = true := by
  decide +kernel
def t84299 : CertTree := (.conflictDup 3 5 6 8)
theorem t84299_ok : checkTreeNode 11 72 10 [1,5,0,7,4,8,9,2,0,3] [] [] t84299 = true := by
  decide +kernel
def t84298 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t84298_ok : checkTreeNode 11 72 10 [1,5,9,7,4,8,0,2,0,3] [] [] t84298 = true := by
  decide +kernel
def t84297 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84297_ok : checkTreeNode 11 72 10 [1,5,0,7,4,8,0,2,0,3] [9] [] t84297 = true := by
  decide +kernel
def t84296 : CertTree := (.conflictDup 1 3 8 10)
theorem t84296_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,8,2,9,3] [] [] t84296 = true := by
  decide +kernel
def t84295 : CertTree := (.conflictDup 0 3 4 6)
theorem t84295_ok : checkTreeNode 11 72 10 [1,5,7,0,4,9,8,2,0,3] [] [] t84295 = true := by
  decide +kernel
def t84294 : CertTree := (.conflictDup 0 3 3 5)
theorem t84294_ok : checkTreeNode 11 72 10 [1,5,7,9,4,0,8,2,0,3] [] [] t84294 = true := by
  decide +kernel
def t84293 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t84293_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,8,2,0,3] [9] [] t84293 = true := by
  decide +kernel
def t84292 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c629048e1882)] [])
theorem t84292_ok : checkTreeNode 11 72 10 [1,0,0,4,0,6,9,2,5,3] [] [] t84292 = true := by
  decide +kernel
def t84291 : CertTree := (.advance 7 10 t122944)
theorem t84291_ok : checkTreeNode 11 72 10 [1,0,0,4,9,6,0,2,5,3] [] [] t84291 = true := by
  dsimp only [t84291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122944_ok]
  decide +kernel
def t84290 : CertTree := (.advance 7 10 t122943)
theorem t84290_ok : checkTreeNode 11 72 10 [1,0,9,4,0,6,0,2,5,3] [] [] t84290 = true := by
  dsimp only [t84290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122943_ok]
  decide +kernel
def t84289 : CertTree := (.conflictDup 0 2 7 10)
theorem t84289_ok : checkTreeNode 11 72 10 [1,9,0,4,0,6,0,2,5,3] [] [] t84289 = true := by
  decide +kernel
def t84288 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t84288_ok : checkTreeNode 11 72 10 [1,0,0,4,0,6,0,2,5,3] [9] [] t84288 = true := by
  decide +kernel
def t84287 : CertTree := (.conflictDup 2 4 8 10)
theorem t84287_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,5,2,9,3] [] [] t84287 = true := by
  decide +kernel
def t84286 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t84286_ok : checkTreeNode 11 72 10 [1,0,8,4,6,9,5,2,0,3] [] [] t84286 = true := by
  decide +kernel
def t84285 : CertTree := (.conflictDup 0 2 3 5)
theorem t84285_ok : checkTreeNode 11 72 10 [1,9,8,4,6,0,5,2,0,3] [] [] t84285 = true := by
  decide +kernel
def t84284 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84284_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,5,2,0,3] [9] [] t84284 = true := by
  decide +kernel
def t84283 : CertTree := (.advance 3 5 t122942)
theorem t84283_ok : checkTreeNode 11 72 10 [1,8,0,4,6,0,5,2,0,3] [] [] t84283 = true := by
  dsimp only [t84283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122942_ok]
  decide +kernel
def t84282 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t84282_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,5,2,9,3] [] [] t84282 = true := by
  decide +kernel
def t84281 : CertTree := (.conflictDup 3 5 5 7)
theorem t84281_ok : checkTreeNode 11 72 10 [1,0,6,4,9,8,5,2,0,3] [] [] t84281 = true := by
  decide +kernel
def t84280 : CertTree := (.conflictDup 1 3 5 8)
theorem t84280_ok : checkTreeNode 11 72 10 [1,9,6,4,0,8,5,2,0,3] [] [] t84280 = true := by
  decide +kernel
def t84279 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t84279_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,5,2,0,3] [9] [] t84279 = true := by
  decide +kernel
def t84278 : CertTree := (.conflictDup 3 5 8 10)
theorem t84278_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,5,2,9,3] [] [] t84278 = true := by
  decide +kernel
def t84277 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t84277_ok : checkTreeNode 11 72 10 [1,0,6,4,8,9,5,2,0,3] [] [] t84277 = true := by
  decide +kernel
def t84276 : CertTree := (.conflictDup 0 2 2 4)
theorem t84276_ok : checkTreeNode 11 72 10 [1,9,6,4,8,0,5,2,0,3] [] [] t84276 = true := by
  decide +kernel
def t84275 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t84275_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,5,2,0,3] [9] [] t84275 = true := by
  decide +kernel
def t50300 : CertTree := (.branch false t84329 [(1,t84330),(5,t84331),(8,t84332)])
theorem t50300_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,6,2,0,3] [] [] t50300 = true := by
  dsimp only [t50300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84329_ok,t84330_ok,t84331_ok,t84332_ok]
  decide +kernel
def t50299 : CertTree := (.conflictDup 3 5 8 10)
theorem t50299_ok : checkTreeNode 11 72 9 [1,0,5,7,4,6,0,2,8,3] [] [] t50299 = true := by
  decide +kernel
def t50298 : CertTree := (.conflictDup 4 6 6 8)
theorem t50298_ok : checkTreeNode 11 72 9 [1,0,5,7,4,6,8,2,0,3] [] [] t50298 = true := by
  decide +kernel
def t50297 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t50297_ok : checkTreeNode 11 72 9 [1,8,5,7,4,6,0,2,0,3] [] [] t50297 = true := by
  decide +kernel
def t50296 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50296_ok : checkTreeNode 11 72 9 [1,0,5,7,4,6,0,2,0,3] [8] [] t50296 = true := by
  decide +kernel
def t50295 : CertTree := (.branch false t84325 [(3,t84326),(6,t84327),(8,t84328)])
theorem t50295_ok : checkTreeNode 11 72 9 [1,7,5,0,4,6,0,2,0,3] [] [] t50295 = true := by
  dsimp only [t50295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84325_ok,t84326_ok,t84327_ok,t84328_ok]
  decide +kernel
def t50294 : CertTree := (.conflictDup 2 4 8 10)
theorem t50294_ok : checkTreeNode 11 72 9 [1,0,5,6,4,0,7,2,8,3] [] [] t50294 = true := by
  decide +kernel
def t50293 : CertTree := (.conflictDup 2 5 5 7)
theorem t50293_ok : checkTreeNode 11 72 9 [1,0,5,6,4,8,7,2,0,3] [] [] t50293 = true := by
  decide +kernel
def t50292 : CertTree := (.conflictDup 0 2 6 8)
theorem t50292_ok : checkTreeNode 11 72 9 [1,8,5,6,4,0,7,2,0,3] [] [] t50292 = true := by
  decide +kernel
def t50291 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t50291_ok : checkTreeNode 11 72 9 [1,0,5,6,4,0,7,2,0,3] [8] [] t50291 = true := by
  decide +kernel
def t50290 : CertTree := (.conflictDup 1 3 8 10)
theorem t50290_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,0,2,8,3] [] [] t50290 = true := by
  decide +kernel
def t50289 : CertTree := (.branch false t84321 [(3,t84322),(5,t84323),(8,t84324)])
theorem t50289_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,8,2,0,3] [] [] t50289 = true := by
  dsimp only [t50289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84321_ok,t84322_ok,t84323_ok,t84324_ok]
  decide +kernel
def t50288 : CertTree := (.conflictDup 0 3 4 6)
theorem t50288_ok : checkTreeNode 11 72 9 [1,6,5,0,4,8,0,2,0,3] [] [] t50288 = true := by
  decide +kernel
def t50287 : CertTree := (.conflictDup 0 3 3 5)
theorem t50287_ok : checkTreeNode 11 72 9 [1,6,5,8,4,0,0,2,0,3] [] [] t50287 = true := by
  decide +kernel
def t50286 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t50286_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,0,2,0,3] [8] [] t50286 = true := by
  decide +kernel
def t50285 : CertTree := (.conflictDup 6 8 8 10)
theorem t50285_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,8,2,7,3] [] [] t50285 = true := by
  decide +kernel
def t50284 : CertTree := (.conflictDup 4 6 7 10)
theorem t50284_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,0,2,7,3] [] [] t50284 = true := by
  decide +kernel
def t50283 : CertTree := (.conflictDup 3 5 7 10)
theorem t50283_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,0,2,7,3] [] [] t50283 = true := by
  decide +kernel
def t50282 : CertTree := (.dual 8 [(1,p 0x133463142908),(2,p 0x113463142908),(1,p 0xf3463142908)] [])
theorem t50282_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,0,2,7,3] [] [] t50282 = true := by
  decide +kernel
def t50281 : CertTree := (.dual 8 [(1,p 0x2668c628b1c318818c2),(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6),(1,p 0x3cd18c51618c6)] [])
theorem t50281_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,0,2,7,3] [8] [] t50281 = true := by
  decide +kernel
def t50280 : CertTree := (.advance 6 8 t84320)
theorem t50280_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,7,2,8,3] [] [] t50280 = true := by
  dsimp only [t50280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84320_ok]
  decide +kernel
def t50279 : CertTree := (.advance 6 8 t84319)
theorem t50279_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,7,2,0,3] [] [] t50279 = true := by
  dsimp only [t50279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84319_ok]
  decide +kernel
def t50278 : CertTree := (.advance 6 8 t84318)
theorem t50278_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,7,2,0,3] [] [] t50278 = true := by
  dsimp only [t50278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84318_ok]
  decide +kernel
def t50277 : CertTree := (.advance 6 8 t84317)
theorem t50277_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,7,2,0,3] [] [] t50277 = true := by
  dsimp only [t50277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84317_ok]
  decide +kernel
def t50276 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t50276_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,7,2,0,3] [8] [] t50276 = true := by
  decide +kernel
def t50275 : CertTree := (.conflictDup 4 6 8 10)
theorem t50275_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,0,2,8,3] [] [] t50275 = true := by
  decide +kernel
def t50274 : CertTree := (.branch false t84313 [(2,t84314),(3,t84315),(8,t84316)])
theorem t50274_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,8,2,0,3] [] [] t50274 = true := by
  dsimp only [t50274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84313_ok,t84314_ok,t84315_ok,t84316_ok]
  decide +kernel
def t50273 : CertTree := (.branch false t84309 [(2,t84310),(6,t84311),(8,t84312)])
theorem t50273_ok : checkTreeNode 11 72 9 [1,5,0,8,4,7,0,2,0,3] [] [] t50273 = true := by
  dsimp only [t50273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84309_ok,t84310_ok,t84311_ok,t84312_ok]
  decide +kernel
def t50272 : CertTree := (.branch false t84305 [(3,t84306),(6,t84307),(8,t84308)])
theorem t50272_ok : checkTreeNode 11 72 9 [1,5,8,0,4,7,0,2,0,3] [] [] t50272 = true := by
  dsimp only [t50272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84305_ok,t84306_ok,t84307_ok,t84308_ok]
  decide +kernel
def t50271 : CertTree := (.dual 10002 [(656,p 0xa94941528e610728f34518828c2),(164,p 0x54a4a0990730d1c318818c2),(983,p 0x15292810738b1c318818c2)] [])
theorem t50271_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,0,2,0,3] [8] [] t50271 = true := by
  decide +kernel
def t50270 : CertTree := (.conflictDup 3 5 8 10)
theorem t50270_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,0,2,8,3] [] [] t50270 = true := by
  decide +kernel
def t50269 : CertTree := (.branch false t84301 [(2,t84302),(5,t84303),(8,t84304)])
theorem t50269_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,8,2,0,3] [] [] t50269 = true := by
  dsimp only [t50269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84301_ok,t84302_ok,t84303_ok,t84304_ok]
  decide +kernel
def t50268 : CertTree := (.branch false t84297 [(2,t84298),(6,t84299),(8,t84300)])
theorem t50268_ok : checkTreeNode 11 72 9 [1,5,0,7,4,8,0,2,0,3] [] [] t50268 = true := by
  dsimp only [t50268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84297_ok,t84298_ok,t84299_ok,t84300_ok]
  decide +kernel
def t50267 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t50267_ok : checkTreeNode 11 72 9 [1,5,8,7,4,0,0,2,0,3] [] [] t50267 = true := by
  decide +kernel
def t50266 : CertTree := (.dual 10001 [(1250,p 0xa94941544731431882c418820c2),(313,p 0x54a4a089e318a1c318818c2),(312,p 0xa94940f34631418c6)] [])
theorem t50266_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,0,2,0,3] [8] [] t50266 = true := by
  decide +kernel
def t50265 : CertTree := (.conflictDup 0 3 7 10)
theorem t50265_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,0,2,8,3] [] [] t50265 = true := by
  decide +kernel
def t50264 : CertTree := (.branch false t84293 [(3,t84294),(5,t84295),(8,t84296)])
theorem t50264_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,8,2,0,3] [] [] t50264 = true := by
  dsimp only [t50264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84293_ok,t84294_ok,t84295_ok,t84296_ok]
  decide +kernel
def t50263 : CertTree := (.conflictDup 1 3 4 6)
theorem t50263_ok : checkTreeNode 11 72 9 [1,5,7,0,4,8,0,2,0,3] [] [] t50263 = true := by
  decide +kernel
def t50262 : CertTree := (.conflictDup 1 3 3 5)
theorem t50262_ok : checkTreeNode 11 72 9 [1,5,7,8,4,0,0,2,0,3] [] [] t50262 = true := by
  decide +kernel
def t50261 : CertTree := (.dual 16 [(2,p 0xa94941544731468a41842082102),(1,p 0xa94940f3c63142908)] [])
theorem t50261_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,0,2,0,3] [8] [] t50261 = true := by
  decide +kernel
def t50260 : CertTree := (.branch false t84288 [(1,t84289),(2,t84290),(4,t84291),(6,t84292)])
theorem t50260_ok : checkTreeNode 11 72 9 [1,0,0,4,0,6,0,2,5,3] [] [] t50260 = true := by
  dsimp only [t50260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84288_ok,t84289_ok,t84290_ok,t84291_ok,t84292_ok]
  decide +kernel
def t50259 : CertTree := (.conflictDup 3 5 7 9)
theorem t50259_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,5,2,8,3] [] [] t50259 = true := by
  decide +kernel
def t50258 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t50258_ok : checkTreeNode 11 72 9 [1,0,0,4,6,8,5,2,0,3] [] [] t50258 = true := by
  decide +kernel
def t50257 : CertTree := (.branch false t84284 [(1,t84285),(5,t84286),(8,t84287)])
theorem t50257_ok : checkTreeNode 11 72 9 [1,0,8,4,6,0,5,2,0,3] [] [] t50257 = true := by
  dsimp only [t50257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84284_ok,t84285_ok,t84286_ok,t84287_ok]
  decide +kernel
def t50256 : CertTree := (.advance 0 2 t84283)
theorem t50256_ok : checkTreeNode 11 72 9 [1,8,0,4,6,0,5,2,0,3] [] [] t50256 = true := by
  dsimp only [t50256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84283_ok]
  decide +kernel
def t50255 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t50255_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,5,2,0,3] [8] [] t50255 = true := by
  decide +kernel
def t50254 : CertTree := (.conflictDup 2 4 7 9)
theorem t50254_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,5,2,8,3] [] [] t50254 = true := by
  decide +kernel
def t50253 : CertTree := (.branch false t84279 [(1,t84280),(4,t84281),(8,t84282)])
theorem t50253_ok : checkTreeNode 11 72 9 [1,0,6,4,0,8,5,2,0,3] [] [] t50253 = true := by
  dsimp only [t50253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84279_ok,t84280_ok,t84281_ok,t84282_ok]
  decide +kernel
def t50252 : CertTree := (.branch false t84275 [(1,t84276),(5,t84277),(8,t84278)])
theorem t50252_ok : checkTreeNode 11 72 9 [1,0,6,4,8,0,5,2,0,3] [] [] t50252 = true := by
  dsimp only [t50252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84275_ok,t84276_ok,t84277_ok,t84278_ok]
  decide +kernel
def t50251 : CertTree := (.dual 5000 [(139,p 0x54a4a0524e45120a40c51852882942),(833,p 0x1529281293913452902946),(278,p 0x318c)] [])
theorem t50251_ok : checkTreeNode 11 72 9 [1,8,6,4,0,0,5,2,0,3] [] [] t50251 = true := by
  decide +kernel
def t50250 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t50250_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,5,2,0,3] [8] [] t50250 = true := by
  decide +kernel
def t25760 : CertTree := (.conflictDup 6 8 8 10)
theorem t25760_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,7,2,6,3] [] [] t25760 = true := by
  decide +kernel
def t25759 : CertTree := (.conflictDup 4 6 7 10)
theorem t25759_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,0,2,6,3] [] [] t25759 = true := by
  decide +kernel
def t25758 : CertTree := (.conflictDup 3 5 7 10)
theorem t25758_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,0,2,6,3] [] [] t25758 = true := by
  decide +kernel
def t25757 : CertTree := (.conflictDup 0 2 7 9)
theorem t25757_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,0,2,6,3] [] [] t25757 = true := by
  decide +kernel
def t25756 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t25756_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,0,2,6,3] [7] [] t25756 = true := by
  decide +kernel
def t25755 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t25755_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,6,2,7,3] [] [] t25755 = true := by
  decide +kernel
def t25754 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25754_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,6,2,0,3] [] [] t25754 = true := by
  decide +kernel
def t25753 : CertTree := (.advance 6 8 t50300)
theorem t25753_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,6,2,0,3] [] [] t25753 = true := by
  dsimp only [t25753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50300_ok]
  decide +kernel
def t25752 : CertTree := (.conflictDup 0 2 6 8)
theorem t25752_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,6,2,0,3] [] [] t25752 = true := by
  decide +kernel
def t25751 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t25751_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,6,2,0,3] [7] [] t25751 = true := by
  decide +kernel
def t25750 : CertTree := (.conflictDup 4 6 8 10)
theorem t25750_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,0,2,7,3] [] [] t25750 = true := by
  decide +kernel
def t25749 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t25749_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,7,2,0,3] [] [] t25749 = true := by
  decide +kernel
def t25748 : CertTree := (.branch false t50296 [(1,t50297),(6,t50298),(8,t50299)])
theorem t25748_ok : checkTreeNode 11 72 8 [1,0,5,7,4,6,0,2,0,3] [] [] t25748 = true := by
  dsimp only [t25748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50296_ok,t50297_ok,t50298_ok,t50299_ok]
  decide +kernel
def t25747 : CertTree := (.advance 0 2 t50295)
theorem t25747_ok : checkTreeNode 11 72 8 [1,7,5,0,4,6,0,2,0,3] [] [] t25747 = true := by
  dsimp only [t25747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50295_ok]
  decide +kernel
def t25746 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25746_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,0,2,0,3] [7] [] t25746 = true := by
  decide +kernel
def t25745 : CertTree := (.conflictDup 3 5 8 10)
theorem t25745_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,0,2,7,3] [] [] t25745 = true := by
  decide +kernel
def t25744 : CertTree := (.branch false t50291 [(1,t50292),(5,t50293),(8,t50294)])
theorem t25744_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,7,2,0,3] [] [] t25744 = true := by
  dsimp only [t25744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50291_ok,t50292_ok,t50293_ok,t50294_ok]
  decide +kernel
def t25743 : CertTree := (.conflictDup 2 4 4 6)
theorem t25743_ok : checkTreeNode 11 72 8 [1,0,5,6,4,7,0,2,0,3] [] [] t25743 = true := by
  decide +kernel
def t25742 : CertTree := (.dual 5 [(1,p 0xa9494134463143188)] [])
theorem t25742_ok : checkTreeNode 11 72 8 [1,7,5,6,4,0,0,2,0,3] [] [] t25742 = true := by
  decide +kernel
def t25741 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t25741_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,0,2,0,3] [7] [] t25741 = true := by
  decide +kernel
def t25740 : CertTree := (.branch false t50286 [(3,t50287),(5,t50288),(6,t50289),(8,t50290)])
theorem t25740_ok : checkTreeNode 11 72 8 [1,6,5,0,4,0,0,2,0,3] [] [] t25740 = true := by
  dsimp only [t25740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50286_ok,t50287_ok,t50288_ok,t50289_ok,t50290_ok]
  decide +kernel
def t25739 : CertTree := (.branch false t50281 [(2,t50282),(3,t50283),(5,t50284),(6,t50285)])
theorem t25739_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,0,2,7,3] [] [] t25739 = true := by
  dsimp only [t25739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50281_ok,t50282_ok,t50283_ok,t50284_ok,t50285_ok]
  decide +kernel
def t25738 : CertTree := (.branch false t50276 [(2,t50277),(3,t50278),(5,t50279),(8,t50280)])
theorem t25738_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,7,2,0,3] [] [] t25738 = true := by
  dsimp only [t25738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50276_ok,t50277_ok,t50278_ok,t50279_ok,t50280_ok]
  decide +kernel
def t25737 : CertTree := (.branch false t50271 [(2,t50272),(3,t50273),(6,t50274),(8,t50275)])
theorem t25737_ok : checkTreeNode 11 72 8 [1,5,0,0,4,7,0,2,0,3] [] [] t25737 = true := by
  dsimp only [t25737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50271_ok,t50272_ok,t50273_ok,t50274_ok,t50275_ok]
  decide +kernel
def t25736 : CertTree := (.branch false t50266 [(2,t50267),(5,t50268),(6,t50269),(8,t50270)])
theorem t25736_ok : checkTreeNode 11 72 8 [1,5,0,7,4,0,0,2,0,3] [] [] t25736 = true := by
  dsimp only [t25736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50266_ok,t50267_ok,t50268_ok,t50269_ok,t50270_ok]
  decide +kernel
def t25735 : CertTree := (.branch false t50261 [(3,t50262),(5,t50263),(6,t50264),(8,t50265)])
theorem t25735_ok : checkTreeNode 11 72 8 [1,5,7,0,4,0,0,2,0,3] [] [] t25735 = true := by
  dsimp only [t25735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50261_ok,t50262_ok,t50263_ok,t50264_ok,t50265_ok]
  decide +kernel
def t25734 : CertTree := (.dual 10001 [(695,p 0x1529282a890628f2c518828c2),(193,p 0x1529282a890628d1c318818c2),(965,p 0x1529282268c628b1c318818c2),(271,p 0x2a4a503cd18c51618c6)] [])
theorem t25734_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,0,2,0,3] [7] [] t25734 = true := by
  decide +kernel
def t25733 : CertTree := (.advance 8 10 t50260)
theorem t25733_ok : checkTreeNode 11 72 8 [1,0,0,4,0,6,0,2,5,3] [] [] t25733 = true := by
  dsimp only [t25733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50260_ok]
  decide +kernel
def t25732 : CertTree := (.branch false t50255 [(1,t50256),(2,t50257),(5,t50258),(8,t50259)])
theorem t25732_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,5,2,0,3] [] [] t25732 = true := by
  dsimp only [t25732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50255_ok,t50256_ok,t50257_ok,t50258_ok,t50259_ok]
  decide +kernel
def t25731 : CertTree := (.branch false t50250 [(1,t50251),(4,t50252),(5,t50253),(8,t50254)])
theorem t25731_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,5,2,0,3] [] [] t25731 = true := by
  dsimp only [t25731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50250_ok,t50251_ok,t50252_ok,t50253_ok,t50254_ok]
  decide +kernel
def t10448 : CertTree := (.branch false t25756 [(1,t25757),(3,t25758),(5,t25759),(6,t25760)])
theorem t10448_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,0,2,6,3] [] [] t10448 = true := by
  dsimp only [t10448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25756_ok,t25757_ok,t25758_ok,t25759_ok,t25760_ok]
  decide +kernel
def t10447 : CertTree := (.branch false t25751 [(1,t25752),(3,t25753),(5,t25754),(8,t25755)])
theorem t10447_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,6,2,0,3] [] [] t10447 = true := by
  dsimp only [t10447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25751_ok,t25752_ok,t25753_ok,t25754_ok,t25755_ok]
  decide +kernel
def t10446 : CertTree := (.branch false t25746 [(1,t25747),(3,t25748),(6,t25749),(8,t25750)])
theorem t10446_ok : checkTreeNode 11 72 7 [1,0,5,0,4,6,0,2,0,3] [] [] t10446 = true := by
  dsimp only [t10446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25746_ok,t25747_ok,t25748_ok,t25749_ok,t25750_ok]
  decide +kernel
def t10445 : CertTree := (.branch false t25741 [(1,t25742),(5,t25743),(6,t25744),(8,t25745)])
theorem t10445_ok : checkTreeNode 11 72 7 [1,0,5,6,4,0,0,2,0,3] [] [] t10445 = true := by
  dsimp only [t10445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25741_ok,t25742_ok,t25743_ok,t25744_ok,t25745_ok]
  decide +kernel
def t10444 : CertTree := (.advance 0 2 t25740)
theorem t10444_ok : checkTreeNode 11 72 7 [1,6,5,0,4,0,0,2,0,3] [] [] t10444 = true := by
  dsimp only [t10444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25740_ok]
  decide +kernel
def t10443 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t10443_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,0,2,0,3] [6] [] t10443 = true := by
  decide +kernel
def t10442 : CertTree := (.branch false t25734 [(2,t25735),(3,t25736),(5,t25737),(6,t25738),(8,t25739)])
theorem t10442_ok : checkTreeNode 11 72 7 [1,5,0,0,4,0,0,2,0,3] [] [] t10442 = true := by
  dsimp only [t10442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25734_ok,t25735_ok,t25736_ok,t25737_ok,t25738_ok,t25739_ok]
  decide +kernel
def t10441 : CertTree := (.conflictDup 6 8 8 10)
theorem t10441_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,6,2,5,3] [] [] t10441 = true := by
  decide +kernel
def t10440 : CertTree := (.advance 7 9 t25733)
theorem t10440_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,0,2,5,3] [] [] t10440 = true := by
  dsimp only [t10440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25733_ok]
  decide +kernel
def t10439 : CertTree := (.conflictDup 3 5 7 10)
theorem t10439_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,0,2,5,3] [] [] t10439 = true := by
  decide +kernel
def t10438 : CertTree := (.conflictDup 2 4 7 10)
theorem t10438_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,0,2,5,3] [] [] t10438 = true := by
  decide +kernel
def t10437 : CertTree := (.conflictDup 0 2 7 9)
theorem t10437_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,0,2,5,3] [] [] t10437 = true := by
  decide +kernel
def t10436 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t10436_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,0,2,5,3] [6] [] t10436 = true := by
  decide +kernel
def t10435 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t10435_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,5,2,6,3] [] [] t10435 = true := by
  decide +kernel
def t10434 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t10434_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,5,2,0,3] [] [] t10434 = true := by
  decide +kernel
def t10433 : CertTree := (.advance 6 8 t25732)
theorem t10433_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,5,2,0,3] [] [] t10433 = true := by
  dsimp only [t10433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25732_ok]
  decide +kernel
def t10432 : CertTree := (.advance 6 8 t25731)
theorem t10432_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,5,2,0,3] [] [] t10432 = true := by
  dsimp only [t10432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25731_ok]
  decide +kernel
def t10431 : CertTree := (.conflictDup 0 2 6 8)
theorem t10431_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,5,2,0,3] [] [] t10431 = true := by
  decide +kernel
def t10430 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t10430_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,5,2,0,3] [6] [] t10430 = true := by
  decide +kernel
def t3278 : CertTree := (.branch false t10443 [(1,t10444),(3,t10445),(5,t10446),(6,t10447),(8,t10448)])
theorem t3278_ok : checkTreeNode 11 72 6 [1,0,5,0,4,0,0,2,0,3] [] [] t3278 = true := by
  dsimp only [t3278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10443_ok,t10444_ok,t10445_ok,t10446_ok,t10447_ok,t10448_ok]
  decide +kernel
def t3277 : CertTree := (.advance 0 2 t10442)
theorem t3277_ok : checkTreeNode 11 72 6 [1,5,0,0,4,0,0,2,0,3] [] [] t3277 = true := by
  dsimp only [t3277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10442_ok]
  decide +kernel
def t3276 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t3276_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,0,2,0,3] [5] [] t3276 = true := by
  decide +kernel
def t3275 : CertTree := (.branch false t10436 [(1,t10437),(2,t10438),(4,t10439),(5,t10440),(6,t10441)])
theorem t3275_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,0,2,5,3] [] [] t3275 = true := by
  dsimp only [t3275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10436_ok,t10437_ok,t10438_ok,t10439_ok,t10440_ok,t10441_ok]
  decide +kernel
def t3274 : CertTree := (.branch false t10430 [(1,t10431),(2,t10432),(4,t10433),(5,t10434),(8,t10435)])
theorem t3274_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,5,2,0,3] [] [] t3274 = true := by
  dsimp only [t3274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10430_ok,t10431_ok,t10432_ok,t10433_ok,t10434_ok,t10435_ok]
  decide +kernel
end Pure11L72
