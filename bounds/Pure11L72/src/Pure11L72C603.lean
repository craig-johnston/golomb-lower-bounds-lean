import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230543 : CertTree := (.conflictDup 3 6 7 9)
theorem t230543_ok : checkTreeNode 11 72 19 [2,6,11,12,1,9,5,18,4,3] [16] [] t230543 = true := by
  decide +kernel
def t230542 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230542_ok : checkTreeNode 11 72 19 [2,6,11,12,1,9,5,0,4,3] [18,16] [] t230542 = true := by
  decide +kernel
def t230284 : CertTree := (.branch false t230542 [(7,t230543)])
theorem t230284_ok : checkTreeNode 11 72 18 [2,6,11,12,1,9,5,0,4,3] [16] [] t230284 = true := by
  dsimp only [t230284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230542_ok,t230543_ok]
  decide +kernel
def t229762 : CertTree := (.conflictDup 1 3 6 9)
theorem t229762_ok : checkTreeNode 11 72 17 [2,6,16,11,1,9,5,13,4,3] [] [] t229762 = true := by
  decide +kernel
def t229761 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229761_ok : checkTreeNode 11 72 17 [2,6,0,11,1,9,5,13,4,3] [16] [] t229761 = true := by
  decide +kernel
def t229760 : CertTree := (.conflictDup 2 4 7 10)
theorem t229760_ok : checkTreeNode 11 72 17 [2,6,11,12,1,9,5,16,4,3] [] [] t229760 = true := by
  decide +kernel
def t229759 : CertTree := (.advance 1 3 t230284)
theorem t229759_ok : checkTreeNode 11 72 17 [2,6,11,12,1,9,5,0,4,3] [16] [] t229759 = true := by
  dsimp only [t229759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230284_ok]
  decide +kernel
def t228358 : CertTree := (.conflictDup 2 4 7 10)
theorem t228358_ok : checkTreeNode 11 72 16 [4,2,5,15,1,13,10,8,9,3] [] [] t228358 = true := by
  decide +kernel
def t228357 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228357_ok : checkTreeNode 11 72 16 [4,2,5,0,1,13,10,8,9,3] [15] [] t228357 = true := by
  decide +kernel
def t228326 : CertTree := (.branch false t229761 [(2,t229762)])
theorem t228326_ok : checkTreeNode 11 72 16 [2,6,0,11,1,9,5,13,4,3] [] [] t228326 = true := by
  dsimp only [t228326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229761_ok,t229762_ok]
  decide +kernel
def t228325 : CertTree := (.branch false t229759 [(7,t229760)])
theorem t228325_ok : checkTreeNode 11 72 16 [2,6,11,12,1,9,5,0,4,3] [] [] t228325 = true := by
  dsimp only [t228325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229759_ok,t229760_ok]
  decide +kernel
def t225522 : CertTree := (.conflictDup 1 5 7 10)
theorem t225522_ok : checkTreeNode 11 72 15 [4,2,13,8,1,11,5,14,7,3] [] [] t225522 = true := by
  decide +kernel
def t225521 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225521_ok : checkTreeNode 11 72 15 [4,2,13,8,1,11,5,0,7,3] [14] [] t225521 = true := by
  decide +kernel
def t225520 : CertTree := (.branch false t228357 [(3,t228358)])
theorem t225520_ok : checkTreeNode 11 72 15 [4,2,5,0,1,13,10,8,9,3] [] [] t225520 = true := by
  dsimp only [t225520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228357_ok,t228358_ok]
  decide +kernel
def t225476 : CertTree := (.advance 4 7 t228326)
theorem t225476_ok : checkTreeNode 11 72 15 [2,6,0,11,1,9,5,13,4,3] [] [] t225476 = true := by
  dsimp only [t225476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228326_ok]
  decide +kernel
def t225475 : CertTree := (.advance 4 7 t228325)
theorem t225475_ok : checkTreeNode 11 72 15 [2,6,11,12,1,9,5,0,4,3] [] [] t225475 = true := by
  dsimp only [t225475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228325_ok]
  decide +kernel
def t219665 : CertTree := (.conflictDup 3 6 7 9)
theorem t219665_ok : checkTreeNode 11 72 14 [4,2,0,8,1,11,5,13,7,3] [] [] t219665 = true := by
  decide +kernel
def t219664 : CertTree := (.branch false t225521 [(7,t225522)])
theorem t219664_ok : checkTreeNode 11 72 14 [4,2,13,8,1,11,5,0,7,3] [] [] t219664 = true := by
  dsimp only [t219664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225521_ok,t225522_ok]
  decide +kernel
def t219663 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219663_ok : checkTreeNode 11 72 14 [4,2,0,8,1,11,5,0,7,3] [13] [] t219663 = true := by
  decide +kernel
def t219662 : CertTree := (.conflictDup 5 7 7 10)
theorem t219662_ok : checkTreeNode 11 72 14 [4,2,0,9,1,13,5,7,8,3] [] [] t219662 = true := by
  decide +kernel
def t219661 : CertTree := (.conflictDup 1 3 7 9)
theorem t219661_ok : checkTreeNode 11 72 14 [4,2,13,9,1,0,5,7,8,3] [] [] t219661 = true := by
  decide +kernel
def t219660 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219660_ok : checkTreeNode 11 72 14 [4,2,0,9,1,0,5,7,8,3] [13] [] t219660 = true := by
  decide +kernel
def t219659 : CertTree := (.conflictDup 3 6 6 8)
theorem t219659_ok : checkTreeNode 11 72 14 [4,2,0,7,1,10,5,13,9,3] [] [] t219659 = true := by
  decide +kernel
def t219658 : CertTree := (.conflictDup 1 3 5 7)
theorem t219658_ok : checkTreeNode 11 72 14 [4,2,13,7,1,10,5,0,9,3] [] [] t219658 = true := by
  decide +kernel
def t219657 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219657_ok : checkTreeNode 11 72 14 [4,2,0,7,1,10,5,0,9,3] [13] [] t219657 = true := by
  decide +kernel
def t219656 : CertTree := (.advance 4 6 t225520)
theorem t219656_ok : checkTreeNode 11 72 14 [4,2,5,0,1,13,10,8,9,3] [] [] t219656 = true := by
  dsimp only [t219656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225520_ok]
  decide +kernel
def t219655 : CertTree := (.conflictDup 1 4 7 10)
theorem t219655_ok : checkTreeNode 11 72 14 [4,2,5,13,1,0,10,8,9,3] [] [] t219655 = true := by
  decide +kernel
def t219654 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219654_ok : checkTreeNode 11 72 14 [4,2,5,0,1,0,10,8,9,3] [13] [] t219654 = true := by
  decide +kernel
def t219653 : CertTree := (.conflictDup 4 7 7 10)
theorem t219653_ok : checkTreeNode 11 72 14 [4,2,5,0,1,13,8,10,9,3] [] [] t219653 = true := by
  decide +kernel
def t219652 : CertTree := (.conflictDup 2 5 7 9)
theorem t219652_ok : checkTreeNode 11 72 14 [4,2,5,13,1,0,8,10,9,3] [] [] t219652 = true := by
  decide +kernel
def t219651 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219651_ok : checkTreeNode 11 72 14 [4,2,5,0,1,0,8,10,9,3] [13] [] t219651 = true := by
  decide +kernel
def t219538 : CertTree := (.advance 5 7 t225476)
theorem t219538_ok : checkTreeNode 11 72 14 [2,6,0,11,1,9,5,13,4,3] [] [] t219538 = true := by
  dsimp only [t219538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225476_ok]
  decide +kernel
def t219537 : CertTree := (.conflictDup 0 3 3 6)
theorem t219537_ok : checkTreeNode 11 72 14 [2,6,13,11,1,9,5,0,4,3] [] [] t219537 = true := by
  decide +kernel
def t219536 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219536_ok : checkTreeNode 11 72 14 [2,6,0,11,1,9,5,0,4,3] [13] [] t219536 = true := by
  decide +kernel
def t219535 : CertTree := (.advance 5 7 t225475)
theorem t219535_ok : checkTreeNode 11 72 14 [2,6,11,12,1,9,5,0,4,3] [] [] t219535 = true := by
  dsimp only [t219535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225475_ok]
  decide +kernel
def t219534 : CertTree := (.conflictDup 4 7 7 9)
theorem t219534_ok : checkTreeNode 11 72 14 [2,6,0,9,1,11,5,13,4,3] [] [] t219534 = true := by
  decide +kernel
def t219533 : CertTree := (.conflictDup 0 3 3 6)
theorem t219533_ok : checkTreeNode 11 72 14 [2,6,13,9,1,11,5,0,4,3] [] [] t219533 = true := by
  decide +kernel
def t219532 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219532_ok : checkTreeNode 11 72 14 [2,6,0,9,1,11,5,0,4,3] [13] [] t219532 = true := by
  decide +kernel
def t206578 : CertTree := (.conflictDup 3 6 7 10)
theorem t206578_ok : checkTreeNode 11 72 13 [4,2,0,12,1,8,5,11,7,3] [] [] t206578 = true := by
  decide +kernel
def t206577 : CertTree := (.conflictDup 0 3 7 9)
theorem t206577_ok : checkTreeNode 11 72 13 [4,2,12,0,1,8,5,11,7,3] [] [] t206577 = true := by
  decide +kernel
def t206576 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206576_ok : checkTreeNode 11 72 13 [4,2,0,0,1,8,5,11,7,3] [12] [] t206576 = true := by
  decide +kernel
def t206575 : CertTree := (.conflictDup 3 6 7 10)
theorem t206575_ok : checkTreeNode 11 72 13 [4,2,0,8,1,12,5,11,7,3] [] [] t206575 = true := by
  decide +kernel
def t206574 : CertTree := (.conflictDup 2 5 7 10)
theorem t206574_ok : checkTreeNode 11 72 13 [4,2,12,8,1,0,5,11,7,3] [] [] t206574 = true := by
  decide +kernel
def t206573 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206573_ok : checkTreeNode 11 72 13 [4,2,0,8,1,0,5,11,7,3] [12] [] t206573 = true := by
  decide +kernel
def t206572 : CertTree := (.branch false t219663 [(2,t219664),(7,t219665)])
theorem t206572_ok : checkTreeNode 11 72 13 [4,2,0,8,1,11,5,0,7,3] [] [] t206572 = true := by
  dsimp only [t206572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219663_ok,t219664_ok,t219665_ok]
  decide +kernel
def t206571 : CertTree := (.branch false t219660 [(2,t219661),(5,t219662)])
theorem t206571_ok : checkTreeNode 11 72 13 [4,2,0,9,1,0,5,7,8,3] [] [] t206571 = true := by
  dsimp only [t206571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219660_ok,t219661_ok,t219662_ok]
  decide +kernel
def t206570 : CertTree := (.branch false t219657 [(2,t219658),(7,t219659)])
theorem t206570_ok : checkTreeNode 11 72 13 [4,2,0,7,1,10,5,0,9,3] [] [] t206570 = true := by
  dsimp only [t206570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219657_ok,t219658_ok,t219659_ok]
  decide +kernel
def t206569 : CertTree := (.conflictDup 4 7 7 9)
theorem t206569_ok : checkTreeNode 11 72 13 [4,2,7,0,1,12,5,10,8,3] [] [] t206569 = true := by
  decide +kernel
def t206568 : CertTree := (.conflictDup 1 4 7 10)
theorem t206568_ok : checkTreeNode 11 72 13 [4,2,7,12,1,0,5,10,8,3] [] [] t206568 = true := by
  decide +kernel
def t206567 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206567_ok : checkTreeNode 11 72 13 [4,2,7,0,1,0,5,10,8,3] [12] [] t206567 = true := by
  decide +kernel
def t206566 : CertTree := (.branch false t219654 [(3,t219655),(5,t219656)])
theorem t206566_ok : checkTreeNode 11 72 13 [4,2,5,0,1,0,10,8,9,3] [] [] t206566 = true := by
  dsimp only [t206566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219654_ok,t219655_ok,t219656_ok]
  decide +kernel
def t206565 : CertTree := (.conflictDup 4 6 8 10)
theorem t206565_ok : checkTreeNode 11 72 13 [4,2,5,0,1,12,9,8,10,3] [] [] t206565 = true := by
  decide +kernel
def t206564 : CertTree := (.conflictDup 3 5 8 10)
theorem t206564_ok : checkTreeNode 11 72 13 [4,2,5,12,1,0,9,8,10,3] [] [] t206564 = true := by
  decide +kernel
def t206563 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206563_ok : checkTreeNode 11 72 13 [4,2,5,0,1,0,9,8,10,3] [12] [] t206563 = true := by
  decide +kernel
def t206562 : CertTree := (.branch false t219651 [(3,t219652),(5,t219653)])
theorem t206562_ok : checkTreeNode 11 72 13 [4,2,5,0,1,0,8,10,9,3] [] [] t206562 = true := by
  dsimp only [t206562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219651_ok,t219652_ok,t219653_ok]
  decide +kernel
def t206561 : CertTree := (.conflictDup 4 6 8 10)
theorem t206561_ok : checkTreeNode 11 72 13 [4,2,5,0,1,12,8,9,10,3] [] [] t206561 = true := by
  decide +kernel
def t206560 : CertTree := (.conflictDup 3 5 8 10)
theorem t206560_ok : checkTreeNode 11 72 13 [4,2,5,12,1,0,8,9,10,3] [] [] t206560 = true := by
  decide +kernel
def t206559 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206559_ok : checkTreeNode 11 72 13 [4,2,5,0,1,0,8,9,10,3] [12] [] t206559 = true := by
  decide +kernel
def t206378 : CertTree := (.conflictDup 4 6 7 9)
theorem t206378_ok : checkTreeNode 11 72 13 [2,6,0,10,1,12,5,9,4,3] [] [] t206378 = true := by
  decide +kernel
def t206377 : CertTree := (.conflictDup 1 3 6 9)
theorem t206377_ok : checkTreeNode 11 72 13 [2,6,12,10,1,0,5,9,4,3] [] [] t206377 = true := by
  decide +kernel
def t206376 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t206376_ok : checkTreeNode 11 72 13 [2,6,0,10,1,0,5,9,4,3] [12] [] t206376 = true := by
  decide +kernel
def t206375 : CertTree := (.branch false t219536 [(2,t219537),(7,t219538)])
theorem t206375_ok : checkTreeNode 11 72 13 [2,6,0,11,1,9,5,0,4,3] [] [] t206375 = true := by
  dsimp only [t206375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219536_ok,t219537_ok,t219538_ok]
  decide +kernel
def t206374 : CertTree := (.conflictDup 0 3 7 10)
theorem t206374_ok : checkTreeNode 11 72 13 [2,6,11,0,1,9,5,12,4,3] [] [] t206374 = true := by
  decide +kernel
def t206373 : CertTree := (.advance 3 5 t219535)
theorem t206373_ok : checkTreeNode 11 72 13 [2,6,11,12,1,9,5,0,4,3] [] [] t206373 = true := by
  dsimp only [t206373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219535_ok]
  decide +kernel
def t206372 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t206372_ok : checkTreeNode 11 72 13 [2,6,11,0,1,9,5,0,4,3] [12] [] t206372 = true := by
  decide +kernel
def t206371 : CertTree := (.conflictDup 4 7 7 10)
theorem t206371_ok : checkTreeNode 11 72 13 [2,6,0,9,1,12,5,11,4,3] [] [] t206371 = true := by
  decide +kernel
def t206370 : CertTree := (.conflictDup 1 3 7 10)
theorem t206370_ok : checkTreeNode 11 72 13 [2,6,12,9,1,0,5,11,4,3] [] [] t206370 = true := by
  decide +kernel
def t206369 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t206369_ok : checkTreeNode 11 72 13 [2,6,0,9,1,0,5,11,4,3] [12] [] t206369 = true := by
  decide +kernel
def t206368 : CertTree := (.branch false t219532 [(2,t219533),(7,t219534)])
theorem t206368_ok : checkTreeNode 11 72 13 [2,6,0,9,1,11,5,0,4,3] [] [] t206368 = true := by
  dsimp only [t206368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219532_ok,t219533_ok,t219534_ok]
  decide +kernel
def t206367 : CertTree := (.conflictDup 0 3 7 10)
theorem t206367_ok : checkTreeNode 11 72 13 [2,6,11,9,1,0,5,12,4,3] [] [] t206367 = true := by
  decide +kernel
def t206366 : CertTree := (.conflictDup 1 3 5 7)
theorem t206366_ok : checkTreeNode 11 72 13 [2,6,11,9,1,12,5,0,4,3] [] [] t206366 = true := by
  decide +kernel
def t206365 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t206365_ok : checkTreeNode 11 72 13 [2,6,11,9,1,0,5,0,4,3] [12] [] t206365 = true := by
  decide +kernel
def t206364 : CertTree := (.conflictDup 2 4 7 10)
theorem t206364_ok : checkTreeNode 11 72 13 [2,6,9,10,1,0,5,12,4,3] [] [] t206364 = true := by
  decide +kernel
def t206363 : CertTree := (.conflictDup 0 3 5 7)
theorem t206363_ok : checkTreeNode 11 72 13 [2,6,9,10,1,12,5,0,4,3] [] [] t206363 = true := by
  decide +kernel
def t206362 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t206362_ok : checkTreeNode 11 72 13 [2,6,9,10,1,0,5,0,4,3] [12] [] t206362 = true := by
  decide +kernel
def t181903 : CertTree := (.branch false t206576 [(2,t206577),(3,t206578)])
theorem t181903_ok : checkTreeNode 11 72 12 [4,2,0,0,1,8,5,11,7,3] [] [] t181903 = true := by
  dsimp only [t181903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206576_ok,t206577_ok,t206578_ok]
  decide +kernel
def t181902 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t181902_ok : checkTreeNode 11 72 12 [4,2,0,11,1,8,5,0,7,3] [] [] t181902 = true := by
  decide +kernel
def t181901 : CertTree := (.conflictDup 1 3 5 7)
theorem t181901_ok : checkTreeNode 11 72 12 [4,2,11,0,1,8,5,0,7,3] [] [] t181901 = true := by
  decide +kernel
def t181900 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t181900_ok : checkTreeNode 11 72 12 [4,2,0,0,1,8,5,0,7,3] [11] [] t181900 = true := by
  decide +kernel
def t181899 : CertTree := (.branch false t206573 [(2,t206574),(5,t206575)])
theorem t181899_ok : checkTreeNode 11 72 12 [4,2,0,8,1,0,5,11,7,3] [] [] t181899 = true := by
  dsimp only [t181899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206573_ok,t206574_ok,t206575_ok]
  decide +kernel
def t181898 : CertTree := (.advance 4 6 t206572)
theorem t181898_ok : checkTreeNode 11 72 12 [4,2,0,8,1,11,5,0,7,3] [] [] t181898 = true := by
  dsimp only [t181898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206572_ok]
  decide +kernel
def t181897 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t181897_ok : checkTreeNode 11 72 12 [4,2,11,8,1,0,5,0,7,3] [] [] t181897 = true := by
  decide +kernel
def t181896 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t181896_ok : checkTreeNode 11 72 12 [4,2,0,8,1,0,5,0,7,3] [11] [] t181896 = true := by
  decide +kernel
def t181895 : CertTree := (.advance 6 8 t206571)
theorem t181895_ok : checkTreeNode 11 72 12 [4,2,0,9,1,0,5,7,8,3] [] [] t181895 = true := by
  dsimp only [t181895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206571_ok]
  decide +kernel
def t181894 : CertTree := (.conflictDup 3 6 7 10)
theorem t181894_ok : checkTreeNode 11 72 12 [4,2,0,8,1,11,5,7,10,3] [] [] t181894 = true := by
  decide +kernel
def t181893 : CertTree := (.conflictDup 1 3 8 10)
theorem t181893_ok : checkTreeNode 11 72 12 [4,2,11,8,1,0,5,7,10,3] [] [] t181893 = true := by
  decide +kernel
def t181892 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181892_ok : checkTreeNode 11 72 12 [4,2,0,8,1,0,5,7,10,3] [11] [] t181892 = true := by
  decide +kernel
def t181891 : CertTree := (.conflictDup 4 6 8 10)
theorem t181891_ok : checkTreeNode 11 72 12 [4,2,0,7,1,11,5,10,9,3] [] [] t181891 = true := by
  decide +kernel
def t181890 : CertTree := (.conflictDup 2 5 7 9)
theorem t181890_ok : checkTreeNode 11 72 12 [4,2,11,7,1,0,5,10,9,3] [] [] t181890 = true := by
  decide +kernel
def t181889 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181889_ok : checkTreeNode 11 72 12 [4,2,0,7,1,0,5,10,9,3] [11] [] t181889 = true := by
  decide +kernel
def t181888 : CertTree := (.advance 8 10 t206570)
theorem t181888_ok : checkTreeNode 11 72 12 [4,2,0,7,1,10,5,0,9,3] [] [] t181888 = true := by
  dsimp only [t181888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206570_ok]
  decide +kernel
def t181887 : CertTree := (.conflictDup 3 6 7 9)
theorem t181887_ok : checkTreeNode 11 72 12 [4,2,0,7,1,11,5,9,10,3] [] [] t181887 = true := by
  decide +kernel
def t181886 : CertTree := (.conflictDup 1 3 8 10)
theorem t181886_ok : checkTreeNode 11 72 12 [4,2,11,7,1,0,5,9,10,3] [] [] t181886 = true := by
  decide +kernel
def t181885 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181885_ok : checkTreeNode 11 72 12 [4,2,0,7,1,0,5,9,10,3] [11] [] t181885 = true := by
  decide +kernel
def t181884 : CertTree := (.branch false t206567 [(3,t206568),(5,t206569)])
theorem t181884_ok : checkTreeNode 11 72 12 [4,2,7,0,1,0,5,10,8,3] [] [] t181884 = true := by
  dsimp only [t181884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206567_ok,t206568_ok,t206569_ok]
  decide +kernel
def t181883 : CertTree := (.advance 8 10 t206566)
theorem t181883_ok : checkTreeNode 11 72 12 [4,2,5,0,1,0,10,8,9,3] [] [] t181883 = true := by
  dsimp only [t181883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206566_ok]
  decide +kernel
def t181882 : CertTree := (.branch false t206563 [(3,t206564),(5,t206565)])
theorem t181882_ok : checkTreeNode 11 72 12 [4,2,5,0,1,0,9,8,10,3] [] [] t181882 = true := by
  dsimp only [t181882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206563_ok,t206564_ok,t206565_ok]
  decide +kernel
def t181881 : CertTree := (.advance 8 10 t206562)
theorem t181881_ok : checkTreeNode 11 72 12 [4,2,5,0,1,0,8,10,9,3] [] [] t181881 = true := by
  dsimp only [t181881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206562_ok]
  decide +kernel
def t181880 : CertTree := (.branch false t206559 [(3,t206560),(5,t206561)])
theorem t181880_ok : checkTreeNode 11 72 12 [4,2,5,0,1,0,8,9,10,3] [] [] t181880 = true := by
  dsimp only [t181880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206559_ok,t206560_ok,t206561_ok]
  decide +kernel
def t181660 : CertTree := (.conflictDup 0 3 7 10)
theorem t181660_ok : checkTreeNode 11 72 12 [2,10,6,0,1,8,5,11,4,3] [] [] t181660 = true := by
  decide +kernel
def t181659 : CertTree := (.conflictDup 0 2 3 5)
theorem t181659_ok : checkTreeNode 11 72 12 [2,10,6,11,1,8,5,0,4,3] [] [] t181659 = true := by
  decide +kernel
def t181658 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t181658_ok : checkTreeNode 11 72 12 [2,10,6,0,1,8,5,0,4,3] [11] [] t181658 = true := by
  decide +kernel
def t181657 : CertTree := (.conflictDup 0 3 7 10)
theorem t181657_ok : checkTreeNode 11 72 12 [2,10,6,8,1,0,5,11,4,3] [] [] t181657 = true := by
  decide +kernel
def t181656 : CertTree := (.conflictDup 1 3 5 7)
theorem t181656_ok : checkTreeNode 11 72 12 [2,10,6,8,1,11,5,0,4,3] [] [] t181656 = true := by
  decide +kernel
def t181655 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t181655_ok : checkTreeNode 11 72 12 [2,10,6,8,1,0,5,0,4,3] [11] [] t181655 = true := by
  decide +kernel
def t181654 : CertTree := (.branch false t206376 [(2,t206377),(5,t206378)])
theorem t181654_ok : checkTreeNode 11 72 12 [2,6,0,10,1,0,5,9,4,3] [] [] t181654 = true := by
  dsimp only [t181654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206376_ok,t206377_ok,t206378_ok]
  decide +kernel
def t181653 : CertTree := (.conflictDup 4 7 7 9)
theorem t181653_ok : checkTreeNode 11 72 12 [2,6,0,0,1,9,5,11,4,3] [] [] t181653 = true := by
  decide +kernel
def t181652 : CertTree := (.advance 3 5 t206375)
theorem t181652_ok : checkTreeNode 11 72 12 [2,6,0,11,1,9,5,0,4,3] [] [] t181652 = true := by
  dsimp only [t181652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206375_ok]
  decide +kernel
def t181651 : CertTree := (.branch false t206372 [(3,t206373),(7,t206374)])
theorem t181651_ok : checkTreeNode 11 72 12 [2,6,11,0,1,9,5,0,4,3] [] [] t181651 = true := by
  dsimp only [t181651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206372_ok,t206373_ok,t206374_ok]
  decide +kernel
def t181650 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t181650_ok : checkTreeNode 11 72 12 [2,6,0,0,1,9,5,0,4,3] [11] [] t181650 = true := by
  decide +kernel
def t181649 : CertTree := (.branch false t206369 [(2,t206370),(5,t206371)])
theorem t181649_ok : checkTreeNode 11 72 12 [2,6,0,9,1,0,5,11,4,3] [] [] t181649 = true := by
  dsimp only [t181649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206369_ok,t206370_ok,t206371_ok]
  decide +kernel
def t181648 : CertTree := (.advance 4 6 t206368)
theorem t181648_ok : checkTreeNode 11 72 12 [2,6,0,9,1,11,5,0,4,3] [] [] t181648 = true := by
  dsimp only [t181648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206368_ok]
  decide +kernel
def t181647 : CertTree := (.branch false t206365 [(5,t206366),(7,t206367)])
theorem t181647_ok : checkTreeNode 11 72 12 [2,6,11,9,1,0,5,0,4,3] [] [] t181647 = true := by
  dsimp only [t181647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206365_ok,t206366_ok,t206367_ok]
  decide +kernel
def t181646 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t181646_ok : checkTreeNode 11 72 12 [2,6,0,9,1,0,5,0,4,3] [11] [] t181646 = true := by
  decide +kernel
def t181645 : CertTree := (.branch false t206362 [(5,t206363),(7,t206364)])
theorem t181645_ok : checkTreeNode 11 72 12 [2,6,9,10,1,0,5,0,4,3] [] [] t181645 = true := by
  dsimp only [t181645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206362_ok,t206363_ok,t206364_ok]
  decide +kernel
def t148566 : CertTree := (.branch false t181900 [(2,t181901),(3,t181902),(7,t181903)])
theorem t148566_ok : checkTreeNode 11 72 11 [4,2,0,0,1,8,5,0,7,3] [] [] t148566 = true := by
  dsimp only [t148566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181900_ok,t181901_ok,t181902_ok,t181903_ok]
  decide +kernel
def t148565 : CertTree := (.branch false t181896 [(2,t181897),(5,t181898),(7,t181899)])
theorem t148565_ok : checkTreeNode 11 72 11 [4,2,0,8,1,0,5,0,7,3] [] [] t148565 = true := by
  dsimp only [t148565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181896_ok,t181897_ok,t181898_ok,t181899_ok]
  decide +kernel
def t148564 : CertTree := (.advance 8 10 t181895)
theorem t148564_ok : checkTreeNode 11 72 11 [4,2,0,9,1,0,5,7,8,3] [] [] t148564 = true := by
  dsimp only [t148564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181895_ok]
  decide +kernel
def t148563 : CertTree := (.branch false t181892 [(2,t181893),(5,t181894)])
theorem t148563_ok : checkTreeNode 11 72 11 [4,2,0,8,1,0,5,7,10,3] [] [] t148563 = true := by
  dsimp only [t148563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181892_ok,t181893_ok,t181894_ok]
  decide +kernel
def t148562 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t148562_ok : checkTreeNode 11 72 11 [4,2,0,8,1,10,5,7,0,3] [] [] t148562 = true := by
  decide +kernel
def t148561 : CertTree := (.conflictDup 1 3 6 8)
theorem t148561_ok : checkTreeNode 11 72 11 [4,2,10,8,1,0,5,7,0,3] [] [] t148561 = true := by
  decide +kernel
def t148560 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148560_ok : checkTreeNode 11 72 11 [4,2,0,8,1,0,5,7,0,3] [10] [] t148560 = true := by
  decide +kernel
def t148559 : CertTree := (.branch false t181889 [(2,t181890),(5,t181891)])
theorem t148559_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,5,10,9,3] [] [] t148559 = true := by
  dsimp only [t148559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181889_ok,t181890_ok,t181891_ok]
  decide +kernel
def t148558 : CertTree := (.advance 4 6 t181888)
theorem t148558_ok : checkTreeNode 11 72 11 [4,2,0,7,1,10,5,0,9,3] [] [] t148558 = true := by
  dsimp only [t148558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181888_ok]
  decide +kernel
def t148557 : CertTree := (.conflictDup 1 3 8 10)
theorem t148557_ok : checkTreeNode 11 72 11 [4,2,10,7,1,0,5,0,9,3] [] [] t148557 = true := by
  decide +kernel
def t148556 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t148556_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,5,0,9,3] [10] [] t148556 = true := by
  decide +kernel
def t148555 : CertTree := (.branch false t181885 [(2,t181886),(5,t181887)])
theorem t148555_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,5,9,10,3] [] [] t148555 = true := by
  dsimp only [t148555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181885_ok,t181886_ok,t181887_ok]
  decide +kernel
def t148554 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t148554_ok : checkTreeNode 11 72 11 [4,2,0,7,1,10,5,9,0,3] [] [] t148554 = true := by
  decide +kernel
def t148553 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t148553_ok : checkTreeNode 11 72 11 [4,2,10,7,1,0,5,9,0,3] [] [] t148553 = true := by
  decide +kernel
def t148552 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t148552_ok : checkTreeNode 11 72 11 [4,2,0,7,1,0,5,9,0,3] [10] [] t148552 = true := by
  decide +kernel
def t148551 : CertTree := (.advance 8 10 t181884)
theorem t148551_ok : checkTreeNode 11 72 11 [4,2,7,0,1,0,5,10,8,3] [] [] t148551 = true := by
  dsimp only [t148551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181884_ok]
  decide +kernel
def t148550 : CertTree := (.conflictDup 4 6 8 10)
theorem t148550_ok : checkTreeNode 11 72 11 [4,2,7,0,1,10,5,0,8,3] [] [] t148550 = true := by
  decide +kernel
def t148549 : CertTree := (.conflictDup 3 5 8 10)
theorem t148549_ok : checkTreeNode 11 72 11 [4,2,7,10,1,0,5,0,8,3] [] [] t148549 = true := by
  decide +kernel
def t148548 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148548_ok : checkTreeNode 11 72 11 [4,2,7,0,1,0,5,0,8,3] [10] [] t148548 = true := by
  decide +kernel
def t148547 : CertTree := (.advance 0 3 t181883)
theorem t148547_ok : checkTreeNode 11 72 11 [4,2,5,0,1,0,10,8,9,3] [] [] t148547 = true := by
  dsimp only [t148547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181883_ok]
  decide +kernel
def t148546 : CertTree := (.conflictDup 0 3 4 6)
theorem t148546_ok : checkTreeNode 11 72 11 [4,2,5,0,1,10,0,8,9,3] [] [] t148546 = true := by
  decide +kernel
def t148545 : CertTree := (.conflictDup 1 4 7 9)
theorem t148545_ok : checkTreeNode 11 72 11 [4,2,5,10,1,0,0,8,9,3] [] [] t148545 = true := by
  decide +kernel
def t148544 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t148544_ok : checkTreeNode 11 72 11 [4,2,5,0,1,0,0,8,9,3] [10] [] t148544 = true := by
  decide +kernel
def t148543 : CertTree := (.advance 0 3 t181882)
theorem t148543_ok : checkTreeNode 11 72 11 [4,2,5,0,1,0,9,8,10,3] [] [] t148543 = true := by
  dsimp only [t148543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181882_ok]
  decide +kernel
def t148542 : CertTree := (.conflictDup 0 3 4 6)
theorem t148542_ok : checkTreeNode 11 72 11 [4,2,5,0,1,10,9,8,0,3] [] [] t148542 = true := by
  decide +kernel
def t148541 : CertTree := (.conflictDup 1 4 6 8)
theorem t148541_ok : checkTreeNode 11 72 11 [4,2,5,10,1,0,9,8,0,3] [] [] t148541 = true := by
  decide +kernel
def t148540 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148540_ok : checkTreeNode 11 72 11 [4,2,5,0,1,0,9,8,0,3] [10] [] t148540 = true := by
  decide +kernel
def t148539 : CertTree := (.advance 0 3 t181881)
theorem t148539_ok : checkTreeNode 11 72 11 [4,2,5,0,1,0,8,10,9,3] [] [] t148539 = true := by
  dsimp only [t148539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181881_ok]
  decide +kernel
def t148538 : CertTree := (.conflictDup 0 3 4 6)
theorem t148538_ok : checkTreeNode 11 72 11 [4,2,5,0,1,10,8,0,9,3] [] [] t148538 = true := by
  decide +kernel
def t148537 : CertTree := (.conflictDup 0 3 3 5)
theorem t148537_ok : checkTreeNode 11 72 11 [4,2,5,10,1,0,8,0,9,3] [] [] t148537 = true := by
  decide +kernel
def t148536 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148536_ok : checkTreeNode 11 72 11 [4,2,5,0,1,0,8,0,9,3] [10] [] t148536 = true := by
  decide +kernel
def t148535 : CertTree := (.advance 0 3 t181880)
theorem t148535_ok : checkTreeNode 11 72 11 [4,2,5,0,1,0,8,9,10,3] [] [] t148535 = true := by
  dsimp only [t148535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181880_ok]
  decide +kernel
def t148534 : CertTree := (.conflictDup 0 3 4 6)
theorem t148534_ok : checkTreeNode 11 72 11 [4,2,5,0,1,10,8,9,0,3] [] [] t148534 = true := by
  decide +kernel
def t148533 : CertTree := (.conflictDup 1 4 6 8)
theorem t148533_ok : checkTreeNode 11 72 11 [4,2,5,10,1,0,8,9,0,3] [] [] t148533 = true := by
  decide +kernel
def t148532 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148532_ok : checkTreeNode 11 72 11 [4,2,5,0,1,0,8,9,0,3] [10] [] t148532 = true := by
  decide +kernel
def t148265 : CertTree := (.conflictDup 4 7 7 9)
theorem t148265_ok : checkTreeNode 11 72 11 [2,0,6,0,1,8,5,10,4,3] [] [] t148265 = true := by
  decide +kernel
def t148264 : CertTree := (.dual 9998 [(789,p 0x54a41c520c29051a3082),(527,p 0x21080e1882)] [])
theorem t148264_ok : checkTreeNode 11 72 11 [2,0,6,10,1,8,5,0,4,3] [] [] t148264 = true := by
  decide +kernel
def t148263 : CertTree := (.branch false t181658 [(3,t181659),(7,t181660)])
theorem t148263_ok : checkTreeNode 11 72 11 [2,10,6,0,1,8,5,0,4,3] [] [] t148263 = true := by
  dsimp only [t148263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181658_ok,t181659_ok,t181660_ok]
  decide +kernel
def t148262 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t148262_ok : checkTreeNode 11 72 11 [2,0,6,0,1,8,5,0,4,3] [10] [] t148262 = true := by
  decide +kernel
def t148261 : CertTree := (.conflictDup 2 4 7 9)
theorem t148261_ok : checkTreeNode 11 72 11 [2,0,6,8,1,0,5,10,4,3] [] [] t148261 = true := by
  decide +kernel
def t148260 : CertTree := (.conflictDup 2 5 5 7)
theorem t148260_ok : checkTreeNode 11 72 11 [2,0,6,8,1,10,5,0,4,3] [] [] t148260 = true := by
  decide +kernel
def t148259 : CertTree := (.branch false t181655 [(5,t181656),(7,t181657)])
theorem t148259_ok : checkTreeNode 11 72 11 [2,10,6,8,1,0,5,0,4,3] [] [] t148259 = true := by
  dsimp only [t148259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181655_ok,t181656_ok,t181657_ok]
  decide +kernel
def t148258 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148258_ok : checkTreeNode 11 72 11 [2,0,6,8,1,0,5,0,4,3] [10] [] t148258 = true := by
  decide +kernel
def t148257 : CertTree := (.conflictDup 4 7 7 10)
theorem t148257_ok : checkTreeNode 11 72 11 [2,6,0,0,1,10,5,9,4,3] [] [] t148257 = true := by
  decide +kernel
def t148256 : CertTree := (.advance 3 5 t181654)
theorem t148256_ok : checkTreeNode 11 72 11 [2,6,0,10,1,0,5,9,4,3] [] [] t148256 = true := by
  dsimp only [t148256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181654_ok]
  decide +kernel
def t148255 : CertTree := (.conflictDup 1 3 7 10)
theorem t148255_ok : checkTreeNode 11 72 11 [2,6,10,0,1,0,5,9,4,3] [] [] t148255 = true := by
  decide +kernel
def t148254 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148254_ok : checkTreeNode 11 72 11 [2,6,0,0,1,0,5,9,4,3] [10] [] t148254 = true := by
  decide +kernel
def t148253 : CertTree := (.branch false t181650 [(2,t181651),(3,t181652),(7,t181653)])
theorem t148253_ok : checkTreeNode 11 72 11 [2,6,0,0,1,9,5,0,4,3] [] [] t148253 = true := by
  dsimp only [t148253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181650_ok,t181651_ok,t181652_ok,t181653_ok]
  decide +kernel
def t148252 : CertTree := (.branch false t181646 [(2,t181647),(5,t181648),(7,t181649)])
theorem t148252_ok : checkTreeNode 11 72 11 [2,6,0,9,1,0,5,0,4,3] [] [] t148252 = true := by
  dsimp only [t148252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181646_ok,t181647_ok,t181648_ok,t181649_ok]
  decide +kernel
def t148251 : CertTree := (.conflictDup 0 3 7 10)
theorem t148251_ok : checkTreeNode 11 72 11 [2,6,9,0,1,0,5,10,4,3] [] [] t148251 = true := by
  decide +kernel
def t148250 : CertTree := (.conflictDup 1 3 5 7)
theorem t148250_ok : checkTreeNode 11 72 11 [2,6,9,0,1,10,5,0,4,3] [] [] t148250 = true := by
  decide +kernel
def t148249 : CertTree := (.advance 3 5 t181645)
theorem t148249_ok : checkTreeNode 11 72 11 [2,6,9,10,1,0,5,0,4,3] [] [] t148249 = true := by
  dsimp only [t148249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181645_ok]
  decide +kernel
def t148248 : CertTree := (.dual 10004 [(556,p 0x2a520e44831478a41852082902),(1111,p 0xa92838f1cc5162906)] [])
theorem t148248_ok : checkTreeNode 11 72 11 [2,6,9,0,1,0,5,0,4,3] [10] [] t148248 = true := by
  decide +kernel
def t109234 : CertTree := (.conflictDup 4 6 8 10)
theorem t109234_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,5,8,7,3] [] [] t109234 = true := by
  decide +kernel
def t109233 : CertTree := (.conflictDup 3 5 8 10)
theorem t109233_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,5,8,7,3] [] [] t109233 = true := by
  decide +kernel
def t109232 : CertTree := (.conflictDup 0 3 7 9)
theorem t109232_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,5,8,7,3] [] [] t109232 = true := by
  decide +kernel
def t109231 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109231_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,5,8,7,3] [9] [] t109231 = true := by
  decide +kernel
def t109230 : CertTree := (.advance 8 10 t148566)
theorem t109230_ok : checkTreeNode 11 72 10 [4,2,0,0,1,8,5,0,7,3] [] [] t109230 = true := by
  dsimp only [t109230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148566_ok]
  decide +kernel
def t109229 : CertTree := (.advance 8 10 t148565)
theorem t109229_ok : checkTreeNode 11 72 10 [4,2,0,8,1,0,5,0,7,3] [] [] t109229 = true := by
  dsimp only [t109229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148565_ok]
  decide +kernel
def t109228 : CertTree := (.conflictDup 4 7 7 9)
theorem t109228_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,5,7,8,3] [] [] t109228 = true := by
  decide +kernel
def t109227 : CertTree := (.advance 3 5 t148564)
theorem t109227_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,5,7,8,3] [] [] t109227 = true := by
  dsimp only [t109227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148564_ok]
  decide +kernel
def t109226 : CertTree := (.conflictDup 1 3 8 10)
theorem t109226_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,5,7,8,3] [] [] t109226 = true := by
  decide +kernel
def t109225 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109225_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,5,7,8,3] [9] [] t109225 = true := by
  decide +kernel
def t109224 : CertTree := (.branch false t148560 [(2,t148561),(5,t148562),(8,t148563)])
theorem t109224_ok : checkTreeNode 11 72 10 [4,2,0,8,1,0,5,7,0,3] [] [] t109224 = true := by
  dsimp only [t109224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148560_ok,t148561_ok,t148562_ok,t148563_ok]
  decide +kernel
def t109223 : CertTree := (.conflictDup 6 8 8 10)
theorem t109223_ok : checkTreeNode 11 72 10 [4,2,8,0,1,0,5,7,9,3] [] [] t109223 = true := by
  decide +kernel
def t109222 : CertTree := (.conflictDup 0 3 5 7)
theorem t109222_ok : checkTreeNode 11 72 10 [4,2,8,0,1,9,5,7,0,3] [] [] t109222 = true := by
  decide +kernel
def t109221 : CertTree := (.conflictDup 1 3 3 5)
theorem t109221_ok : checkTreeNode 11 72 10 [4,2,8,9,1,0,5,7,0,3] [] [] t109221 = true := by
  decide +kernel
def t109220 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t109220_ok : checkTreeNode 11 72 10 [4,2,8,0,1,0,5,7,0,3] [9] [] t109220 = true := by
  decide +kernel
def t109219 : CertTree := (.branch false t148556 [(2,t148557),(5,t148558),(7,t148559)])
theorem t109219_ok : checkTreeNode 11 72 10 [4,2,0,7,1,0,5,0,9,3] [] [] t109219 = true := by
  dsimp only [t109219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148556_ok,t148557_ok,t148558_ok,t148559_ok]
  decide +kernel
def t109218 : CertTree := (.branch false t148552 [(2,t148553),(5,t148554),(8,t148555)])
theorem t109218_ok : checkTreeNode 11 72 10 [4,2,0,7,1,0,5,9,0,3] [] [] t109218 = true := by
  dsimp only [t109218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148552_ok,t148553_ok,t148554_ok,t148555_ok]
  decide +kernel
def t109217 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(3333,p 0x4a52)] [])
theorem t109217_ok : checkTreeNode 11 72 10 [4,2,0,7,1,9,5,0,0,3] [] [] t109217 = true := by
  decide +kernel
def t109216 : CertTree := (.dual 10001 [(270,p 0x1554a41c88e62873103186),(1081,p 0xaaa520e4473143188),(271,p 0xaa2420e3c73143188)] [])
theorem t109216_ok : checkTreeNode 11 72 10 [4,2,9,7,1,0,5,0,0,3] [] [] t109216 = true := by
  decide +kernel
def t109215 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t109215_ok : checkTreeNode 11 72 10 [4,2,0,7,1,0,5,0,0,3] [9] [] t109215 = true := by
  decide +kernel
def t109214 : CertTree := (.branch false t148548 [(3,t148549),(5,t148550),(7,t148551)])
theorem t109214_ok : checkTreeNode 11 72 10 [4,2,7,0,1,0,5,0,8,3] [] [] t109214 = true := by
  dsimp only [t109214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148548_ok,t148549_ok,t148550_ok,t148551_ok]
  decide +kernel
def t109213 : CertTree := (.branch false t148544 [(3,t148545),(5,t148546),(6,t148547)])
theorem t109213_ok : checkTreeNode 11 72 10 [4,2,5,0,1,0,0,8,9,3] [] [] t109213 = true := by
  dsimp only [t109213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148544_ok,t148545_ok,t148546_ok,t148547_ok]
  decide +kernel
def t109212 : CertTree := (.branch false t148540 [(3,t148541),(5,t148542),(8,t148543)])
theorem t109212_ok : checkTreeNode 11 72 10 [4,2,5,0,1,0,9,8,0,3] [] [] t109212 = true := by
  dsimp only [t109212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148540_ok,t148541_ok,t148542_ok,t148543_ok]
  decide +kernel
def t109211 : CertTree := (.dual 9999 [(833,p 0x54a4a0990730839468c41852082902),(1667,p 0x14948739c2108),(2500,p 0x94a439ce)] [])
theorem t109211_ok : checkTreeNode 11 72 10 [4,2,5,0,1,9,0,8,0,3] [] [] t109211 = true := by
  decide +kernel
def t109210 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109210_ok : checkTreeNode 11 72 10 [4,2,5,9,1,0,0,8,0,3] [] [] t109210 = true := by
  decide +kernel
def t109209 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t109209_ok : checkTreeNode 11 72 10 [4,2,5,0,1,0,0,8,0,3] [9] [] t109209 = true := by
  decide +kernel
def t109208 : CertTree := (.branch false t148536 [(3,t148537),(5,t148538),(7,t148539)])
theorem t109208_ok : checkTreeNode 11 72 10 [4,2,5,0,1,0,8,0,9,3] [] [] t109208 = true := by
  dsimp only [t109208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148536_ok,t148537_ok,t148538_ok,t148539_ok]
  decide +kernel
def t109207 : CertTree := (.branch false t148532 [(3,t148533),(5,t148534),(8,t148535)])
theorem t109207_ok : checkTreeNode 11 72 10 [4,2,5,0,1,0,8,9,0,3] [] [] t109207 = true := by
  dsimp only [t109207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148532_ok,t148533_ok,t148534_ok,t148535_ok]
  decide +kernel
def t109206 : CertTree := (.dual 9998 [(833,p 0x555290710830841478c41862082902),(2500,p 0x2a4210)] [])
theorem t109206_ok : checkTreeNode 11 72 10 [4,2,5,0,1,9,8,0,0,3] [] [] t109206 = true := by
  decide +kernel
def t109205 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t109205_ok : checkTreeNode 11 72 10 [4,2,5,9,1,0,8,0,0,3] [] [] t109205 = true := by
  decide +kernel
def t109204 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t109204_ok : checkTreeNode 11 72 10 [4,2,5,0,1,0,8,0,0,3] [9] [] t109204 = true := by
  decide +kernel
def t108932 : CertTree := (.branch false t148262 [(1,t148263),(3,t148264),(7,t148265)])
theorem t108932_ok : checkTreeNode 11 72 10 [2,0,6,0,1,8,5,0,4,3] [] [] t108932 = true := by
  dsimp only [t108932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148262_ok,t148263_ok,t148264_ok,t148265_ok]
  decide +kernel
def t108931 : CertTree := (.branch false t148258 [(1,t148259),(5,t148260),(7,t148261)])
theorem t108931_ok : checkTreeNode 11 72 10 [2,0,6,8,1,0,5,0,4,3] [] [] t108931 = true := by
  dsimp only [t108931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148258_ok,t148259_ok,t148260_ok,t148261_ok]
  decide +kernel
def t108930 : CertTree := (.conflictDup 0 3 7 10)
theorem t108930_ok : checkTreeNode 11 72 10 [2,8,6,0,1,0,5,9,4,3] [] [] t108930 = true := by
  decide +kernel
def t108929 : CertTree := (.conflictDup 1 3 5 7)
theorem t108929_ok : checkTreeNode 11 72 10 [2,8,6,0,1,9,5,0,4,3] [] [] t108929 = true := by
  decide +kernel
def t108928 : CertTree := (.conflictDup 0 2 3 5)
theorem t108928_ok : checkTreeNode 11 72 10 [2,8,6,9,1,0,5,0,4,3] [] [] t108928 = true := by
  decide +kernel
def t108927 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t108927_ok : checkTreeNode 11 72 10 [2,8,6,0,1,0,5,0,4,3] [9] [] t108927 = true := by
  decide +kernel
def t108926 : CertTree := (.branch false t148254 [(2,t148255),(3,t148256),(5,t148257)])
theorem t108926_ok : checkTreeNode 11 72 10 [2,6,0,0,1,0,5,9,4,3] [] [] t108926 = true := by
  dsimp only [t108926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148254_ok,t148255_ok,t148256_ok,t148257_ok]
  decide +kernel
def t108925 : CertTree := (.advance 4 6 t148253)
theorem t108925_ok : checkTreeNode 11 72 10 [2,6,0,0,1,9,5,0,4,3] [] [] t108925 = true := by
  dsimp only [t108925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148253_ok]
  decide +kernel
def t108924 : CertTree := (.advance 3 5 t148252)
theorem t108924_ok : checkTreeNode 11 72 10 [2,6,0,9,1,0,5,0,4,3] [] [] t108924 = true := by
  dsimp only [t108924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148252_ok]
  decide +kernel
def t108923 : CertTree := (.branch false t148248 [(3,t148249),(5,t148250),(7,t148251)])
theorem t108923_ok : checkTreeNode 11 72 10 [2,6,9,0,1,0,5,0,4,3] [] [] t108923 = true := by
  dsimp only [t108923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148248_ok,t148249_ok,t148250_ok,t148251_ok]
  decide +kernel
def t108922 : CertTree := (.dual 10000 [(526,p 0x54a41c890628f2c518828c2),(527,p 0x54a41c78e628d2c318818c2),(526,p 0x54941c78e628b2c318818c2)] [])
theorem t108922_ok : checkTreeNode 11 72 10 [2,6,0,0,1,0,5,0,4,3] [9] [] t108922 = true := by
  decide +kernel
def t69626 : CertTree := (.branch false t109231 [(2,t109232),(3,t109233),(5,t109234)])
theorem t69626_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,5,8,7,3] [] [] t69626 = true := by
  dsimp only [t69626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109231_ok,t109232_ok,t109233_ok,t109234_ok]
  decide +kernel
def t69625 : CertTree := (.advance 4 6 t109230)
theorem t69625_ok : checkTreeNode 11 72 9 [4,2,0,0,1,8,5,0,7,3] [] [] t69625 = true := by
  dsimp only [t69625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109230_ok]
  decide +kernel
def t69624 : CertTree := (.advance 3 5 t109229)
theorem t69624_ok : checkTreeNode 11 72 9 [4,2,0,8,1,0,5,0,7,3] [] [] t69624 = true := by
  dsimp only [t69624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109229_ok]
  decide +kernel
def t69623 : CertTree := (.conflictDup 1 3 8 10)
theorem t69623_ok : checkTreeNode 11 72 9 [4,2,8,0,1,0,5,0,7,3] [] [] t69623 = true := by
  decide +kernel
def t69622 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69622_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,5,0,7,3] [8] [] t69622 = true := by
  decide +kernel
def t69621 : CertTree := (.branch false t109225 [(2,t109226),(3,t109227),(5,t109228)])
theorem t69621_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,5,7,8,3] [] [] t69621 = true := by
  dsimp only [t69621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109225_ok,t109226_ok,t109227_ok,t109228_ok]
  decide +kernel
def t69620 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t69620_ok : checkTreeNode 11 72 9 [4,2,0,0,1,8,5,7,0,3] [] [] t69620 = true := by
  decide +kernel
def t69619 : CertTree := (.advance 3 5 t109224)
theorem t69619_ok : checkTreeNode 11 72 9 [4,2,0,8,1,0,5,7,0,3] [] [] t69619 = true := by
  dsimp only [t69619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109224_ok]
  decide +kernel
def t69618 : CertTree := (.branch false t109220 [(3,t109221),(5,t109222),(8,t109223)])
theorem t69618_ok : checkTreeNode 11 72 9 [4,2,8,0,1,0,5,7,0,3] [] [] t69618 = true := by
  dsimp only [t69618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109220_ok,t109221_ok,t109222_ok,t109223_ok]
  decide +kernel
def t69617 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69617_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,5,7,0,3] [8] [] t69617 = true := by
  decide +kernel
def t69616 : CertTree := (.branch false t109215 [(2,t109216),(5,t109217),(7,t109218),(8,t109219)])
theorem t69616_ok : checkTreeNode 11 72 9 [4,2,0,7,1,0,5,0,0,3] [] [] t69616 = true := by
  dsimp only [t69616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109215_ok,t109216_ok,t109217_ok,t109218_ok,t109219_ok]
  decide +kernel
def t69615 : CertTree := (.advance 1 3 t109214)
theorem t69615_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,5,0,8,3] [] [] t69615 = true := by
  dsimp only [t69615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109214_ok]
  decide +kernel
def t69614 : CertTree := (.conflictDup 0 3 6 8)
theorem t69614_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,5,8,0,3] [] [] t69614 = true := by
  decide +kernel
def t69613 : CertTree := (.conflictDup 0 3 5 7)
theorem t69613_ok : checkTreeNode 11 72 9 [4,2,7,0,1,8,5,0,0,3] [] [] t69613 = true := by
  decide +kernel
def t69612 : CertTree := (.conflictDup 1 3 3 5)
theorem t69612_ok : checkTreeNode 11 72 9 [4,2,7,8,1,0,5,0,0,3] [] [] t69612 = true := by
  decide +kernel
def t69611 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69611_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,5,0,0,3] [8] [] t69611 = true := by
  decide +kernel
def t69610 : CertTree := (.conflictDup 0 3 8 10)
theorem t69610_ok : checkTreeNode 11 72 9 [4,2,5,0,1,0,0,0,8,3] [] [] t69610 = true := by
  decide +kernel
def t69609 : CertTree := (.branch false t109209 [(3,t109210),(5,t109211),(6,t109212),(8,t109213)])
theorem t69609_ok : checkTreeNode 11 72 9 [4,2,5,0,1,0,0,8,0,3] [] [] t69609 = true := by
  dsimp only [t69609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109209_ok,t109210_ok,t109211_ok,t109212_ok,t109213_ok]
  decide +kernel
def t69608 : CertTree := (.branch false t109204 [(3,t109205),(5,t109206),(7,t109207),(8,t109208)])
theorem t69608_ok : checkTreeNode 11 72 9 [4,2,5,0,1,0,8,0,0,3] [] [] t69608 = true := by
  dsimp only [t69608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109204_ok,t109205_ok,t109206_ok,t109207_ok,t109208_ok]
  decide +kernel
def t69607 : CertTree := (.dual 10000 [(909,p 0xaaaa90730839468c41862082902),(2273,p 0xaa239ce)] [])
theorem t69607_ok : checkTreeNode 11 72 9 [4,2,5,0,1,8,0,0,0,3] [] [] t69607 = true := by
  decide +kernel
def t69606 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t69606_ok : checkTreeNode 11 72 9 [4,2,5,8,1,0,0,0,0,3] [] [] t69606 = true := by
  decide +kernel
def t69605 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69605_ok : checkTreeNode 11 72 9 [4,2,5,0,1,0,0,0,0,3] [8] [] t69605 = true := by
  decide +kernel
def t69393 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69393_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,8,5,4,3] [] [] t69393 = true := by
  decide +kernel
def t69392 : CertTree := (.conflictDup 4 6 7 9)
theorem t69392_ok : checkTreeNode 11 72 9 [2,0,6,0,1,8,0,5,4,3] [] [] t69392 = true := by
  decide +kernel
def t69391 : CertTree := (.conflictDup 3 5 7 9)
theorem t69391_ok : checkTreeNode 11 72 9 [2,0,6,8,1,0,0,5,4,3] [] [] t69391 = true := by
  decide +kernel
def t69390 : CertTree := (.dual 4 [(1,p 0x133463142908),(1,p 0xf3463142908)] [])
theorem t69390_ok : checkTreeNode 11 72 9 [2,8,6,0,1,0,0,5,4,3] [] [] t69390 = true := by
  decide +kernel
def t69389 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t69389_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,0,5,4,3] [8] [] t69389 = true := by
  decide +kernel
def t69388 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69388_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,5,8,4,3] [] [] t69388 = true := by
  decide +kernel
def t69387 : CertTree := (.advance 4 6 t108932)
theorem t69387_ok : checkTreeNode 11 72 9 [2,0,6,0,1,8,5,0,4,3] [] [] t69387 = true := by
  dsimp only [t69387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108932_ok]
  decide +kernel
def t69386 : CertTree := (.advance 3 5 t108931)
theorem t69386_ok : checkTreeNode 11 72 9 [2,0,6,8,1,0,5,0,4,3] [] [] t69386 = true := by
  dsimp only [t69386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108931_ok]
  decide +kernel
def t69385 : CertTree := (.branch false t108927 [(3,t108928),(5,t108929),(7,t108930)])
theorem t69385_ok : checkTreeNode 11 72 9 [2,8,6,0,1,0,5,0,4,3] [] [] t69385 = true := by
  dsimp only [t69385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108927_ok,t108928_ok,t108929_ok,t108930_ok]
  decide +kernel
def t69384 : CertTree := (.dual 10000 [(769,p 0x54a41ca90628f1883162882),(385,p 0x54a41c78e628b14830e1882)] [])
theorem t69384_ok : checkTreeNode 11 72 9 [2,0,6,0,1,0,5,0,4,3] [8] [] t69384 = true := by
  decide +kernel
def t69383 : CertTree := (.branch false t108922 [(2,t108923),(3,t108924),(5,t108925),(7,t108926)])
theorem t69383_ok : checkTreeNode 11 72 9 [2,6,0,0,1,0,5,0,4,3] [] [] t69383 = true := by
  dsimp only [t69383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108922_ok,t108923_ok,t108924_ok,t108925_ok,t108926_ok]
  decide +kernel
def t37723 : CertTree := (.branch false t69622 [(2,t69623),(3,t69624),(5,t69625),(7,t69626)])
theorem t37723_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,5,0,7,3] [] [] t37723 = true := by
  dsimp only [t37723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69622_ok,t69623_ok,t69624_ok,t69625_ok,t69626_ok]
  decide +kernel
def t37722 : CertTree := (.branch false t69617 [(2,t69618),(3,t69619),(5,t69620),(8,t69621)])
theorem t37722_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,5,7,0,3] [] [] t37722 = true := by
  dsimp only [t37722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69617_ok,t69618_ok,t69619_ok,t69620_ok,t69621_ok]
  decide +kernel
def t37721 : CertTree := (.dual 2 [(1,p 0x1544841c58e18c4)] [])
theorem t37721_ok : checkTreeNode 11 72 8 [4,2,0,0,1,7,5,0,0,3] [] [] t37721 = true := by
  decide +kernel
def t37720 : CertTree := (.advance 3 5 t69616)
theorem t37720_ok : checkTreeNode 11 72 8 [4,2,0,7,1,0,5,0,0,3] [] [] t37720 = true := by
  dsimp only [t37720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69616_ok]
  decide +kernel
def t37719 : CertTree := (.branch false t69611 [(3,t69612),(5,t69613),(7,t69614),(8,t69615)])
theorem t37719_ok : checkTreeNode 11 72 8 [4,2,7,0,1,0,5,0,0,3] [] [] t37719 = true := by
  dsimp only [t37719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69611_ok,t69612_ok,t69613_ok,t69614_ok,t69615_ok]
  decide +kernel
def t37718 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t37718_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,5,0,0,3] [7] [] t37718 = true := by
  decide +kernel
def t37717 : CertTree := (.branch false t69605 [(3,t69606),(5,t69607),(6,t69608),(7,t69609),(8,t69610)])
theorem t37717_ok : checkTreeNode 11 72 8 [4,2,5,0,1,0,0,0,0,3] [] [] t37717 = true := by
  dsimp only [t37717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69605_ok,t69606_ok,t69607_ok,t69608_ok,t69609_ok,t69610_ok]
  decide +kernel
def t37595 : CertTree := (.branch false t69389 [(1,t69390),(3,t69391),(5,t69392),(6,t69393)])
theorem t37595_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,0,5,4,3] [] [] t37595 = true := by
  dsimp only [t37595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69389_ok,t69390_ok,t69391_ok,t69392_ok,t69393_ok]
  decide +kernel
def t37594 : CertTree := (.branch false t69384 [(1,t69385),(3,t69386),(5,t69387),(7,t69388)])
theorem t37594_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,5,0,4,3] [] [] t37594 = true := by
  dsimp only [t37594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69384_ok,t69385_ok,t69386_ok,t69387_ok,t69388_ok]
  decide +kernel
def t37593 : CertTree := (.advance 0 2 t69383)
theorem t37593_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,5,0,4,3] [] [] t37593 = true := by
  dsimp only [t37593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69383_ok]
  decide +kernel
def t17729 : CertTree := (.branch false t37718 [(2,t37719),(3,t37720),(5,t37721),(7,t37722),(8,t37723)])
theorem t17729_ok : checkTreeNode 11 72 7 [4,2,0,0,1,0,5,0,0,3] [] [] t17729 = true := by
  dsimp only [t17729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37718_ok,t37719_ok,t37720_ok,t37721_ok,t37722_ok,t37723_ok]
  decide +kernel
def t17728 : CertTree := (.advance 1 3 t37717)
theorem t17728_ok : checkTreeNode 11 72 7 [4,2,5,0,1,0,0,0,0,3] [] [] t17728 = true := by
  dsimp only [t17728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37717_ok]
  decide +kernel
def t17640 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t17640_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,6,5,4,3] [] [] t17640 = true := by
  decide +kernel
def t17639 : CertTree := (.conflictDup 4 6 8 10)
theorem t17639_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,0,5,4,3] [] [] t17639 = true := by
  decide +kernel
def t17638 : CertTree := (.conflictDup 3 5 8 10)
theorem t17638_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,0,5,4,3] [] [] t17638 = true := by
  decide +kernel
def t17637 : CertTree := (.advance 8 10 t37595)
theorem t17637_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,0,5,4,3] [] [] t17637 = true := by
  dsimp only [t17637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37595_ok]
  decide +kernel
def t17636 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t17636_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,0,5,4,3] [] [] t17636 = true := by
  decide +kernel
def t17635 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17635_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,0,5,4,3] [6] [] t17635 = true := by
  decide +kernel
def t17634 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t17634_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,5,6,4,3] [] [] t17634 = true := by
  decide +kernel
def t17633 : CertTree := (.conflictDup 4 6 8 10)
theorem t17633_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,5,0,4,3] [] [] t17633 = true := by
  decide +kernel
def t17632 : CertTree := (.conflictDup 3 5 8 10)
theorem t17632_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,5,0,4,3] [] [] t17632 = true := by
  decide +kernel
def t17631 : CertTree := (.advance 8 10 t37594)
theorem t17631_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,5,0,4,3] [] [] t17631 = true := by
  dsimp only [t17631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37594_ok]
  decide +kernel
def t17630 : CertTree := (.advance 8 10 t37593)
theorem t17630_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,5,0,4,3] [] [] t17630 = true := by
  dsimp only [t17630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37593_ok]
  decide +kernel
def t17629 : CertTree := (.dual 20 [(1,p 0xa94839520c51e6962882),(1,p 0xa9483911cc51a5922082),(1,p 0x14840f18c51638e1882)] [])
theorem t17629_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,5,0,4,3] [6] [] t17629 = true := by
  decide +kernel
def t6318 : CertTree := (.advance 0 2 t17729)
theorem t6318_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,5,0,0,3] [] [] t6318 = true := by
  dsimp only [t6318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17729_ok]
  decide +kernel
def t6317 : CertTree := (.conflictDup 0 2 4 6)
theorem t6317_ok : checkTreeNode 11 72 6 [4,2,0,0,1,5,0,0,0,3] [] [] t6317 = true := by
  decide +kernel
def t6316 : CertTree := (.conflictDup 0 2 3 5)
theorem t6316_ok : checkTreeNode 11 72 6 [4,2,0,5,1,0,0,0,0,3] [] [] t6316 = true := by
  decide +kernel
def t6315 : CertTree := (.advance 0 2 t17728)
theorem t6315_ok : checkTreeNode 11 72 6 [4,2,5,0,1,0,0,0,0,3] [] [] t6315 = true := by
  dsimp only [t6315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17728_ok]
  decide +kernel
def t6314 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t6314_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,0,0,0,3] [5] [] t6314 = true := by
  decide +kernel
def t6253 : CertTree := (.branch false t17635 [(1,t17636),(2,t17637),(3,t17638),(5,t17639),(6,t17640)])
theorem t6253_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,0,5,4,3] [] [] t6253 = true := by
  dsimp only [t6253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17635_ok,t17636_ok,t17637_ok,t17638_ok,t17639_ok,t17640_ok]
  decide +kernel
def t6252 : CertTree := (.branch false t17629 [(1,t17630),(2,t17631),(3,t17632),(5,t17633),(7,t17634)])
theorem t6252_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,5,0,4,3] [] [] t6252 = true := by
  dsimp only [t6252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17629_ok,t17630_ok,t17631_ok,t17632_ok,t17633_ok,t17634_ok]
  decide +kernel
end Pure11L72
