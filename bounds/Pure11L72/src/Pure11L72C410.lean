import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226013 : CertTree := (.conflictDup 2 5 6 10)
theorem t226013_ok : checkTreeNode 11 72 16 [1,9,14,2,11,6,15,5,3,4] [] [] t226013 = true := by
  decide +kernel
def t226012 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t226012_ok : checkTreeNode 11 72 16 [1,9,14,2,11,6,0,5,3,4] [15] [] t226012 = true := by
  decide +kernel
def t220688 : CertTree := (.conflictDup 3 6 6 8)
theorem t220688_ok : checkTreeNode 11 72 15 [1,9,0,2,11,6,14,5,3,4] [] [] t220688 = true := by
  decide +kernel
def t220687 : CertTree := (.branch false t226012 [(6,t226013)])
theorem t220687_ok : checkTreeNode 11 72 15 [1,9,14,2,11,6,0,5,3,4] [] [] t220687 = true := by
  dsimp only [t220687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226012_ok,t226013_ok]
  decide +kernel
def t220686 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t220686_ok : checkTreeNode 11 72 15 [1,9,0,2,11,6,0,5,3,4] [14] [] t220686 = true := by
  decide +kernel
def t220685 : CertTree := (.conflictDup 1 4 6 9)
theorem t220685_ok : checkTreeNode 11 72 15 [1,9,11,2,0,6,14,5,3,4] [] [] t220685 = true := by
  decide +kernel
def t220684 : CertTree := (.conflictDup 1 3 4 6)
theorem t220684_ok : checkTreeNode 11 72 15 [1,9,11,2,14,6,0,5,3,4] [] [] t220684 = true := by
  decide +kernel
def t220683 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t220683_ok : checkTreeNode 11 72 15 [1,9,11,2,0,6,0,5,3,4] [14] [] t220683 = true := by
  decide +kernel
def t220682 : CertTree := (.conflictDup 0 3 6 8)
theorem t220682_ok : checkTreeNode 11 72 15 [1,11,8,2,0,5,14,6,3,4] [] [] t220682 = true := by
  decide +kernel
def t220681 : CertTree := (.conflictDup 1 3 4 6)
theorem t220681_ok : checkTreeNode 11 72 15 [1,11,8,2,14,5,0,6,3,4] [] [] t220681 = true := by
  decide +kernel
def t220680 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t220680_ok : checkTreeNode 11 72 15 [1,11,8,2,0,5,0,6,3,4] [14] [] t220680 = true := by
  decide +kernel
def t220679 : CertTree := (.conflictDup 2 4 7 9)
theorem t220679_ok : checkTreeNode 11 72 15 [1,8,14,2,10,5,6,13,3,4] [] [] t220679 = true := by
  decide +kernel
def t220678 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220678_ok : checkTreeNode 11 72 15 [1,8,0,2,10,5,6,13,3,4] [14] [] t220678 = true := by
  decide +kernel
def t220677 : CertTree := (.conflictDup 5 7 7 9)
theorem t220677_ok : checkTreeNode 11 72 15 [1,9,0,2,6,5,12,14,3,4] [] [] t220677 = true := by
  decide +kernel
def t220676 : CertTree := (.conflictDup 1 3 4 7)
theorem t220676_ok : checkTreeNode 11 72 15 [1,9,14,2,6,5,12,0,3,4] [] [] t220676 = true := by
  decide +kernel
def t220675 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t220675_ok : checkTreeNode 11 72 15 [1,9,0,2,6,5,12,0,3,4] [14] [] t220675 = true := by
  decide +kernel
def t208552 : CertTree := (.conflictDup 4 6 6 9)
theorem t208552_ok : checkTreeNode 11 72 14 [1,9,0,2,13,6,11,5,3,4] [] [] t208552 = true := by
  decide +kernel
def t208551 : CertTree := (.conflictDup 0 3 6 10)
theorem t208551_ok : checkTreeNode 11 72 14 [1,9,13,2,0,6,11,5,3,4] [] [] t208551 = true := by
  decide +kernel
def t208550 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208550_ok : checkTreeNode 11 72 14 [1,9,0,2,0,6,11,5,3,4] [13] [] t208550 = true := by
  decide +kernel
def t208549 : CertTree := (.branch false t220686 [(2,t220687),(6,t220688)])
theorem t208549_ok : checkTreeNode 11 72 14 [1,9,0,2,11,6,0,5,3,4] [] [] t208549 = true := by
  dsimp only [t208549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220686_ok,t220687_ok,t220688_ok]
  decide +kernel
def t208548 : CertTree := (.branch false t220683 [(4,t220684),(6,t220685)])
theorem t208548_ok : checkTreeNode 11 72 14 [1,9,11,2,0,6,0,5,3,4] [] [] t208548 = true := by
  dsimp only [t208548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220683_ok,t220684_ok,t220685_ok]
  decide +kernel
def t208547 : CertTree := (.conflictDup 4 6 7 9)
theorem t208547_ok : checkTreeNode 11 72 14 [1,8,0,2,10,6,5,13,3,4] [] [] t208547 = true := by
  decide +kernel
def t208546 : CertTree := (.conflictDup 1 3 4 7)
theorem t208546_ok : checkTreeNode 11 72 14 [1,8,13,2,10,6,5,0,3,4] [] [] t208546 = true := by
  decide +kernel
def t208545 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t208545_ok : checkTreeNode 11 72 14 [1,8,0,2,10,6,5,0,3,4] [13] [] t208545 = true := by
  decide +kernel
def t208544 : CertTree := (.conflictDup 1 4 7 10)
theorem t208544_ok : checkTreeNode 11 72 14 [1,8,10,2,0,6,5,13,3,4] [] [] t208544 = true := by
  decide +kernel
def t208543 : CertTree := (.conflictDup 0 3 4 6)
theorem t208543_ok : checkTreeNode 11 72 14 [1,8,10,2,13,6,5,0,3,4] [] [] t208543 = true := by
  decide +kernel
def t208542 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t208542_ok : checkTreeNode 11 72 14 [1,8,10,2,0,6,5,0,3,4] [13] [] t208542 = true := by
  decide +kernel
def t208541 : CertTree := (.conflictDup 3 6 6 10)
theorem t208541_ok : checkTreeNode 11 72 14 [1,10,0,2,6,13,5,9,3,4] [] [] t208541 = true := by
  decide +kernel
def t208540 : CertTree := (.conflictDup 2 5 6 10)
theorem t208540_ok : checkTreeNode 11 72 14 [1,10,13,2,6,0,5,9,3,4] [] [] t208540 = true := by
  decide +kernel
def t208539 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208539_ok : checkTreeNode 11 72 14 [1,10,0,2,6,0,5,9,3,4] [13] [] t208539 = true := by
  decide +kernel
def t208538 : CertTree := (.branch false t220680 [(4,t220681),(6,t220682)])
theorem t208538_ok : checkTreeNode 11 72 14 [1,11,8,2,0,5,0,6,3,4] [] [] t208538 = true := by
  dsimp only [t208538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220680_ok,t220681_ok,t220682_ok]
  decide +kernel
def t208537 : CertTree := (.branch false t220678 [(2,t220679)])
theorem t208537_ok : checkTreeNode 11 72 14 [1,8,0,2,10,5,6,13,3,4] [] [] t208537 = true := by
  dsimp only [t208537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220678_ok,t220679_ok]
  decide +kernel
def t208536 : CertTree := (.conflictDup 1 3 4 7)
theorem t208536_ok : checkTreeNode 11 72 14 [1,8,13,2,10,5,6,0,3,4] [] [] t208536 = true := by
  decide +kernel
def t208535 : CertTree := (.dual 9 [(1,p 0x54a41c520c2c418820c2)] [])
theorem t208535_ok : checkTreeNode 11 72 14 [1,8,0,2,10,5,6,0,3,4] [13] [] t208535 = true := by
  decide +kernel
def t208534 : CertTree := (.conflictDup 1 4 7 10)
theorem t208534_ok : checkTreeNode 11 72 14 [1,8,10,2,0,5,6,13,3,4] [] [] t208534 = true := by
  decide +kernel
def t208533 : CertTree := (.conflictDup 1 3 4 6)
theorem t208533_ok : checkTreeNode 11 72 14 [1,8,10,2,13,5,6,0,3,4] [] [] t208533 = true := by
  decide +kernel
def t208532 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t208532_ok : checkTreeNode 11 72 14 [1,8,10,2,0,5,6,0,3,4] [13] [] t208532 = true := by
  decide +kernel
def t208531 : CertTree := (.branch false t220675 [(2,t220676),(7,t220677)])
theorem t208531_ok : checkTreeNode 11 72 14 [1,9,0,2,6,5,12,0,3,4] [] [] t208531 = true := by
  dsimp only [t208531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220675_ok,t220676_ok,t220677_ok]
  decide +kernel
def t185565 : CertTree := (.branch false t208550 [(2,t208551),(4,t208552)])
theorem t185565_ok : checkTreeNode 11 72 13 [1,9,0,2,0,6,11,5,3,4] [] [] t185565 = true := by
  dsimp only [t185565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208550_ok,t208551_ok,t208552_ok]
  decide +kernel
def t185564 : CertTree := (.advance 3 5 t208549)
theorem t185564_ok : checkTreeNode 11 72 13 [1,9,0,2,11,6,0,5,3,4] [] [] t185564 = true := by
  dsimp only [t185564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208549_ok]
  decide +kernel
def t185563 : CertTree := (.advance 2 4 t208548)
theorem t185563_ok : checkTreeNode 11 72 13 [1,9,11,2,0,6,0,5,3,4] [] [] t185563 = true := by
  dsimp only [t185563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208548_ok]
  decide +kernel
def t185562 : CertTree := (.conflictDup 4 6 6 9)
theorem t185562_ok : checkTreeNode 11 72 13 [1,8,0,2,12,6,5,10,3,4] [] [] t185562 = true := by
  decide +kernel
def t185561 : CertTree := (.conflictDup 1 4 6 10)
theorem t185561_ok : checkTreeNode 11 72 13 [1,8,12,2,0,6,5,10,3,4] [] [] t185561 = true := by
  decide +kernel
def t185560 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185560_ok : checkTreeNode 11 72 13 [1,8,0,2,0,6,5,10,3,4] [12] [] t185560 = true := by
  decide +kernel
def t185559 : CertTree := (.branch false t208545 [(2,t208546),(7,t208547)])
theorem t185559_ok : checkTreeNode 11 72 13 [1,8,0,2,10,6,5,0,3,4] [] [] t185559 = true := by
  dsimp only [t185559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208545_ok,t208546_ok,t208547_ok]
  decide +kernel
def t185558 : CertTree := (.branch false t208542 [(4,t208543),(7,t208544)])
theorem t185558_ok : checkTreeNode 11 72 13 [1,8,10,2,0,6,5,0,3,4] [] [] t185558 = true := by
  dsimp only [t185558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208542_ok,t208543_ok,t208544_ok]
  decide +kernel
def t185557 : CertTree := (.branch false t208539 [(2,t208540),(5,t208541)])
theorem t185557_ok : checkTreeNode 11 72 13 [1,10,0,2,6,0,5,9,3,4] [] [] t185557 = true := by
  dsimp only [t185557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208539_ok,t208540_ok,t208541_ok]
  decide +kernel
def t185556 : CertTree := (.conflictDup 4 6 7 9)
theorem t185556_ok : checkTreeNode 11 72 13 [1,10,0,2,6,9,5,12,3,4] [] [] t185556 = true := by
  decide +kernel
def t185555 : CertTree := (.conflictDup 2 4 5 7)
theorem t185555_ok : checkTreeNode 11 72 13 [1,10,12,2,6,9,5,0,3,4] [] [] t185555 = true := by
  decide +kernel
def t185554 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t185554_ok : checkTreeNode 11 72 13 [1,10,0,2,6,9,5,0,3,4] [12] [] t185554 = true := by
  decide +kernel
def t185553 : CertTree := (.conflictDup 4 6 7 10)
theorem t185553_ok : checkTreeNode 11 72 13 [1,9,0,2,6,12,5,11,3,4] [] [] t185553 = true := by
  decide +kernel
def t185552 : CertTree := (.conflictDup 2 4 7 9)
theorem t185552_ok : checkTreeNode 11 72 13 [1,9,12,2,6,0,5,11,3,4] [] [] t185552 = true := by
  decide +kernel
def t185551 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t185551_ok : checkTreeNode 11 72 13 [1,9,0,2,6,0,5,11,3,4] [12] [] t185551 = true := by
  decide +kernel
def t185550 : CertTree := (.conflictDup 3 6 7 10)
theorem t185550_ok : checkTreeNode 11 72 13 [1,9,0,2,6,11,5,12,3,4] [] [] t185550 = true := by
  decide +kernel
def t185549 : CertTree := (.conflictDup 0 3 4 7)
theorem t185549_ok : checkTreeNode 11 72 13 [1,9,12,2,6,11,5,0,3,4] [] [] t185549 = true := by
  decide +kernel
def t185548 : CertTree := (.dual 10004 [(385,p 0x15290714830a4144a083c618828c2),(769,p 0x2a520e2c518818c2)] [])
theorem t185548_ok : checkTreeNode 11 72 13 [1,9,0,2,6,11,5,0,3,4] [12] [] t185548 = true := by
  decide +kernel
def t185547 : CertTree := (.conflictDup 2 5 7 10)
theorem t185547_ok : checkTreeNode 11 72 13 [1,9,11,2,6,0,5,12,3,4] [] [] t185547 = true := by
  decide +kernel
def t185546 : CertTree := (.conflictDup 0 4 4 7)
theorem t185546_ok : checkTreeNode 11 72 13 [1,9,11,2,6,12,5,0,3,4] [] [] t185546 = true := by
  decide +kernel
def t185545 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t185545_ok : checkTreeNode 11 72 13 [1,9,11,2,6,0,5,0,3,4] [12] [] t185545 = true := by
  decide +kernel
def t185544 : CertTree := (.conflictDup 0 4 7 10)
theorem t185544_ok : checkTreeNode 11 72 13 [1,10,6,2,0,9,5,12,3,4] [] [] t185544 = true := by
  decide +kernel
def t185543 : CertTree := (.conflictDup 3 5 5 7)
theorem t185543_ok : checkTreeNode 11 72 13 [1,10,6,2,12,9,5,0,3,4] [] [] t185543 = true := by
  decide +kernel
def t185542 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185542_ok : checkTreeNode 11 72 13 [1,10,6,2,0,9,5,0,3,4] [12] [] t185542 = true := by
  decide +kernel
def t185541 : CertTree := (.conflictDup 2 5 7 10)
theorem t185541_ok : checkTreeNode 11 72 13 [1,9,6,2,11,0,5,12,3,4] [] [] t185541 = true := by
  decide +kernel
def t185540 : CertTree := (.conflictDup 1 4 5 7)
theorem t185540_ok : checkTreeNode 11 72 13 [1,9,6,2,11,12,5,0,3,4] [] [] t185540 = true := by
  decide +kernel
def t185539 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t185539_ok : checkTreeNode 11 72 13 [1,9,6,2,11,0,5,0,3,4] [12] [] t185539 = true := by
  decide +kernel
def t185538 : CertTree := (.conflictDup 4 6 6 8)
theorem t185538_ok : checkTreeNode 11 72 13 [1,0,8,2,12,5,11,6,3,4] [] [] t185538 = true := by
  decide +kernel
def t185537 : CertTree := (.conflictDup 0 2 7 10)
theorem t185537_ok : checkTreeNode 11 72 13 [1,12,8,2,0,5,11,6,3,4] [] [] t185537 = true := by
  decide +kernel
def t185536 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t185536_ok : checkTreeNode 11 72 13 [1,0,8,2,0,5,11,6,3,4] [12] [] t185536 = true := by
  decide +kernel
def t185535 : CertTree := (.advance 7 10 t208538)
theorem t185535_ok : checkTreeNode 11 72 13 [1,11,8,2,0,5,0,6,3,4] [] [] t185535 = true := by
  dsimp only [t185535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208538_ok]
  decide +kernel
def t185534 : CertTree := (.conflictDup 4 6 7 10)
theorem t185534_ok : checkTreeNode 11 72 13 [1,8,0,2,12,5,6,10,3,4] [] [] t185534 = true := by
  decide +kernel
def t185533 : CertTree := (.conflictDup 0 4 6 10)
theorem t185533_ok : checkTreeNode 11 72 13 [1,8,12,2,0,5,6,10,3,4] [] [] t185533 = true := by
  decide +kernel
def t185532 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185532_ok : checkTreeNode 11 72 13 [1,8,0,2,0,5,6,10,3,4] [12] [] t185532 = true := by
  decide +kernel
def t185531 : CertTree := (.branch false t208535 [(2,t208536),(7,t208537)])
theorem t185531_ok : checkTreeNode 11 72 13 [1,8,0,2,10,5,6,0,3,4] [] [] t185531 = true := by
  dsimp only [t185531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208535_ok,t208536_ok,t208537_ok]
  decide +kernel
def t185530 : CertTree := (.branch false t208532 [(4,t208533),(7,t208534)])
theorem t185530_ok : checkTreeNode 11 72 13 [1,8,10,2,0,5,6,0,3,4] [] [] t185530 = true := by
  dsimp only [t185530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208532_ok,t208533_ok,t208534_ok]
  decide +kernel
def t185529 : CertTree := (.dual 2 [(1,p 0x739c20c6),(1,p 0x39ce)] [])
theorem t185529_ok : checkTreeNode 11 72 13 [1,9,0,2,6,5,0,12,3,4] [] [] t185529 = true := by
  decide +kernel
def t185528 : CertTree := (.advance 3 6 t208531)
theorem t185528_ok : checkTreeNode 11 72 13 [1,9,0,2,6,5,12,0,3,4] [] [] t185528 = true := by
  dsimp only [t185528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208531_ok]
  decide +kernel
def t185527 : CertTree := (.dual 2 [(1,p 0x2639ce),(1,p 0x39ce)] [])
theorem t185527_ok : checkTreeNode 11 72 13 [1,9,12,2,6,5,0,0,3,4] [] [] t185527 = true := by
  decide +kernel
def t185526 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t185526_ok : checkTreeNode 11 72 13 [1,9,0,2,6,5,0,0,3,4] [12] [] t185526 = true := by
  decide +kernel
def t185525 : CertTree := (.conflictDup 0 4 7 10)
theorem t185525_ok : checkTreeNode 11 72 13 [1,10,6,2,0,5,9,12,3,4] [] [] t185525 = true := by
  decide +kernel
def t185524 : CertTree := (.conflictDup 3 5 5 7)
theorem t185524_ok : checkTreeNode 11 72 13 [1,10,6,2,12,5,9,0,3,4] [] [] t185524 = true := by
  decide +kernel
def t185523 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t185523_ok : checkTreeNode 11 72 13 [1,10,6,2,0,5,9,0,3,4] [12] [] t185523 = true := by
  decide +kernel
def t153813 : CertTree := (.advance 7 10 t185565)
theorem t153813_ok : checkTreeNode 11 72 12 [1,9,0,2,0,6,11,5,3,4] [] [] t153813 = true := by
  dsimp only [t153813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185565_ok]
  decide +kernel
def t153812 : CertTree := (.advance 7 10 t185564)
theorem t153812_ok : checkTreeNode 11 72 12 [1,9,0,2,11,6,0,5,3,4] [] [] t153812 = true := by
  dsimp only [t153812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185564_ok]
  decide +kernel
def t153811 : CertTree := (.advance 7 10 t185563)
theorem t153811_ok : checkTreeNode 11 72 12 [1,9,11,2,0,6,0,5,3,4] [] [] t153811 = true := by
  dsimp only [t153811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185563_ok]
  decide +kernel
def t153810 : CertTree := (.dual 16 [(2,p 0x1520e61e31482c418820c2),(1,p 0x1e39cc34629020c6)] [])
theorem t153810_ok : checkTreeNode 11 72 12 [1,9,0,2,0,6,0,5,3,4] [11] [] t153810 = true := by
  decide +kernel
def t153809 : CertTree := (.branch false t185560 [(2,t185561),(4,t185562)])
theorem t153809_ok : checkTreeNode 11 72 12 [1,8,0,2,0,6,5,10,3,4] [] [] t153809 = true := by
  dsimp only [t153809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185560_ok,t185561_ok,t185562_ok]
  decide +kernel
def t153808 : CertTree := (.advance 3 5 t185559)
theorem t153808_ok : checkTreeNode 11 72 12 [1,8,0,2,10,6,5,0,3,4] [] [] t153808 = true := by
  dsimp only [t153808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185559_ok]
  decide +kernel
def t153807 : CertTree := (.advance 2 4 t185558)
theorem t153807_ok : checkTreeNode 11 72 12 [1,8,10,2,0,6,5,0,3,4] [] [] t153807 = true := by
  dsimp only [t153807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185558_ok]
  decide +kernel
def t153806 : CertTree := (.advance 7 9 t185557)
theorem t153806_ok : checkTreeNode 11 72 12 [1,10,0,2,6,0,5,9,3,4] [] [] t153806 = true := by
  dsimp only [t153806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185557_ok]
  decide +kernel
def t153805 : CertTree := (.conflictDup 2 5 7 10)
theorem t153805_ok : checkTreeNode 11 72 12 [1,0,10,2,6,9,5,11,3,4] [] [] t153805 = true := by
  decide +kernel
def t153804 : CertTree := (.conflictDup 0 3 3 7)
theorem t153804_ok : checkTreeNode 11 72 12 [1,11,10,2,6,9,5,0,3,4] [] [] t153804 = true := by
  decide +kernel
def t153803 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t153803_ok : checkTreeNode 11 72 12 [1,0,10,2,6,9,5,0,3,4] [11] [] t153803 = true := by
  decide +kernel
def t153802 : CertTree := (.branch false t185554 [(2,t185555),(7,t185556)])
theorem t153802_ok : checkTreeNode 11 72 12 [1,10,0,2,6,9,5,0,3,4] [] [] t153802 = true := by
  dsimp only [t153802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185554_ok,t185555_ok,t185556_ok]
  decide +kernel
def t153801 : CertTree := (.branch false t185551 [(2,t185552),(5,t185553)])
theorem t153801_ok : checkTreeNode 11 72 12 [1,9,0,2,6,0,5,11,3,4] [] [] t153801 = true := by
  dsimp only [t153801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185551_ok,t185552_ok,t185553_ok]
  decide +kernel
def t153800 : CertTree := (.branch false t185548 [(2,t185549),(7,t185550)])
theorem t153800_ok : checkTreeNode 11 72 12 [1,9,0,2,6,11,5,0,3,4] [] [] t153800 = true := by
  dsimp only [t153800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185548_ok,t185549_ok,t185550_ok]
  decide +kernel
def t153799 : CertTree := (.branch false t185545 [(5,t185546),(7,t185547)])
theorem t153799_ok : checkTreeNode 11 72 12 [1,9,11,2,6,0,5,0,3,4] [] [] t153799 = true := by
  dsimp only [t153799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185545_ok,t185546_ok,t185547_ok]
  decide +kernel
def t153798 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153798_ok : checkTreeNode 11 72 12 [1,9,0,2,6,0,5,0,3,4] [11] [] t153798 = true := by
  decide +kernel
def t153797 : CertTree := (.conflictDup 4 6 6 10)
theorem t153797_ok : checkTreeNode 11 72 12 [1,0,6,2,11,10,5,9,3,4] [] [] t153797 = true := by
  decide +kernel
def t153796 : CertTree := (.conflictDup 0 2 7 9)
theorem t153796_ok : checkTreeNode 11 72 12 [1,11,6,2,0,10,5,9,3,4] [] [] t153796 = true := by
  decide +kernel
def t153795 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153795_ok : checkTreeNode 11 72 12 [1,0,6,2,0,10,5,9,3,4] [11] [] t153795 = true := by
  decide +kernel
def t153794 : CertTree := (.conflictDup 3 5 7 9)
theorem t153794_ok : checkTreeNode 11 72 12 [1,0,6,2,11,9,5,10,3,4] [] [] t153794 = true := by
  decide +kernel
def t153793 : CertTree := (.conflictDup 1 3 7 10)
theorem t153793_ok : checkTreeNode 11 72 12 [1,11,6,2,0,9,5,10,3,4] [] [] t153793 = true := by
  decide +kernel
def t153792 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153792_ok : checkTreeNode 11 72 12 [1,0,6,2,0,9,5,10,3,4] [11] [] t153792 = true := by
  decide +kernel
def t153791 : CertTree := (.conflictDup 2 5 7 10)
theorem t153791_ok : checkTreeNode 11 72 12 [1,0,6,2,10,9,5,11,3,4] [] [] t153791 = true := by
  decide +kernel
def t153790 : CertTree := (.conflictDup 1 4 4 6)
theorem t153790_ok : checkTreeNode 11 72 12 [1,11,6,2,10,9,5,0,3,4] [] [] t153790 = true := by
  decide +kernel
def t153789 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t153789_ok : checkTreeNode 11 72 12 [1,0,6,2,10,9,5,0,3,4] [11] [] t153789 = true := by
  decide +kernel
def t153788 : CertTree := (.branch false t185542 [(4,t185543),(7,t185544)])
theorem t153788_ok : checkTreeNode 11 72 12 [1,10,6,2,0,9,5,0,3,4] [] [] t153788 = true := by
  dsimp only [t153788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185542_ok,t185543_ok,t185544_ok]
  decide +kernel
def t153787 : CertTree := (.conflictDup 0 4 7 10)
theorem t153787_ok : checkTreeNode 11 72 12 [1,9,6,2,0,0,5,11,3,4] [] [] t153787 = true := by
  decide +kernel
def t153786 : CertTree := (.conflictDup 0 3 5 7)
theorem t153786_ok : checkTreeNode 11 72 12 [1,9,6,2,0,11,5,0,3,4] [] [] t153786 = true := by
  decide +kernel
def t153785 : CertTree := (.branch false t185539 [(5,t185540),(7,t185541)])
theorem t153785_ok : checkTreeNode 11 72 12 [1,9,6,2,11,0,5,0,3,4] [] [] t153785 = true := by
  dsimp only [t153785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185539_ok,t185540_ok,t185541_ok]
  decide +kernel
def t153784 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t153784_ok : checkTreeNode 11 72 12 [1,9,6,2,0,0,5,0,3,4] [11] [] t153784 = true := by
  decide +kernel
def t153783 : CertTree := (.branch false t185536 [(1,t185537),(4,t185538)])
theorem t153783_ok : checkTreeNode 11 72 12 [1,0,8,2,0,5,11,6,3,4] [] [] t153783 = true := by
  dsimp only [t153783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185536_ok,t185537_ok,t185538_ok]
  decide +kernel
def t153782 : CertTree := (.conflictDup 3 5 7 10)
theorem t153782_ok : checkTreeNode 11 72 12 [1,0,8,2,11,5,0,6,3,4] [] [] t153782 = true := by
  decide +kernel
def t153781 : CertTree := (.advance 0 2 t185535)
theorem t153781_ok : checkTreeNode 11 72 12 [1,11,8,2,0,5,0,6,3,4] [] [] t153781 = true := by
  dsimp only [t153781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185535_ok]
  decide +kernel
def t153780 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t153780_ok : checkTreeNode 11 72 12 [1,0,8,2,0,5,0,6,3,4] [11] [] t153780 = true := by
  decide +kernel
def t153779 : CertTree := (.branch false t185532 [(2,t185533),(4,t185534)])
theorem t153779_ok : checkTreeNode 11 72 12 [1,8,0,2,0,5,6,10,3,4] [] [] t153779 = true := by
  dsimp only [t153779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185532_ok,t185533_ok,t185534_ok]
  decide +kernel
def t153778 : CertTree := (.advance 3 5 t185531)
theorem t153778_ok : checkTreeNode 11 72 12 [1,8,0,2,10,5,6,0,3,4] [] [] t153778 = true := by
  dsimp only [t153778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185531_ok]
  decide +kernel
def t153777 : CertTree := (.advance 2 4 t185530)
theorem t153777_ok : checkTreeNode 11 72 12 [1,8,10,2,0,5,6,0,3,4] [] [] t153777 = true := by
  dsimp only [t153777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185530_ok]
  decide +kernel
def t153776 : CertTree := (.branch false t185526 [(2,t185527),(6,t185528),(7,t185529)])
theorem t153776_ok : checkTreeNode 11 72 12 [1,9,0,2,6,5,0,0,3,4] [] [] t153776 = true := by
  dsimp only [t153776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185526_ok,t185527_ok,t185528_ok,t185529_ok]
  decide +kernel
def t153775 : CertTree := (.conflictDup 4 6 7 10)
theorem t153775_ok : checkTreeNode 11 72 12 [1,0,6,2,11,5,10,9,3,4] [] [] t153775 = true := by
  decide +kernel
def t153774 : CertTree := (.conflictDup 0 2 7 9)
theorem t153774_ok : checkTreeNode 11 72 12 [1,11,6,2,0,5,10,9,3,4] [] [] t153774 = true := by
  decide +kernel
def t153773 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153773_ok : checkTreeNode 11 72 12 [1,0,6,2,0,5,10,9,3,4] [11] [] t153773 = true := by
  decide +kernel
def t153772 : CertTree := (.conflictDup 3 5 7 9)
theorem t153772_ok : checkTreeNode 11 72 12 [1,0,6,2,11,5,9,10,3,4] [] [] t153772 = true := by
  decide +kernel
def t153771 : CertTree := (.conflictDup 1 3 7 10)
theorem t153771_ok : checkTreeNode 11 72 12 [1,11,6,2,0,5,9,10,3,4] [] [] t153771 = true := by
  decide +kernel
def t153770 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t153770_ok : checkTreeNode 11 72 12 [1,0,6,2,0,5,9,10,3,4] [11] [] t153770 = true := by
  decide +kernel
def t153769 : CertTree := (.conflictDup 2 5 7 10)
theorem t153769_ok : checkTreeNode 11 72 12 [1,0,6,2,10,5,9,11,3,4] [] [] t153769 = true := by
  decide +kernel
def t153768 : CertTree := (.conflictDup 1 3 3 6)
theorem t153768_ok : checkTreeNode 11 72 12 [1,11,6,2,10,5,9,0,3,4] [] [] t153768 = true := by
  decide +kernel
def t153767 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t153767_ok : checkTreeNode 11 72 12 [1,0,6,2,10,5,9,0,3,4] [11] [] t153767 = true := by
  decide +kernel
def t153766 : CertTree := (.branch false t185523 [(4,t185524),(7,t185525)])
theorem t153766_ok : checkTreeNode 11 72 12 [1,10,6,2,0,5,9,0,3,4] [] [] t153766 = true := by
  dsimp only [t153766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185523_ok,t185524_ok,t185525_ok]
  decide +kernel
def t153765 : CertTree := (.conflictDup 0 4 7 10)
theorem t153765_ok : checkTreeNode 11 72 12 [1,9,6,2,0,5,0,11,3,4] [] [] t153765 = true := by
  decide +kernel
def t153764 : CertTree := (.conflictDup 0 3 5 7)
theorem t153764_ok : checkTreeNode 11 72 12 [1,9,6,2,0,5,11,0,3,4] [] [] t153764 = true := by
  decide +kernel
def t153763 : CertTree := (.conflictDup 0 3 4 6)
theorem t153763_ok : checkTreeNode 11 72 12 [1,9,6,2,11,5,0,0,3,4] [] [] t153763 = true := by
  decide +kernel
def t153762 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t153762_ok : checkTreeNode 11 72 12 [1,9,6,2,0,5,0,0,3,4] [11] [] t153762 = true := by
  decide +kernel
def t116071 : CertTree := (.conflictDup 4 6 6 8)
theorem t116071_ok : checkTreeNode 11 72 11 [1,0,0,2,9,6,10,5,3,4] [] [] t116071 = true := by
  decide +kernel
def t116070 : CertTree := (.conflictDup 2 4 7 10)
theorem t116070_ok : checkTreeNode 11 72 11 [1,0,10,2,9,6,0,5,3,4] [] [] t116070 = true := by
  decide +kernel
def t116069 : CertTree := (.conflictDup 0 2 3 5)
theorem t116069_ok : checkTreeNode 11 72 11 [1,10,0,2,9,6,0,5,3,4] [] [] t116069 = true := by
  decide +kernel
def t116068 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t116068_ok : checkTreeNode 11 72 11 [1,0,0,2,9,6,0,5,3,4] [10] [] t116068 = true := by
  decide +kernel
def t116067 : CertTree := (.dual 10003 [(53,p 0x1e39481ca31a3082),(263,p 0x1e314818a3122082),(1000,p 0x1e314814a3122082),(263,p 0x1a314814a3122082),(158,p 0x14a50a1082)] [])
theorem t116067_ok : checkTreeNode 11 72 11 [1,0,9,2,0,6,10,5,3,4] [] [] t116067 = true := by
  decide +kernel
def t116066 : CertTree := (.conflictDup 3 5 7 10)
theorem t116066_ok : checkTreeNode 11 72 11 [1,0,9,2,10,6,0,5,3,4] [] [] t116066 = true := by
  decide +kernel
def t116065 : CertTree := (.conflictDup 0 2 2 4)
theorem t116065_ok : checkTreeNode 11 72 11 [1,10,9,2,0,6,0,5,3,4] [] [] t116065 = true := by
  decide +kernel
def t116064 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t116064_ok : checkTreeNode 11 72 11 [1,0,9,2,0,6,0,5,3,4] [10] [] t116064 = true := by
  decide +kernel
def t116063 : CertTree := (.branch false t153810 [(2,t153811),(4,t153812),(6,t153813)])
theorem t116063_ok : checkTreeNode 11 72 11 [1,9,0,2,0,6,0,5,3,4] [] [] t116063 = true := by
  dsimp only [t116063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153810_ok,t153811_ok,t153812_ok,t153813_ok]
  decide +kernel
def t116062 : CertTree := (.advance 5 7 t153809)
theorem t116062_ok : checkTreeNode 11 72 11 [1,8,0,2,0,6,5,10,3,4] [] [] t116062 = true := by
  dsimp only [t116062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153809_ok]
  decide +kernel
def t116061 : CertTree := (.advance 5 7 t153808)
theorem t116061_ok : checkTreeNode 11 72 11 [1,8,0,2,10,6,5,0,3,4] [] [] t116061 = true := by
  dsimp only [t116061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153808_ok]
  decide +kernel
def t116060 : CertTree := (.advance 5 7 t153807)
theorem t116060_ok : checkTreeNode 11 72 11 [1,8,10,2,0,6,5,0,3,4] [] [] t116060 = true := by
  dsimp only [t116060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153807_ok]
  decide +kernel
def t116059 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t116059_ok : checkTreeNode 11 72 11 [1,8,0,2,0,6,5,0,3,4] [10] [] t116059 = true := by
  decide +kernel
def t116058 : CertTree := (.conflictDup 4 6 7 10)
theorem t116058_ok : checkTreeNode 11 72 11 [1,0,0,2,6,10,5,9,3,4] [] [] t116058 = true := by
  decide +kernel
def t116057 : CertTree := (.conflictDup 2 4 7 9)
theorem t116057_ok : checkTreeNode 11 72 11 [1,0,10,2,6,0,5,9,3,4] [] [] t116057 = true := by
  decide +kernel
def t116056 : CertTree := (.advance 0 2 t153806)
theorem t116056_ok : checkTreeNode 11 72 11 [1,10,0,2,6,0,5,9,3,4] [] [] t116056 = true := by
  dsimp only [t116056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153806_ok]
  decide +kernel
def t116055 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t116055_ok : checkTreeNode 11 72 11 [1,0,0,2,6,0,5,9,3,4] [10] [] t116055 = true := by
  decide +kernel
def t116054 : CertTree := (.conflictDup 3 6 7 10)
theorem t116054_ok : checkTreeNode 11 72 11 [1,0,0,2,6,9,5,10,3,4] [] [] t116054 = true := by
  decide +kernel
def t116053 : CertTree := (.branch false t153803 [(1,t153804),(7,t153805)])
theorem t116053_ok : checkTreeNode 11 72 11 [1,0,10,2,6,9,5,0,3,4] [] [] t116053 = true := by
  dsimp only [t116053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153803_ok,t153804_ok,t153805_ok]
  decide +kernel
def t116052 : CertTree := (.advance 0 2 t153802)
theorem t116052_ok : checkTreeNode 11 72 11 [1,10,0,2,6,9,5,0,3,4] [] [] t116052 = true := by
  dsimp only [t116052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153802_ok]
  decide +kernel
def t116051 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t116051_ok : checkTreeNode 11 72 11 [1,0,0,2,6,9,5,0,3,4] [10] [] t116051 = true := by
  decide +kernel
def t116050 : CertTree := (.conflictDup 2 5 7 10)
theorem t116050_ok : checkTreeNode 11 72 11 [1,0,9,2,6,0,5,10,3,4] [] [] t116050 = true := by
  decide +kernel
def t116049 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t116049_ok : checkTreeNode 11 72 11 [1,0,9,2,6,10,5,0,3,4] [] [] t116049 = true := by
  decide +kernel
def t116048 : CertTree := (.conflictDup 0 2 2 4)
theorem t116048_ok : checkTreeNode 11 72 11 [1,10,9,2,6,0,5,0,3,4] [] [] t116048 = true := by
  decide +kernel
def t116047 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t116047_ok : checkTreeNode 11 72 11 [1,0,9,2,6,0,5,0,3,4] [10] [] t116047 = true := by
  decide +kernel
def t116046 : CertTree := (.branch false t153798 [(2,t153799),(5,t153800),(7,t153801)])
theorem t116046_ok : checkTreeNode 11 72 11 [1,9,0,2,6,0,5,0,3,4] [] [] t116046 = true := by
  dsimp only [t116046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153798_ok,t153799_ok,t153800_ok,t153801_ok]
  decide +kernel
def t116045 : CertTree := (.branch false t153795 [(1,t153796),(4,t153797)])
theorem t116045_ok : checkTreeNode 11 72 11 [1,0,6,2,0,10,5,9,3,4] [] [] t116045 = true := by
  dsimp only [t116045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153795_ok,t153796_ok,t153797_ok]
  decide +kernel
def t116044 : CertTree := (.conflictDup 3 5 7 9)
theorem t116044_ok : checkTreeNode 11 72 11 [1,0,6,2,10,0,5,9,3,4] [] [] t116044 = true := by
  decide +kernel
def t116043 : CertTree := (.conflictDup 1 3 7 10)
theorem t116043_ok : checkTreeNode 11 72 11 [1,10,6,2,0,0,5,9,3,4] [] [] t116043 = true := by
  decide +kernel
def t116042 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t116042_ok : checkTreeNode 11 72 11 [1,0,6,2,0,0,5,9,3,4] [10] [] t116042 = true := by
  decide +kernel
def t116041 : CertTree := (.branch false t153792 [(1,t153793),(4,t153794)])
theorem t116041_ok : checkTreeNode 11 72 11 [1,0,6,2,0,9,5,10,3,4] [] [] t116041 = true := by
  dsimp only [t116041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153792_ok,t153793_ok,t153794_ok]
  decide +kernel
def t116040 : CertTree := (.branch false t153789 [(1,t153790),(7,t153791)])
theorem t116040_ok : checkTreeNode 11 72 11 [1,0,6,2,10,9,5,0,3,4] [] [] t116040 = true := by
  dsimp only [t116040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153789_ok,t153790_ok,t153791_ok]
  decide +kernel
def t116039 : CertTree := (.advance 0 2 t153788)
theorem t116039_ok : checkTreeNode 11 72 11 [1,10,6,2,0,9,5,0,3,4] [] [] t116039 = true := by
  dsimp only [t116039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153788_ok]
  decide +kernel
def t116038 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116038_ok : checkTreeNode 11 72 11 [1,0,6,2,0,9,5,0,3,4] [10] [] t116038 = true := by
  decide +kernel
def t116037 : CertTree := (.conflictDup 2 5 7 10)
theorem t116037_ok : checkTreeNode 11 72 11 [1,0,6,2,9,0,5,10,3,4] [] [] t116037 = true := by
  decide +kernel
def t116036 : CertTree := (.dual 8 [(1,p 0x2a520e2506162882)] [])
theorem t116036_ok : checkTreeNode 11 72 11 [1,0,6,2,9,10,5,0,3,4] [] [] t116036 = true := by
  decide +kernel
def t116035 : CertTree := (.conflictDup 0 2 3 5)
theorem t116035_ok : checkTreeNode 11 72 11 [1,10,6,2,9,0,5,0,3,4] [] [] t116035 = true := by
  decide +kernel
def t116034 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t116034_ok : checkTreeNode 11 72 11 [1,0,6,2,9,0,5,0,3,4] [10] [] t116034 = true := by
  decide +kernel
def t116033 : CertTree := (.branch false t153784 [(4,t153785),(5,t153786),(7,t153787)])
theorem t116033_ok : checkTreeNode 11 72 11 [1,9,6,2,0,0,5,0,3,4] [] [] t116033 = true := by
  dsimp only [t116033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153784_ok,t153785_ok,t153786_ok,t153787_ok]
  decide +kernel
def t116032 : CertTree := (.branch false t153780 [(1,t153781),(4,t153782),(6,t153783)])
theorem t116032_ok : checkTreeNode 11 72 11 [1,0,8,2,0,5,0,6,3,4] [] [] t116032 = true := by
  dsimp only [t116032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153780_ok,t153781_ok,t153782_ok,t153783_ok]
  decide +kernel
def t116031 : CertTree := (.advance 5 7 t153779)
theorem t116031_ok : checkTreeNode 11 72 11 [1,8,0,2,0,5,6,10,3,4] [] [] t116031 = true := by
  dsimp only [t116031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153779_ok]
  decide +kernel
def t116030 : CertTree := (.advance 5 7 t153778)
theorem t116030_ok : checkTreeNode 11 72 11 [1,8,0,2,10,5,6,0,3,4] [] [] t116030 = true := by
  dsimp only [t116030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153778_ok]
  decide +kernel
def t116029 : CertTree := (.advance 5 7 t153777)
theorem t116029_ok : checkTreeNode 11 72 11 [1,8,10,2,0,5,6,0,3,4] [] [] t116029 = true := by
  dsimp only [t116029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153777_ok]
  decide +kernel
def t116028 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t116028_ok : checkTreeNode 11 72 11 [1,8,0,2,0,5,6,0,3,4] [10] [] t116028 = true := by
  decide +kernel
def t116027 : CertTree := (.conflictDup 3 6 7 9)
theorem t116027_ok : checkTreeNode 11 72 11 [1,0,0,2,6,5,9,10,3,4] [] [] t116027 = true := by
  decide +kernel
def t116026 : CertTree := (.dual 9998 [(714,p 0xa94838a418520a25041a2882),(3572,p 0x1084)] [])
theorem t116026_ok : checkTreeNode 11 72 11 [1,0,10,2,6,5,9,0,3,4] [] [] t116026 = true := by
  decide +kernel
def t116025 : CertTree := (.conflictDup 0 2 4 6)
theorem t116025_ok : checkTreeNode 11 72 11 [1,10,0,2,6,5,9,0,3,4] [] [] t116025 = true := by
  decide +kernel
def t116024 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t116024_ok : checkTreeNode 11 72 11 [1,0,0,2,6,5,9,0,3,4] [10] [] t116024 = true := by
  decide +kernel
def t116023 : CertTree := (.advance 4 6 t153776)
theorem t116023_ok : checkTreeNode 11 72 11 [1,9,0,2,6,5,0,0,3,4] [] [] t116023 = true := by
  dsimp only [t116023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153776_ok]
  decide +kernel
def t116022 : CertTree := (.branch false t153773 [(1,t153774),(4,t153775)])
theorem t116022_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,10,9,3,4] [] [] t116022 = true := by
  dsimp only [t116022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153773_ok,t153774_ok,t153775_ok]
  decide +kernel
def t116021 : CertTree := (.conflictDup 3 5 7 9)
theorem t116021_ok : checkTreeNode 11 72 11 [1,0,6,2,10,5,0,9,3,4] [] [] t116021 = true := by
  decide +kernel
def t116020 : CertTree := (.conflictDup 1 3 7 10)
theorem t116020_ok : checkTreeNode 11 72 11 [1,10,6,2,0,5,0,9,3,4] [] [] t116020 = true := by
  decide +kernel
def t116019 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t116019_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,0,9,3,4] [10] [] t116019 = true := by
  decide +kernel
def t116018 : CertTree := (.branch false t153770 [(1,t153771),(4,t153772)])
theorem t116018_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,9,10,3,4] [] [] t116018 = true := by
  dsimp only [t116018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153770_ok,t153771_ok,t153772_ok]
  decide +kernel
def t116017 : CertTree := (.branch false t153767 [(1,t153768),(7,t153769)])
theorem t116017_ok : checkTreeNode 11 72 11 [1,0,6,2,10,5,9,0,3,4] [] [] t116017 = true := by
  dsimp only [t116017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153767_ok,t153768_ok,t153769_ok]
  decide +kernel
def t116016 : CertTree := (.advance 0 2 t153766)
theorem t116016_ok : checkTreeNode 11 72 11 [1,10,6,2,0,5,9,0,3,4] [] [] t116016 = true := by
  dsimp only [t116016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153766_ok]
  decide +kernel
def t116015 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116015_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,9,0,3,4] [10] [] t116015 = true := by
  decide +kernel
def t116014 : CertTree := (.conflictDup 2 5 7 10)
theorem t116014_ok : checkTreeNode 11 72 11 [1,0,6,2,9,5,0,10,3,4] [] [] t116014 = true := by
  decide +kernel
def t116013 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t116013_ok : checkTreeNode 11 72 11 [1,0,6,2,9,5,10,0,3,4] [] [] t116013 = true := by
  decide +kernel
def t116012 : CertTree := (.conflictDup 1 3 3 6)
theorem t116012_ok : checkTreeNode 11 72 11 [1,10,6,2,9,5,0,0,3,4] [] [] t116012 = true := by
  decide +kernel
def t116011 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t116011_ok : checkTreeNode 11 72 11 [1,0,6,2,9,5,0,0,3,4] [10] [] t116011 = true := by
  decide +kernel
def t116010 : CertTree := (.branch false t153762 [(4,t153763),(6,t153764),(7,t153765)])
theorem t116010_ok : checkTreeNode 11 72 11 [1,9,6,2,0,5,0,0,3,4] [] [] t116010 = true := by
  dsimp only [t116010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153762_ok,t153763_ok,t153764_ok,t153765_ok]
  decide +kernel
def t77578 : CertTree := (.dual 8 [(1,p 0x3462904922082),(1,p 0x34629048a1082)] [])
theorem t77578_ok : checkTreeNode 11 72 10 [1,0,0,2,0,6,9,5,3,4] [] [] t77578 = true := by
  decide +kernel
def t77577 : CertTree := (.branch false t116068 [(1,t116069),(2,t116070),(6,t116071)])
theorem t77577_ok : checkTreeNode 11 72 10 [1,0,0,2,9,6,0,5,3,4] [] [] t77577 = true := by
  dsimp only [t77577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116068_ok,t116069_ok,t116070_ok,t116071_ok]
  decide +kernel
def t77576 : CertTree := (.branch false t116064 [(1,t116065),(4,t116066),(6,t116067)])
theorem t77576_ok : checkTreeNode 11 72 10 [1,0,9,2,0,6,0,5,3,4] [] [] t77576 = true := by
  dsimp only [t77576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116064_ok,t116065_ok,t116066_ok,t116067_ok]
  decide +kernel
def t77575 : CertTree := (.advance 0 2 t116063)
theorem t77575_ok : checkTreeNode 11 72 10 [1,9,0,2,0,6,0,5,3,4] [] [] t77575 = true := by
  dsimp only [t77575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116063_ok]
  decide +kernel
def t77574 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t77574_ok : checkTreeNode 11 72 10 [1,0,0,2,0,6,0,5,3,4] [9] [] t77574 = true := by
  decide +kernel
def t77573 : CertTree := (.conflictDup 3 6 7 10)
theorem t77573_ok : checkTreeNode 11 72 10 [1,0,0,2,8,6,5,9,3,4] [] [] t77573 = true := by
  decide +kernel
def t77572 : CertTree := (.conflictDup 2 4 5 7)
theorem t77572_ok : checkTreeNode 11 72 10 [1,0,9,2,8,6,5,0,3,4] [] [] t77572 = true := by
  decide +kernel
def t77571 : CertTree := (.conflictDup 0 2 3 5)
theorem t77571_ok : checkTreeNode 11 72 10 [1,9,0,2,8,6,5,0,3,4] [] [] t77571 = true := by
  decide +kernel
def t77570 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t77570_ok : checkTreeNode 11 72 10 [1,0,0,2,8,6,5,0,3,4] [9] [] t77570 = true := by
  decide +kernel
def t77569 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t77569_ok : checkTreeNode 11 72 10 [1,0,8,2,0,6,5,9,3,4] [] [] t77569 = true := by
  decide +kernel
def t77568 : CertTree := (.conflictDup 3 5 5 7)
theorem t77568_ok : checkTreeNode 11 72 10 [1,0,8,2,9,6,5,0,3,4] [] [] t77568 = true := by
  decide +kernel
def t77567 : CertTree := (.conflictDup 0 2 2 4)
theorem t77567_ok : checkTreeNode 11 72 10 [1,9,8,2,0,6,5,0,3,4] [] [] t77567 = true := by
  decide +kernel
def t77566 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77566_ok : checkTreeNode 11 72 10 [1,0,8,2,0,6,5,0,3,4] [9] [] t77566 = true := by
  decide +kernel
def t77565 : CertTree := (.branch false t116059 [(2,t116060),(4,t116061),(7,t116062)])
theorem t77565_ok : checkTreeNode 11 72 10 [1,8,0,2,0,6,5,0,3,4] [] [] t77565 = true := by
  dsimp only [t77565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116059_ok,t116060_ok,t116061_ok,t116062_ok]
  decide +kernel
def t77564 : CertTree := (.branch false t116055 [(1,t116056),(2,t116057),(5,t116058)])
theorem t77564_ok : checkTreeNode 11 72 10 [1,0,0,2,6,0,5,9,3,4] [] [] t77564 = true := by
  dsimp only [t77564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116055_ok,t116056_ok,t116057_ok,t116058_ok]
  decide +kernel
def t77563 : CertTree := (.branch false t116051 [(1,t116052),(2,t116053),(7,t116054)])
theorem t77563_ok : checkTreeNode 11 72 10 [1,0,0,2,6,9,5,0,3,4] [] [] t77563 = true := by
  dsimp only [t77563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116051_ok,t116052_ok,t116053_ok,t116054_ok]
  decide +kernel
def t77562 : CertTree := (.branch false t116047 [(1,t116048),(5,t116049),(7,t116050)])
theorem t77562_ok : checkTreeNode 11 72 10 [1,0,9,2,6,0,5,0,3,4] [] [] t77562 = true := by
  dsimp only [t77562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116047_ok,t116048_ok,t116049_ok,t116050_ok]
  decide +kernel
def t77561 : CertTree := (.advance 0 2 t116046)
theorem t77561_ok : checkTreeNode 11 72 10 [1,9,0,2,6,0,5,0,3,4] [] [] t77561 = true := by
  dsimp only [t77561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116046_ok]
  decide +kernel
def t77560 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t77560_ok : checkTreeNode 11 72 10 [1,0,0,2,6,0,5,0,3,4] [9] [] t77560 = true := by
  decide +kernel
def t77559 : CertTree := (.branch false t116042 [(1,t116043),(4,t116044),(5,t116045)])
theorem t77559_ok : checkTreeNode 11 72 10 [1,0,6,2,0,0,5,9,3,4] [] [] t77559 = true := by
  dsimp only [t77559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116042_ok,t116043_ok,t116044_ok,t116045_ok]
  decide +kernel
def t77558 : CertTree := (.branch false t116038 [(1,t116039),(4,t116040),(7,t116041)])
theorem t77558_ok : checkTreeNode 11 72 10 [1,0,6,2,0,9,5,0,3,4] [] [] t77558 = true := by
  dsimp only [t77558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116038_ok,t116039_ok,t116040_ok,t116041_ok]
  decide +kernel
def t77557 : CertTree := (.branch false t116034 [(1,t116035),(5,t116036),(7,t116037)])
theorem t77557_ok : checkTreeNode 11 72 10 [1,0,6,2,9,0,5,0,3,4] [] [] t77557 = true := by
  dsimp only [t77557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116034_ok,t116035_ok,t116036_ok,t116037_ok]
  decide +kernel
def t77556 : CertTree := (.advance 0 2 t116033)
theorem t77556_ok : checkTreeNode 11 72 10 [1,9,6,2,0,0,5,0,3,4] [] [] t77556 = true := by
  dsimp only [t77556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116033_ok]
  decide +kernel
def t77555 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t77555_ok : checkTreeNode 11 72 10 [1,0,6,2,0,0,5,0,3,4] [9] [] t77555 = true := by
  decide +kernel
def t77554 : CertTree := (.advance 2 4 t116032)
theorem t77554_ok : checkTreeNode 11 72 10 [1,0,8,2,0,5,0,6,3,4] [] [] t77554 = true := by
  dsimp only [t77554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116032_ok]
  decide +kernel
def t77553 : CertTree := (.conflictDup 3 6 6 8)
theorem t77553_ok : checkTreeNode 11 72 10 [1,0,0,2,8,5,6,9,3,4] [] [] t77553 = true := by
  decide +kernel
def t77552 : CertTree := (.conflictDup 2 4 5 7)
theorem t77552_ok : checkTreeNode 11 72 10 [1,0,9,2,8,5,6,0,3,4] [] [] t77552 = true := by
  decide +kernel
def t77551 : CertTree := (.conflictDup 0 2 3 5)
theorem t77551_ok : checkTreeNode 11 72 10 [1,9,0,2,8,5,6,0,3,4] [] [] t77551 = true := by
  decide +kernel
def t77550 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t77550_ok : checkTreeNode 11 72 10 [1,0,0,2,8,5,6,0,3,4] [9] [] t77550 = true := by
  decide +kernel
def t77549 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t77549_ok : checkTreeNode 11 72 10 [1,0,8,2,0,5,6,9,3,4] [] [] t77549 = true := by
  decide +kernel
def t77548 : CertTree := (.conflictDup 3 5 5 7)
theorem t77548_ok : checkTreeNode 11 72 10 [1,0,8,2,9,5,6,0,3,4] [] [] t77548 = true := by
  decide +kernel
def t77547 : CertTree := (.conflictDup 0 2 2 4)
theorem t77547_ok : checkTreeNode 11 72 10 [1,9,8,2,0,5,6,0,3,4] [] [] t77547 = true := by
  decide +kernel
def t77546 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77546_ok : checkTreeNode 11 72 10 [1,0,8,2,0,5,6,0,3,4] [9] [] t77546 = true := by
  decide +kernel
def t77545 : CertTree := (.branch false t116028 [(2,t116029),(4,t116030),(7,t116031)])
theorem t77545_ok : checkTreeNode 11 72 10 [1,8,0,2,0,5,6,0,3,4] [] [] t77545 = true := by
  dsimp only [t77545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116028_ok,t116029_ok,t116030_ok,t116031_ok]
  decide +kernel
def t77544 : CertTree := (.dual 10001 [(1667,p 0x4c739848a1082),(3333,p 0x739c48a1082)] [])
theorem t77544_ok : checkTreeNode 11 72 10 [1,0,0,2,6,5,0,9,3,4] [] [] t77544 = true := by
  decide +kernel
def t77543 : CertTree := (.branch false t116024 [(1,t116025),(2,t116026),(7,t116027)])
theorem t77543_ok : checkTreeNode 11 72 10 [1,0,0,2,6,5,9,0,3,4] [] [] t77543 = true := by
  dsimp only [t77543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116024_ok,t116025_ok,t116026_ok,t116027_ok]
  decide +kernel
def t77542 : CertTree := (.conflictDup 2 4 4 6)
theorem t77542_ok : checkTreeNode 11 72 10 [1,0,9,2,6,5,0,0,3,4] [] [] t77542 = true := by
  decide +kernel
def t77541 : CertTree := (.advance 0 2 t116023)
theorem t77541_ok : checkTreeNode 11 72 10 [1,9,0,2,6,5,0,0,3,4] [] [] t77541 = true := by
  dsimp only [t77541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116023_ok]
  decide +kernel
def t77540 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t77540_ok : checkTreeNode 11 72 10 [1,0,0,2,6,5,0,0,3,4] [9] [] t77540 = true := by
  decide +kernel
def t77539 : CertTree := (.branch false t116019 [(1,t116020),(4,t116021),(6,t116022)])
theorem t77539_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,0,9,3,4] [] [] t77539 = true := by
  dsimp only [t77539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116019_ok,t116020_ok,t116021_ok,t116022_ok]
  decide +kernel
def t77538 : CertTree := (.branch false t116015 [(1,t116016),(4,t116017),(7,t116018)])
theorem t77538_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,9,0,3,4] [] [] t77538 = true := by
  dsimp only [t77538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116015_ok,t116016_ok,t116017_ok,t116018_ok]
  decide +kernel
def t77537 : CertTree := (.branch false t116011 [(1,t116012),(6,t116013),(7,t116014)])
theorem t77537_ok : checkTreeNode 11 72 10 [1,0,6,2,9,5,0,0,3,4] [] [] t77537 = true := by
  dsimp only [t77537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116011_ok,t116012_ok,t116013_ok,t116014_ok]
  decide +kernel
def t77536 : CertTree := (.advance 0 2 t116010)
theorem t77536_ok : checkTreeNode 11 72 10 [1,9,6,2,0,5,0,0,3,4] [] [] t77536 = true := by
  dsimp only [t77536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116010_ok]
  decide +kernel
def t77535 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77535_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,0,0,3,4] [9] [] t77535 = true := by
  decide +kernel
def t44411 : CertTree := (.branch false t77574 [(1,t77575),(2,t77576),(4,t77577),(6,t77578)])
theorem t44411_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,0,5,3,4] [] [] t44411 = true := by
  dsimp only [t44411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77574_ok,t77575_ok,t77576_ok,t77577_ok,t77578_ok]
  decide +kernel
def t44410 : CertTree := (.conflictDup 5 7 7 9)
theorem t44410_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,5,8,3,4] [] [] t44410 = true := by
  decide +kernel
def t44409 : CertTree := (.branch false t77570 [(1,t77571),(2,t77572),(7,t77573)])
theorem t44409_ok : checkTreeNode 11 72 9 [1,0,0,2,8,6,5,0,3,4] [] [] t44409 = true := by
  dsimp only [t44409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77570_ok,t77571_ok,t77572_ok,t77573_ok]
  decide +kernel
def t44408 : CertTree := (.branch false t77566 [(1,t77567),(4,t77568),(7,t77569)])
theorem t44408_ok : checkTreeNode 11 72 9 [1,0,8,2,0,6,5,0,3,4] [] [] t44408 = true := by
  dsimp only [t44408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77566_ok,t77567_ok,t77568_ok,t77569_ok]
  decide +kernel
def t44407 : CertTree := (.advance 0 2 t77565)
theorem t44407_ok : checkTreeNode 11 72 9 [1,8,0,2,0,6,5,0,3,4] [] [] t44407 = true := by
  dsimp only [t44407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77565_ok]
  decide +kernel
def t44406 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t44406_ok : checkTreeNode 11 72 9 [1,0,0,2,0,6,5,0,3,4] [8] [] t44406 = true := by
  decide +kernel
def t44405 : CertTree := (.branch false t77560 [(1,t77561),(2,t77562),(5,t77563),(7,t77564)])
theorem t44405_ok : checkTreeNode 11 72 9 [1,0,0,2,6,0,5,0,3,4] [] [] t44405 = true := by
  dsimp only [t44405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77560_ok,t77561_ok,t77562_ok,t77563_ok,t77564_ok]
  decide +kernel
def t44404 : CertTree := (.branch false t77555 [(1,t77556),(4,t77557),(5,t77558),(7,t77559)])
theorem t44404_ok : checkTreeNode 11 72 9 [1,0,6,2,0,0,5,0,3,4] [] [] t44404 = true := by
  dsimp only [t44404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77555_ok,t77556_ok,t77557_ok,t77558_ok,t77559_ok]
  decide +kernel
def t44403 : CertTree := (.conflictDup 5 7 7 10)
theorem t44403_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,8,6,3,4] [] [] t44403 = true := by
  decide +kernel
def t44402 : CertTree := (.conflictDup 4 6 7 10)
theorem t44402_ok : checkTreeNode 11 72 9 [1,0,0,2,8,5,0,6,3,4] [] [] t44402 = true := by
  decide +kernel
def t44401 : CertTree := (.advance 7 9 t77554)
theorem t44401_ok : checkTreeNode 11 72 9 [1,0,8,2,0,5,0,6,3,4] [] [] t44401 = true := by
  dsimp only [t44401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77554_ok]
  decide +kernel
def t44400 : CertTree := (.conflictDup 0 2 7 9)
theorem t44400_ok : checkTreeNode 11 72 9 [1,8,0,2,0,5,0,6,3,4] [] [] t44400 = true := by
  decide +kernel
def t44399 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t44399_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,0,6,3,4] [8] [] t44399 = true := by
  decide +kernel
def t44398 : CertTree := (.conflictDup 5 7 7 9)
theorem t44398_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,6,8,3,4] [] [] t44398 = true := by
  decide +kernel
def t44397 : CertTree := (.branch false t77550 [(1,t77551),(2,t77552),(7,t77553)])
theorem t44397_ok : checkTreeNode 11 72 9 [1,0,0,2,8,5,6,0,3,4] [] [] t44397 = true := by
  dsimp only [t44397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77550_ok,t77551_ok,t77552_ok,t77553_ok]
  decide +kernel
def t44396 : CertTree := (.branch false t77546 [(1,t77547),(4,t77548),(7,t77549)])
theorem t44396_ok : checkTreeNode 11 72 9 [1,0,8,2,0,5,6,0,3,4] [] [] t44396 = true := by
  dsimp only [t44396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77546_ok,t77547_ok,t77548_ok,t77549_ok]
  decide +kernel
def t44395 : CertTree := (.advance 0 2 t77545)
theorem t44395_ok : checkTreeNode 11 72 9 [1,8,0,2,0,5,6,0,3,4] [] [] t44395 = true := by
  dsimp only [t44395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77545_ok]
  decide +kernel
def t44394 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t44394_ok : checkTreeNode 11 72 9 [1,0,0,2,0,5,6,0,3,4] [8] [] t44394 = true := by
  decide +kernel
def t44393 : CertTree := (.branch false t77540 [(1,t77541),(2,t77542),(6,t77543),(7,t77544)])
theorem t44393_ok : checkTreeNode 11 72 9 [1,0,0,2,6,5,0,0,3,4] [] [] t44393 = true := by
  dsimp only [t44393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77540_ok,t77541_ok,t77542_ok,t77543_ok,t77544_ok]
  decide +kernel
def t44392 : CertTree := (.branch false t77535 [(1,t77536),(4,t77537),(6,t77538),(7,t77539)])
theorem t44392_ok : checkTreeNode 11 72 9 [1,0,6,2,0,5,0,0,3,4] [] [] t44392 = true := by
  dsimp only [t44392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77535_ok,t77536_ok,t77537_ok,t77538_ok,t77539_ok]
  decide +kernel
def t21760 : CertTree := (.advance 7 9 t44411)
theorem t21760_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,0,5,3,4] [] [] t21760 = true := by
  dsimp only [t21760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44411_ok]
  decide +kernel
def t21759 : CertTree := (.branch false t44406 [(1,t44407),(2,t44408),(4,t44409),(7,t44410)])
theorem t21759_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,5,0,3,4] [] [] t21759 = true := by
  dsimp only [t21759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44406_ok,t44407_ok,t44408_ok,t44409_ok,t44410_ok]
  decide +kernel
def t21758 : CertTree := (.advance 3 5 t44405)
theorem t21758_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,5,0,3,4] [] [] t21758 = true := by
  dsimp only [t21758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44405_ok]
  decide +kernel
def t21757 : CertTree := (.advance 2 4 t44404)
theorem t21757_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,5,0,3,4] [] [] t21757 = true := by
  dsimp only [t21757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44404_ok]
  decide +kernel
def t21756 : CertTree := (.branch false t44399 [(1,t44400),(2,t44401),(4,t44402),(6,t44403)])
theorem t21756_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,0,6,3,4] [] [] t21756 = true := by
  dsimp only [t21756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44399_ok,t44400_ok,t44401_ok,t44402_ok,t44403_ok]
  decide +kernel
def t21755 : CertTree := (.branch false t44394 [(1,t44395),(2,t44396),(4,t44397),(7,t44398)])
theorem t21755_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,6,0,3,4] [] [] t21755 = true := by
  dsimp only [t21755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44394_ok,t44395_ok,t44396_ok,t44397_ok,t44398_ok]
  decide +kernel
def t21754 : CertTree := (.advance 3 5 t44393)
theorem t21754_ok : checkTreeNode 11 72 8 [1,0,0,2,6,5,0,0,3,4] [] [] t21754 = true := by
  dsimp only [t21754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44393_ok]
  decide +kernel
def t21753 : CertTree := (.advance 2 4 t44392)
theorem t21753_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,0,0,3,4] [] [] t21753 = true := by
  dsimp only [t21753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44392_ok]
  decide +kernel
def t8230 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8230_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,6,5,3,4] [] [] t8230 = true := by
  decide +kernel
def t8229 : CertTree := (.advance 8 10 t21760)
theorem t8229_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,0,5,3,4] [] [] t8229 = true := by
  dsimp only [t8229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21760_ok]
  decide +kernel
def t8228 : CertTree := (.conflictDup 3 5 7 9)
theorem t8228_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,0,5,3,4] [] [] t8228 = true := by
  decide +kernel
def t8227 : CertTree := (.conflictDup 2 4 7 9)
theorem t8227_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,0,5,3,4] [] [] t8227 = true := by
  decide +kernel
def t8226 : CertTree := (.conflictDup 0 2 8 10)
theorem t8226_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,0,5,3,4] [] [] t8226 = true := by
  decide +kernel
def t8225 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t8225_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,0,5,3,4] [6] [] t8225 = true := by
  decide +kernel
def t8224 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t8224_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,5,6,3,4] [] [] t8224 = true := by
  decide +kernel
def t8223 : CertTree := (.advance 8 10 t21759)
theorem t8223_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,5,0,3,4] [] [] t8223 = true := by
  dsimp only [t8223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21759_ok]
  decide +kernel
def t8222 : CertTree := (.advance 8 10 t21758)
theorem t8222_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,5,0,3,4] [] [] t8222 = true := by
  dsimp only [t8222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21758_ok]
  decide +kernel
def t8221 : CertTree := (.advance 8 10 t21757)
theorem t8221_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,5,0,3,4] [] [] t8221 = true := by
  dsimp only [t8221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21757_ok]
  decide +kernel
def t8220 : CertTree := (.conflictDup 0 2 8 10)
theorem t8220_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,5,0,3,4] [] [] t8220 = true := by
  decide +kernel
def t8219 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t8219_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,5,0,3,4] [6] [] t8219 = true := by
  decide +kernel
def t8218 : CertTree := (.advance 8 10 t21756)
theorem t8218_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,6,3,4] [] [] t8218 = true := by
  dsimp only [t8218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21756_ok]
  decide +kernel
def t8217 : CertTree := (.advance 8 10 t21755)
theorem t8217_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,6,0,3,4] [] [] t8217 = true := by
  dsimp only [t8217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21755_ok]
  decide +kernel
def t8216 : CertTree := (.advance 8 10 t21754)
theorem t8216_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,0,0,3,4] [] [] t8216 = true := by
  dsimp only [t8216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21754_ok]
  decide +kernel
def t8215 : CertTree := (.advance 8 10 t21753)
theorem t8215_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,0,0,3,4] [] [] t8215 = true := by
  dsimp only [t8215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21753_ok]
  decide +kernel
def t8214 : CertTree := (.conflictDup 0 2 8 10)
theorem t8214_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,0,0,3,4] [] [] t8214 = true := by
  decide +kernel
def t8213 : CertTree := (.dual 10001 [(159,p 0xaaa49cc3c72906962882),(1111,p 0xaaa41cc3c62905922082),(317,p 0x2a39ce34629048a1082),(476,p 0x39ce14a50a1082)] [])
theorem t8213_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,0,0,3,4] [6] [] t8213 = true := by
  decide +kernel
def t2441 : CertTree := (.dual 9999 [(1304,p 0x2aaaa41cc3c62905922082),(435,p 0xaa639ce34629048a1082),(435,p 0xa4a439ce14a50a1082)] [])
theorem t2441_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,0,0,0,3] [5] [] t2441 = true := by
  decide +kernel
def t2425 : CertTree := (.branch false t8225 [(1,t8226),(2,t8227),(4,t8228),(5,t8229),(6,t8230)])
theorem t2425_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,0,5,3,4] [] [] t2425 = true := by
  dsimp only [t2425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8225_ok,t8226_ok,t8227_ok,t8228_ok,t8229_ok,t8230_ok]
  decide +kernel
def t2424 : CertTree := (.branch false t8219 [(1,t8220),(2,t8221),(4,t8222),(5,t8223),(7,t8224)])
theorem t2424_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,5,0,3,4] [] [] t2424 = true := by
  dsimp only [t2424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8219_ok,t8220_ok,t8221_ok,t8222_ok,t8223_ok,t8224_ok]
  decide +kernel
def t2423 : CertTree := (.branch false t8213 [(1,t8214),(2,t8215),(4,t8216),(6,t8217),(7,t8218)])
theorem t2423_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,0,0,3,4] [] [] t2423 = true := by
  dsimp only [t2423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8213_ok,t8214_ok,t8215_ok,t8216_ok,t8217_ok,t8218_ok]
  decide +kernel
end Pure11L72
