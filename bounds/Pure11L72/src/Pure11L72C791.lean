import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223869 : CertTree := (.conflictDup 0 3 6 9)
theorem t223869_ok : checkTreeNode 11 72 15 [1,12,8,11,6,10,14,4,3,2] [] [] t223869 = true := by
  decide +kernel
def t223868 : CertTree := (.dual 1 [] [])
theorem t223868_ok : checkTreeNode 11 72 15 [1,12,8,11,6,10,0,4,3,2] [14] [] t223868 = true := by
  decide +kernel
def t223867 : CertTree := (.conflictDup 0 3 6 9)
theorem t223867_ok : checkTreeNode 11 72 15 [1,12,8,10,6,11,14,4,3,2] [] [] t223867 = true := by
  decide +kernel
def t223866 : CertTree := (.dual 1 [] [])
theorem t223866_ok : checkTreeNode 11 72 15 [1,12,8,10,6,11,0,4,3,2] [14] [] t223866 = true := by
  decide +kernel
def t223865 : CertTree := (.conflictDup 0 3 6 10)
theorem t223865_ok : checkTreeNode 11 72 15 [1,12,10,6,11,8,14,4,3,2] [] [] t223865 = true := by
  decide +kernel
def t223864 : CertTree := (.dual 8 [(1,p 0x2a51cc)] [])
theorem t223864_ok : checkTreeNode 11 72 15 [1,12,10,6,11,8,0,4,3,2] [14] [] t223864 = true := by
  decide +kernel
def t215319 : CertTree := (.conflictDup 0 4 5 10)
theorem t215319_ok : checkTreeNode 11 72 14 [1,13,10,8,6,11,12,4,3,2] [] [] t215319 = true := by
  decide +kernel
def t215318 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t215318_ok : checkTreeNode 11 72 14 [1,0,10,8,6,11,12,4,3,2] [13] [] t215318 = true := by
  decide +kernel
def t215317 : CertTree := (.branch false t223868 [(6,t223869)])
theorem t215317_ok : checkTreeNode 11 72 14 [1,12,8,11,6,10,0,4,3,2] [] [] t215317 = true := by
  dsimp only [t215317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223868_ok,t223869_ok]
  decide +kernel
def t215316 : CertTree := (.branch false t223866 [(6,t223867)])
theorem t215316_ok : checkTreeNode 11 72 14 [1,12,8,10,6,11,0,4,3,2] [] [] t215316 = true := by
  dsimp only [t215316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223866_ok,t223867_ok]
  decide +kernel
def t215315 : CertTree := (.branch false t223864 [(6,t223865)])
theorem t215315_ok : checkTreeNode 11 72 14 [1,12,10,6,11,8,0,4,3,2] [] [] t215315 = true := by
  dsimp only [t215315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223864_ok,t223865_ok]
  decide +kernel
def t215314 : CertTree := (.conflictDup 0 4 5 10)
theorem t215314_ok : checkTreeNode 11 72 14 [1,13,11,6,8,10,12,4,3,2] [] [] t215314 = true := by
  decide +kernel
def t215313 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t215313_ok : checkTreeNode 11 72 14 [1,0,11,6,8,10,12,4,3,2] [13] [] t215313 = true := by
  decide +kernel
def t197773 : CertTree := (.conflictDup 2 4 6 10)
theorem t197773_ok : checkTreeNode 11 72 13 [1,0,11,10,6,8,12,4,3,2] [] [] t197773 = true := by
  decide +kernel
def t197772 : CertTree := (.conflictDup 0 3 3 6)
theorem t197772_ok : checkTreeNode 11 72 13 [1,12,11,10,6,8,0,4,3,2] [] [] t197772 = true := by
  decide +kernel
def t197771 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197771_ok : checkTreeNode 11 72 13 [1,0,11,10,6,8,0,4,3,2] [12] [] t197771 = true := by
  decide +kernel
def t197770 : CertTree := (.conflictDup 3 5 6 9)
theorem t197770_ok : checkTreeNode 11 72 13 [1,0,10,12,6,8,11,4,3,2] [] [] t197770 = true := by
  decide +kernel
def t197769 : CertTree := (.conflictDup 0 3 5 8)
theorem t197769_ok : checkTreeNode 11 72 13 [1,12,10,0,6,8,11,4,3,2] [] [] t197769 = true := by
  decide +kernel
def t197768 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t197768_ok : checkTreeNode 11 72 13 [1,0,10,0,6,8,11,4,3,2] [12] [] t197768 = true := by
  decide +kernel
def t197767 : CertTree := (.conflictDup 2 4 6 10)
theorem t197767_ok : checkTreeNode 11 72 13 [1,0,10,11,6,8,12,4,3,2] [] [] t197767 = true := by
  decide +kernel
def t197766 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t197766_ok : checkTreeNode 11 72 13 [1,12,10,11,6,8,0,4,3,2] [] [] t197766 = true := by
  decide +kernel
def t197765 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197765_ok : checkTreeNode 11 72 13 [1,0,10,11,6,8,0,4,3,2] [12] [] t197765 = true := by
  decide +kernel
def t197764 : CertTree := (.conflictDup 2 4 6 9)
theorem t197764_ok : checkTreeNode 11 72 13 [1,0,11,8,6,10,12,4,3,2] [] [] t197764 = true := by
  decide +kernel
def t197763 : CertTree := (.conflictDup 0 3 3 6)
theorem t197763_ok : checkTreeNode 11 72 13 [1,12,11,8,6,10,0,4,3,2] [] [] t197763 = true := by
  decide +kernel
def t197762 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197762_ok : checkTreeNode 11 72 13 [1,0,11,8,6,10,0,4,3,2] [12] [] t197762 = true := by
  decide +kernel
def t197761 : CertTree := (.branch false t215318 [(1,t215319)])
theorem t197761_ok : checkTreeNode 11 72 13 [1,0,10,8,6,11,12,4,3,2] [] [] t197761 = true := by
  dsimp only [t197761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215318_ok,t215319_ok]
  decide +kernel
def t197760 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t197760_ok : checkTreeNode 11 72 13 [1,12,10,8,6,11,0,4,3,2] [] [] t197760 = true := by
  decide +kernel
def t197759 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197759_ok : checkTreeNode 11 72 13 [1,0,10,8,6,11,0,4,3,2] [12] [] t197759 = true := by
  decide +kernel
def t197758 : CertTree := (.conflictDup 2 4 6 10)
theorem t197758_ok : checkTreeNode 11 72 13 [1,0,8,12,6,10,11,4,3,2] [] [] t197758 = true := by
  decide +kernel
def t197757 : CertTree := (.conflictDup 1 3 6 10)
theorem t197757_ok : checkTreeNode 11 72 13 [1,12,8,0,6,10,11,4,3,2] [] [] t197757 = true := by
  decide +kernel
def t197756 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t197756_ok : checkTreeNode 11 72 13 [1,0,8,0,6,10,11,4,3,2] [12] [] t197756 = true := by
  decide +kernel
def t197755 : CertTree := (.conflictDup 2 4 6 9)
theorem t197755_ok : checkTreeNode 11 72 13 [1,0,8,11,6,10,12,4,3,2] [] [] t197755 = true := by
  decide +kernel
def t197754 : CertTree := (.advance 0 2 t215317)
theorem t197754_ok : checkTreeNode 11 72 13 [1,12,8,11,6,10,0,4,3,2] [] [] t197754 = true := by
  dsimp only [t197754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215317_ok]
  decide +kernel
def t197753 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197753_ok : checkTreeNode 11 72 13 [1,0,8,11,6,10,0,4,3,2] [12] [] t197753 = true := by
  decide +kernel
def t197752 : CertTree := (.conflictDup 3 5 6 8)
theorem t197752_ok : checkTreeNode 11 72 13 [1,0,8,10,6,11,12,4,3,2] [] [] t197752 = true := by
  decide +kernel
def t197751 : CertTree := (.advance 0 2 t215316)
theorem t197751_ok : checkTreeNode 11 72 13 [1,12,8,10,6,11,0,4,3,2] [] [] t197751 = true := by
  dsimp only [t197751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215316_ok]
  decide +kernel
def t197750 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t197750_ok : checkTreeNode 11 72 13 [1,0,8,10,6,11,0,4,3,2] [12] [] t197750 = true := by
  decide +kernel
def t197749 : CertTree := (.conflictDup 3 5 6 8)
theorem t197749_ok : checkTreeNode 11 72 13 [1,0,11,6,10,8,12,4,3,2] [] [] t197749 = true := by
  decide +kernel
def t197748 : CertTree := (.conflictDup 0 3 3 6)
theorem t197748_ok : checkTreeNode 11 72 13 [1,12,11,6,10,8,0,4,3,2] [] [] t197748 = true := by
  decide +kernel
def t197747 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197747_ok : checkTreeNode 11 72 13 [1,0,11,6,10,8,0,4,3,2] [12] [] t197747 = true := by
  decide +kernel
def t197746 : CertTree := (.conflictDup 4 6 6 10)
theorem t197746_ok : checkTreeNode 11 72 13 [1,0,10,6,12,8,11,4,3,2] [] [] t197746 = true := by
  decide +kernel
def t197745 : CertTree := (.conflictDup 1 4 5 10)
theorem t197745_ok : checkTreeNode 11 72 13 [1,12,10,6,0,8,11,4,3,2] [] [] t197745 = true := by
  decide +kernel
def t197744 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t197744_ok : checkTreeNode 11 72 13 [1,0,10,6,0,8,11,4,3,2] [12] [] t197744 = true := by
  decide +kernel
def t197743 : CertTree := (.conflictDup 4 6 6 9)
theorem t197743_ok : checkTreeNode 11 72 13 [1,0,10,6,11,8,12,4,3,2] [] [] t197743 = true := by
  decide +kernel
def t197742 : CertTree := (.advance 0 2 t215315)
theorem t197742_ok : checkTreeNode 11 72 13 [1,12,10,6,11,8,0,4,3,2] [] [] t197742 = true := by
  dsimp only [t197742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215315_ok]
  decide +kernel
def t197741 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197741_ok : checkTreeNode 11 72 13 [1,0,10,6,11,8,0,4,3,2] [12] [] t197741 = true := by
  decide +kernel
def t197740 : CertTree := (.branch false t215313 [(1,t215314)])
theorem t197740_ok : checkTreeNode 11 72 13 [1,0,11,6,8,10,12,4,3,2] [] [] t197740 = true := by
  dsimp only [t197740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215313_ok,t215314_ok]
  decide +kernel
def t197739 : CertTree := (.conflictDup 0 3 3 6)
theorem t197739_ok : checkTreeNode 11 72 13 [1,12,11,6,8,10,0,4,3,2] [] [] t197739 = true := by
  decide +kernel
def t197738 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197738_ok : checkTreeNode 11 72 13 [1,0,11,6,8,10,0,4,3,2] [12] [] t197738 = true := by
  decide +kernel
def t197737 : CertTree := (.conflictDup 4 6 6 9)
theorem t197737_ok : checkTreeNode 11 72 13 [1,0,10,6,8,11,12,4,3,2] [] [] t197737 = true := by
  decide +kernel
def t197736 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t197736_ok : checkTreeNode 11 72 13 [1,12,10,6,8,11,0,4,3,2] [] [] t197736 = true := by
  decide +kernel
def t197735 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197735_ok : checkTreeNode 11 72 13 [1,0,10,6,8,11,0,4,3,2] [12] [] t197735 = true := by
  decide +kernel
def t197734 : CertTree := (.conflictDup 3 5 6 9)
theorem t197734_ok : checkTreeNode 11 72 13 [1,0,8,6,12,10,11,4,3,2] [] [] t197734 = true := by
  decide +kernel
def t197733 : CertTree := (.conflictDup 1 3 6 10)
theorem t197733_ok : checkTreeNode 11 72 13 [1,12,8,6,0,10,11,4,3,2] [] [] t197733 = true := by
  decide +kernel
def t197732 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t197732_ok : checkTreeNode 11 72 13 [1,0,8,6,0,10,11,4,3,2] [12] [] t197732 = true := by
  decide +kernel
def t197731 : CertTree := (.conflictDup 4 6 6 10)
theorem t197731_ok : checkTreeNode 11 72 13 [1,0,8,6,11,10,12,4,3,2] [] [] t197731 = true := by
  decide +kernel
def t197730 : CertTree := (.conflictDup 0 3 4 6)
theorem t197730_ok : checkTreeNode 11 72 13 [1,12,8,6,11,10,0,4,3,2] [] [] t197730 = true := by
  decide +kernel
def t197729 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197729_ok : checkTreeNode 11 72 13 [1,0,8,6,11,10,0,4,3,2] [12] [] t197729 = true := by
  decide +kernel
def t197728 : CertTree := (.conflictDup 4 6 6 10)
theorem t197728_ok : checkTreeNode 11 72 13 [1,0,8,6,10,11,12,4,3,2] [] [] t197728 = true := by
  decide +kernel
def t197727 : CertTree := (.conflictDup 0 3 4 6)
theorem t197727_ok : checkTreeNode 11 72 13 [1,12,8,6,10,11,0,4,3,2] [] [] t197727 = true := by
  decide +kernel
def t197726 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t197726_ok : checkTreeNode 11 72 13 [1,0,8,6,10,11,0,4,3,2] [12] [] t197726 = true := by
  decide +kernel
def t169557 : CertTree := (.dual 2 [(1,p 0x38a1082)] [])
theorem t169557_ok : checkTreeNode 11 72 12 [1,0,0,10,6,8,11,4,3,2] [] [] t169557 = true := by
  decide +kernel
def t169556 : CertTree := (.branch false t197771 [(1,t197772),(6,t197773)])
theorem t169556_ok : checkTreeNode 11 72 12 [1,0,11,10,6,8,0,4,3,2] [] [] t169556 = true := by
  dsimp only [t169556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197771_ok,t197772_ok,t197773_ok]
  decide +kernel
def t169555 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t169555_ok : checkTreeNode 11 72 12 [1,11,0,10,6,8,0,4,3,2] [] [] t169555 = true := by
  decide +kernel
def t169554 : CertTree := (.dual 2 [(1,p 0x38a1082)] [])
theorem t169554_ok : checkTreeNode 11 72 12 [1,0,0,10,6,8,0,4,3,2] [11] [] t169554 = true := by
  decide +kernel
def t169553 : CertTree := (.branch false t197768 [(1,t197769),(3,t197770)])
theorem t169553_ok : checkTreeNode 11 72 12 [1,0,10,0,6,8,11,4,3,2] [] [] t169553 = true := by
  dsimp only [t169553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197768_ok,t197769_ok,t197770_ok]
  decide +kernel
def t169552 : CertTree := (.branch false t197765 [(1,t197766),(6,t197767)])
theorem t169552_ok : checkTreeNode 11 72 12 [1,0,10,11,6,8,0,4,3,2] [] [] t169552 = true := by
  dsimp only [t169552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197765_ok,t197766_ok,t197767_ok]
  decide +kernel
def t169551 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169551_ok : checkTreeNode 11 72 12 [1,11,10,0,6,8,0,4,3,2] [] [] t169551 = true := by
  decide +kernel
def t169550 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t169550_ok : checkTreeNode 11 72 12 [1,0,10,0,6,8,0,4,3,2] [11] [] t169550 = true := by
  decide +kernel
def t169549 : CertTree := (.dual 2 [(1,p 0x38a1082)] [])
theorem t169549_ok : checkTreeNode 11 72 12 [1,0,0,8,6,10,11,4,3,2] [] [] t169549 = true := by
  decide +kernel
def t169548 : CertTree := (.branch false t197762 [(1,t197763),(6,t197764)])
theorem t169548_ok : checkTreeNode 11 72 12 [1,0,11,8,6,10,0,4,3,2] [] [] t169548 = true := by
  dsimp only [t169548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197762_ok,t197763_ok,t197764_ok]
  decide +kernel
def t169547 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t169547_ok : checkTreeNode 11 72 12 [1,11,0,8,6,10,0,4,3,2] [] [] t169547 = true := by
  decide +kernel
def t169546 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t169546_ok : checkTreeNode 11 72 12 [1,0,0,8,6,10,0,4,3,2] [11] [] t169546 = true := by
  decide +kernel
def t169545 : CertTree := (.conflictDup 2 4 6 9)
theorem t169545_ok : checkTreeNode 11 72 12 [1,0,10,8,6,0,11,4,3,2] [] [] t169545 = true := by
  decide +kernel
def t169544 : CertTree := (.branch false t197759 [(1,t197760),(6,t197761)])
theorem t169544_ok : checkTreeNode 11 72 12 [1,0,10,8,6,11,0,4,3,2] [] [] t169544 = true := by
  dsimp only [t169544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197759_ok,t197760_ok,t197761_ok]
  decide +kernel
def t169543 : CertTree := (.dual 10000 [(3333,p 0x22318c),(3334,p 0x1e318c)] [])
theorem t169543_ok : checkTreeNode 11 72 12 [1,11,10,8,6,0,0,4,3,2] [] [] t169543 = true := by
  decide +kernel
def t169542 : CertTree := (.dual 2 [(1,p 0x18c60a1082)] [])
theorem t169542_ok : checkTreeNode 11 72 12 [1,0,10,8,6,0,0,4,3,2] [11] [] t169542 = true := by
  decide +kernel
def t169541 : CertTree := (.conflictDup 4 6 6 9)
theorem t169541_ok : checkTreeNode 11 72 12 [1,0,8,0,6,11,10,4,3,2] [] [] t169541 = true := by
  decide +kernel
def t169540 : CertTree := (.conflictDup 2 4 6 10)
theorem t169540_ok : checkTreeNode 11 72 12 [1,0,8,11,6,0,10,4,3,2] [] [] t169540 = true := by
  decide +kernel
def t169539 : CertTree := (.conflictDup 1 3 6 10)
theorem t169539_ok : checkTreeNode 11 72 12 [1,11,8,0,6,0,10,4,3,2] [] [] t169539 = true := by
  decide +kernel
def t169538 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t169538_ok : checkTreeNode 11 72 12 [1,0,8,0,6,0,10,4,3,2] [11] [] t169538 = true := by
  decide +kernel
def t169537 : CertTree := (.branch false t197756 [(1,t197757),(3,t197758)])
theorem t169537_ok : checkTreeNode 11 72 12 [1,0,8,0,6,10,11,4,3,2] [] [] t169537 = true := by
  dsimp only [t169537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197756_ok,t197757_ok,t197758_ok]
  decide +kernel
def t169536 : CertTree := (.branch false t197753 [(1,t197754),(6,t197755)])
theorem t169536_ok : checkTreeNode 11 72 12 [1,0,8,11,6,10,0,4,3,2] [] [] t169536 = true := by
  dsimp only [t169536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197753_ok,t197754_ok,t197755_ok]
  decide +kernel
def t169535 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169535_ok : checkTreeNode 11 72 12 [1,11,8,0,6,10,0,4,3,2] [] [] t169535 = true := by
  decide +kernel
def t169534 : CertTree := (.dual 16 [(1,p 0x1528e612728d1883122082),(5,p 0x39ce10840a1082)] [])
theorem t169534_ok : checkTreeNode 11 72 12 [1,0,8,0,6,10,0,4,3,2] [11] [] t169534 = true := by
  decide +kernel
def t169533 : CertTree := (.conflictDup 2 4 6 9)
theorem t169533_ok : checkTreeNode 11 72 12 [1,0,8,10,6,0,11,4,3,2] [] [] t169533 = true := by
  decide +kernel
def t169532 : CertTree := (.branch false t197750 [(1,t197751),(6,t197752)])
theorem t169532_ok : checkTreeNode 11 72 12 [1,0,8,10,6,11,0,4,3,2] [] [] t169532 = true := by
  dsimp only [t169532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197750_ok,t197751_ok,t197752_ok]
  decide +kernel
def t169531 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t169531_ok : checkTreeNode 11 72 12 [1,11,8,10,6,0,0,4,3,2] [] [] t169531 = true := by
  decide +kernel
def t169530 : CertTree := (.dual 10002 [(417,p 0x154c6314318818c3122082),(625,p 0x55118c50e1882),(833,p 0x4cd18c50e1882),(417,p 0x44d18c50e1882),(2083,p 0x318c)] [])
theorem t169530_ok : checkTreeNode 11 72 12 [1,0,8,10,6,0,0,4,3,2] [11] [] t169530 = true := by
  decide +kernel
def t169529 : CertTree := (.conflictDup 4 6 6 10)
theorem t169529_ok : checkTreeNode 11 72 12 [1,0,0,6,11,8,10,4,3,2] [] [] t169529 = true := by
  decide +kernel
def t169528 : CertTree := (.conflictDup 2 4 6 9)
theorem t169528_ok : checkTreeNode 11 72 12 [1,0,11,6,0,8,10,4,3,2] [] [] t169528 = true := by
  decide +kernel
def t169527 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t169527_ok : checkTreeNode 11 72 12 [1,11,0,6,0,8,10,4,3,2] [] [] t169527 = true := by
  decide +kernel
def t169526 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t169526_ok : checkTreeNode 11 72 12 [1,0,0,6,0,8,10,4,3,2] [11] [] t169526 = true := by
  decide +kernel
def t169525 : CertTree := (.conflictDup 4 6 6 9)
theorem t169525_ok : checkTreeNode 11 72 12 [1,0,0,6,10,8,11,4,3,2] [] [] t169525 = true := by
  decide +kernel
def t169524 : CertTree := (.branch false t197747 [(1,t197748),(6,t197749)])
theorem t169524_ok : checkTreeNode 11 72 12 [1,0,11,6,10,8,0,4,3,2] [] [] t169524 = true := by
  dsimp only [t169524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197747_ok,t197748_ok,t197749_ok]
  decide +kernel
def t169523 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t169523_ok : checkTreeNode 11 72 12 [1,11,0,6,10,8,0,4,3,2] [] [] t169523 = true := by
  decide +kernel
def t169522 : CertTree := (.dual 10004 [(78,p 0x1528e612728939069a2882),(310,p 0xa9273073945922082),(620,p 0x5493985922082),(310,p 0x5483985922082),(232,p 0x739c48a1082),(698,p 0xa1082)] [])
theorem t169522_ok : checkTreeNode 11 72 12 [1,0,0,6,10,8,0,4,3,2] [11] [] t169522 = true := by
  decide +kernel
def t169521 : CertTree := (.branch false t197744 [(1,t197745),(4,t197746)])
theorem t169521_ok : checkTreeNode 11 72 12 [1,0,10,6,0,8,11,4,3,2] [] [] t169521 = true := by
  dsimp only [t169521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197744_ok,t197745_ok,t197746_ok]
  decide +kernel
def t169520 : CertTree := (.branch false t197741 [(1,t197742),(6,t197743)])
theorem t169520_ok : checkTreeNode 11 72 12 [1,0,10,6,11,8,0,4,3,2] [] [] t169520 = true := by
  dsimp only [t169520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197741_ok,t197742_ok,t197743_ok]
  decide +kernel
def t169519 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t169519_ok : checkTreeNode 11 72 12 [1,11,10,6,0,8,0,4,3,2] [] [] t169519 = true := by
  decide +kernel
def t169518 : CertTree := (.dual 10004 [(78,p 0x1528e626494818a31a2882),(310,p 0x1524e61e314814a3122082),(620,p 0x1524e61a314814a3122082),(310,p 0x1520e61a314814a3122082),(232,p 0xe738d18a40a1082),(698,p 0xb14a40a1082)] [])
theorem t169518_ok : checkTreeNode 11 72 12 [1,0,10,6,0,8,0,4,3,2] [11] [] t169518 = true := by
  decide +kernel
def t169517 : CertTree := (.conflictDup 4 6 6 9)
theorem t169517_ok : checkTreeNode 11 72 12 [1,0,0,6,8,10,11,4,3,2] [] [] t169517 = true := by
  decide +kernel
def t169516 : CertTree := (.branch false t197738 [(1,t197739),(6,t197740)])
theorem t169516_ok : checkTreeNode 11 72 12 [1,0,11,6,8,10,0,4,3,2] [] [] t169516 = true := by
  dsimp only [t169516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197738_ok,t197739_ok,t197740_ok]
  decide +kernel
def t169515 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t169515_ok : checkTreeNode 11 72 12 [1,11,0,6,8,10,0,4,3,2] [] [] t169515 = true := by
  decide +kernel
def t169514 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t169514_ok : checkTreeNode 11 72 12 [1,0,0,6,8,10,0,4,3,2] [11] [] t169514 = true := by
  decide +kernel
def t169513 : CertTree := (.dual 2 [(1,p 0x18c60a1082)] [])
theorem t169513_ok : checkTreeNode 11 72 12 [1,0,10,6,8,0,11,4,3,2] [] [] t169513 = true := by
  decide +kernel
def t169512 : CertTree := (.branch false t197735 [(1,t197736),(6,t197737)])
theorem t169512_ok : checkTreeNode 11 72 12 [1,0,10,6,8,11,0,4,3,2] [] [] t169512 = true := by
  dsimp only [t169512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197735_ok,t197736_ok,t197737_ok]
  decide +kernel
def t169511 : CertTree := (.dual 10000 [(3333,p 0x22318c),(3334,p 0x1e318c)] [])
theorem t169511_ok : checkTreeNode 11 72 12 [1,11,10,6,8,0,0,4,3,2] [] [] t169511 = true := by
  decide +kernel
def t169510 : CertTree := (.dual 2 [(1,p 0x18c60a1082)] [])
theorem t169510_ok : checkTreeNode 11 72 12 [1,0,10,6,8,0,0,4,3,2] [11] [] t169510 = true := by
  decide +kernel
def t169509 : CertTree := (.branch false t197732 [(1,t197733),(4,t197734)])
theorem t169509_ok : checkTreeNode 11 72 12 [1,0,8,6,0,10,11,4,3,2] [] [] t169509 = true := by
  dsimp only [t169509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197732_ok,t197733_ok,t197734_ok]
  decide +kernel
def t169508 : CertTree := (.branch false t197729 [(1,t197730),(6,t197731)])
theorem t169508_ok : checkTreeNode 11 72 12 [1,0,8,6,11,10,0,4,3,2] [] [] t169508 = true := by
  dsimp only [t169508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197729_ok,t197730_ok,t197731_ok]
  decide +kernel
def t169507 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t169507_ok : checkTreeNode 11 72 12 [1,11,8,6,0,10,0,4,3,2] [] [] t169507 = true := by
  decide +kernel
def t169506 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t169506_ok : checkTreeNode 11 72 12 [1,0,8,6,0,10,0,4,3,2] [11] [] t169506 = true := by
  decide +kernel
def t169505 : CertTree := (.dual 2 [(1,p 0x18c60a1082)] [])
theorem t169505_ok : checkTreeNode 11 72 12 [1,0,8,6,10,0,11,4,3,2] [] [] t169505 = true := by
  decide +kernel
def t169504 : CertTree := (.branch false t197726 [(1,t197727),(6,t197728)])
theorem t169504_ok : checkTreeNode 11 72 12 [1,0,8,6,10,11,0,4,3,2] [] [] t169504 = true := by
  dsimp only [t169504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197726_ok,t197727_ok,t197728_ok]
  decide +kernel
def t169503 : CertTree := (.dual 10000 [(3333,p 0x22318c),(3334,p 0x1e318c)] [])
theorem t169503_ok : checkTreeNode 11 72 12 [1,11,8,6,10,0,0,4,3,2] [] [] t169503 = true := by
  decide +kernel
def t169502 : CertTree := (.dual 2 [(1,p 0x1ce70a1082)] [])
theorem t169502_ok : checkTreeNode 11 72 12 [1,0,8,6,10,0,0,4,3,2] [11] [] t169502 = true := by
  decide +kernel
def t132736 : CertTree := (.conflictDup 4 6 6 8)
theorem t132736_ok : checkTreeNode 11 72 11 [1,0,0,0,6,8,10,4,3,2] [] [] t132736 = true := by
  decide +kernel
def t132735 : CertTree := (.branch false t169554 [(1,t169555),(2,t169556),(6,t169557)])
theorem t132735_ok : checkTreeNode 11 72 11 [1,0,0,10,6,8,0,4,3,2] [] [] t132735 = true := by
  dsimp only [t132735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169554_ok,t169555_ok,t169556_ok,t169557_ok]
  decide +kernel
def t132734 : CertTree := (.branch false t169550 [(1,t169551),(3,t169552),(6,t169553)])
theorem t132734_ok : checkTreeNode 11 72 11 [1,0,10,0,6,8,0,4,3,2] [] [] t132734 = true := by
  dsimp only [t132734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169550_ok,t169551_ok,t169552_ok,t169553_ok]
  decide +kernel
def t132733 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t132733_ok : checkTreeNode 11 72 11 [1,10,0,0,6,8,0,4,3,2] [] [] t132733 = true := by
  decide +kernel
def t132732 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t132732_ok : checkTreeNode 11 72 11 [1,0,0,0,6,8,0,4,3,2] [10] [] t132732 = true := by
  decide +kernel
def t132731 : CertTree := (.conflictDup 3 5 6 8)
theorem t132731_ok : checkTreeNode 11 72 11 [1,0,0,8,6,0,10,4,3,2] [] [] t132731 = true := by
  decide +kernel
def t132730 : CertTree := (.branch false t169546 [(1,t169547),(2,t169548),(6,t169549)])
theorem t132730_ok : checkTreeNode 11 72 11 [1,0,0,8,6,10,0,4,3,2] [] [] t132730 = true := by
  dsimp only [t132730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169546_ok,t169547_ok,t169548_ok,t169549_ok]
  decide +kernel
def t132729 : CertTree := (.branch false t169542 [(1,t169543),(5,t169544),(6,t169545)])
theorem t132729_ok : checkTreeNode 11 72 11 [1,0,10,8,6,0,0,4,3,2] [] [] t132729 = true := by
  dsimp only [t132729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169542_ok,t169543_ok,t169544_ok,t169545_ok]
  decide +kernel
def t132728 : CertTree := (.dual 2 [(1,p 0x44631818c6),(1,p 0x631818c6)] [])
theorem t132728_ok : checkTreeNode 11 72 11 [1,10,0,8,6,0,0,4,3,2] [] [] t132728 = true := by
  decide +kernel
def t132727 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t132727_ok : checkTreeNode 11 72 11 [1,0,0,8,6,0,0,4,3,2] [10] [] t132727 = true := by
  decide +kernel
def t132726 : CertTree := (.branch false t169538 [(1,t169539),(3,t169540),(5,t169541)])
theorem t132726_ok : checkTreeNode 11 72 11 [1,0,8,0,6,0,10,4,3,2] [] [] t132726 = true := by
  dsimp only [t132726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169538_ok,t169539_ok,t169540_ok,t169541_ok]
  decide +kernel
def t132725 : CertTree := (.branch false t169534 [(1,t169535),(3,t169536),(6,t169537)])
theorem t132725_ok : checkTreeNode 11 72 11 [1,0,8,0,6,10,0,4,3,2] [] [] t132725 = true := by
  dsimp only [t132725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169534_ok,t169535_ok,t169536_ok,t169537_ok]
  decide +kernel
def t132724 : CertTree := (.branch false t169530 [(1,t169531),(5,t169532),(6,t169533)])
theorem t132724_ok : checkTreeNode 11 72 11 [1,0,8,10,6,0,0,4,3,2] [] [] t132724 = true := by
  dsimp only [t132724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169530_ok,t169531_ok,t169532_ok,t169533_ok]
  decide +kernel
def t132723 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t132723_ok : checkTreeNode 11 72 11 [1,10,8,0,6,0,0,4,3,2] [] [] t132723 = true := by
  decide +kernel
def t132722 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t132722_ok : checkTreeNode 11 72 11 [1,0,8,0,6,0,0,4,3,2] [10] [] t132722 = true := by
  decide +kernel
def t132721 : CertTree := (.branch false t169526 [(1,t169527),(2,t169528),(4,t169529)])
theorem t132721_ok : checkTreeNode 11 72 11 [1,0,0,6,0,8,10,4,3,2] [] [] t132721 = true := by
  dsimp only [t132721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169526_ok,t169527_ok,t169528_ok,t169529_ok]
  decide +kernel
def t132720 : CertTree := (.branch false t169522 [(1,t169523),(2,t169524),(6,t169525)])
theorem t132720_ok : checkTreeNode 11 72 11 [1,0,0,6,10,8,0,4,3,2] [] [] t132720 = true := by
  dsimp only [t132720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169522_ok,t169523_ok,t169524_ok,t169525_ok]
  decide +kernel
def t132719 : CertTree := (.branch false t169518 [(1,t169519),(4,t169520),(6,t169521)])
theorem t132719_ok : checkTreeNode 11 72 11 [1,0,10,6,0,8,0,4,3,2] [] [] t132719 = true := by
  dsimp only [t132719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169518_ok,t169519_ok,t169520_ok,t169521_ok]
  decide +kernel
def t132718 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t132718_ok : checkTreeNode 11 72 11 [1,10,0,6,0,8,0,4,3,2] [] [] t132718 = true := by
  decide +kernel
def t132717 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t132717_ok : checkTreeNode 11 72 11 [1,0,0,6,0,8,0,4,3,2] [10] [] t132717 = true := by
  decide +kernel
def t132716 : CertTree := (.conflictDup 3 5 6 8)
theorem t132716_ok : checkTreeNode 11 72 11 [1,0,0,6,8,0,10,4,3,2] [] [] t132716 = true := by
  decide +kernel
def t132715 : CertTree := (.branch false t169514 [(1,t169515),(2,t169516),(6,t169517)])
theorem t132715_ok : checkTreeNode 11 72 11 [1,0,0,6,8,10,0,4,3,2] [] [] t132715 = true := by
  dsimp only [t132715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169514_ok,t169515_ok,t169516_ok,t169517_ok]
  decide +kernel
def t132714 : CertTree := (.branch false t169510 [(1,t169511),(5,t169512),(6,t169513)])
theorem t132714_ok : checkTreeNode 11 72 11 [1,0,10,6,8,0,0,4,3,2] [] [] t132714 = true := by
  dsimp only [t132714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169510_ok,t169511_ok,t169512_ok,t169513_ok]
  decide +kernel
def t132713 : CertTree := (.dual 2 [(1,p 0x44631818c6),(1,p 0x631818c6)] [])
theorem t132713_ok : checkTreeNode 11 72 11 [1,10,0,6,8,0,0,4,3,2] [] [] t132713 = true := by
  decide +kernel
def t132712 : CertTree := (.dual 2 [(1,p 0x839c38a1082)] [])
theorem t132712_ok : checkTreeNode 11 72 11 [1,0,0,6,8,0,0,4,3,2] [10] [] t132712 = true := by
  decide +kernel
def t132711 : CertTree := (.conflictDup 2 4 6 8)
theorem t132711_ok : checkTreeNode 11 72 11 [1,0,8,6,0,0,10,4,3,2] [] [] t132711 = true := by
  decide +kernel
def t132710 : CertTree := (.branch false t169506 [(1,t169507),(4,t169508),(6,t169509)])
theorem t132710_ok : checkTreeNode 11 72 11 [1,0,8,6,0,10,0,4,3,2] [] [] t132710 = true := by
  dsimp only [t132710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169506_ok,t169507_ok,t169508_ok,t169509_ok]
  decide +kernel
def t132709 : CertTree := (.branch false t169502 [(1,t169503),(5,t169504),(6,t169505)])
theorem t132709_ok : checkTreeNode 11 72 11 [1,0,8,6,10,0,0,4,3,2] [] [] t132709 = true := by
  dsimp only [t132709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169502_ok,t169503_ok,t169504_ok,t169505_ok]
  decide +kernel
def t132708 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t132708_ok : checkTreeNode 11 72 11 [1,10,8,6,0,0,0,4,3,2] [] [] t132708 = true := by
  decide +kernel
def t132707 : CertTree := (.dual 2 [(1,p 0x1118c60a1082)] [])
theorem t132707_ok : checkTreeNode 11 72 11 [1,0,8,6,0,0,0,4,3,2] [10] [] t132707 = true := by
  decide +kernel
def t92963 : CertTree := (.branch false t132732 [(1,t132733),(2,t132734),(3,t132735),(6,t132736)])
theorem t92963_ok : checkTreeNode 11 72 10 [1,0,0,0,6,8,0,4,3,2] [] [] t92963 = true := by
  dsimp only [t92963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132732_ok,t132733_ok,t132734_ok,t132735_ok,t132736_ok]
  decide +kernel
def t92962 : CertTree := (.branch false t132727 [(1,t132728),(2,t132729),(5,t132730),(6,t132731)])
theorem t92962_ok : checkTreeNode 11 72 10 [1,0,0,8,6,0,0,4,3,2] [] [] t92962 = true := by
  dsimp only [t92962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132727_ok,t132728_ok,t132729_ok,t132730_ok,t132731_ok]
  decide +kernel
def t92961 : CertTree := (.branch false t132722 [(1,t132723),(3,t132724),(5,t132725),(6,t132726)])
theorem t92961_ok : checkTreeNode 11 72 10 [1,0,8,0,6,0,0,4,3,2] [] [] t92961 = true := by
  dsimp only [t92961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132722_ok,t132723_ok,t132724_ok,t132725_ok,t132726_ok]
  decide +kernel
def t92960 : CertTree := (.branch false t132717 [(1,t132718),(2,t132719),(4,t132720),(6,t132721)])
theorem t92960_ok : checkTreeNode 11 72 10 [1,0,0,6,0,8,0,4,3,2] [] [] t92960 = true := by
  dsimp only [t92960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132717_ok,t132718_ok,t132719_ok,t132720_ok,t132721_ok]
  decide +kernel
def t92959 : CertTree := (.branch false t132712 [(1,t132713),(2,t132714),(5,t132715),(6,t132716)])
theorem t92959_ok : checkTreeNode 11 72 10 [1,0,0,6,8,0,0,4,3,2] [] [] t92959 = true := by
  dsimp only [t92959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132712_ok,t132713_ok,t132714_ok,t132715_ok,t132716_ok]
  decide +kernel
def t92958 : CertTree := (.branch false t132707 [(1,t132708),(4,t132709),(5,t132710),(6,t132711)])
theorem t92958_ok : checkTreeNode 11 72 10 [1,0,8,6,0,0,0,4,3,2] [] [] t92958 = true := by
  dsimp only [t92958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132707_ok,t132708_ok,t132709_ok,t132710_ok,t132711_ok]
  decide +kernel
def t56198 : CertTree := (.dual 10000 [(294,p 0x1320c51a58e1882),(1177,p 0xf18c51648e1882),(882,p 0xd18c51648a1082),(1176,p 0xd18c51638a1082)] [])
theorem t56198_ok : checkTreeNode 11 72 9 [1,0,0,0,6,0,8,4,3,2] [] [] t56198 = true := by
  decide +kernel
def t56197 : CertTree := (.advance 7 10 t92963)
theorem t56197_ok : checkTreeNode 11 72 9 [1,0,0,0,6,8,0,4,3,2] [] [] t56197 = true := by
  dsimp only [t56197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92963_ok]
  decide +kernel
def t56196 : CertTree := (.advance 7 10 t92962)
theorem t56196_ok : checkTreeNode 11 72 9 [1,0,0,8,6,0,0,4,3,2] [] [] t56196 = true := by
  dsimp only [t56196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92962_ok]
  decide +kernel
def t56195 : CertTree := (.advance 7 10 t92961)
theorem t56195_ok : checkTreeNode 11 72 9 [1,0,8,0,6,0,0,4,3,2] [] [] t56195 = true := by
  dsimp only [t56195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92961_ok]
  decide +kernel
def t56194 : CertTree := (.conflictDup 0 2 7 10)
theorem t56194_ok : checkTreeNode 11 72 9 [1,8,0,0,6,0,0,4,3,2] [] [] t56194 = true := by
  decide +kernel
def t56193 : CertTree := (.dual 16 [(1,p 0x55324c51a6962882),(2,p 0x4cd18c51638e1082),(1,p 0xd18c51638a1082),(1,p 0x18c6)] [])
theorem t56193_ok : checkTreeNode 11 72 9 [1,0,0,0,6,0,0,4,3,2] [8] [] t56193 = true := by
  decide +kernel
def t56192 : CertTree := (.dual 2 [(1,p 0xd2c529048a1082)] [])
theorem t56192_ok : checkTreeNode 11 72 9 [1,0,0,6,0,0,8,4,3,2] [] [] t56192 = true := by
  decide +kernel
def t56191 : CertTree := (.advance 7 10 t92960)
theorem t56191_ok : checkTreeNode 11 72 9 [1,0,0,6,0,8,0,4,3,2] [] [] t56191 = true := by
  dsimp only [t56191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92960_ok]
  decide +kernel
def t56190 : CertTree := (.advance 7 10 t92959)
theorem t56190_ok : checkTreeNode 11 72 9 [1,0,0,6,8,0,0,4,3,2] [] [] t56190 = true := by
  dsimp only [t56190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92959_ok]
  decide +kernel
def t56189 : CertTree := (.advance 7 10 t92958)
theorem t56189_ok : checkTreeNode 11 72 9 [1,0,8,6,0,0,0,4,3,2] [] [] t56189 = true := by
  dsimp only [t56189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92958_ok]
  decide +kernel
def t56188 : CertTree := (.conflictDup 0 2 7 10)
theorem t56188_ok : checkTreeNode 11 72 9 [1,8,0,6,0,0,0,4,3,2] [] [] t56188 = true := by
  decide +kernel
def t56187 : CertTree := (.dual 10004 [(78,p 0x5554c929069a2882),(310,p 0x5533c62905922082),(620,p 0x5533462905922082),(310,p 0x5513462905922082),(232,p 0x3cd34629048a1082),(698,p 0x34b14a40a1082)] [])
theorem t56187_ok : checkTreeNode 11 72 9 [1,0,0,6,0,0,0,4,3,2] [8] [] t56187 = true := by
  decide +kernel
def t28966 : CertTree := (.branch false t56193 [(1,t56194),(2,t56195),(3,t56196),(5,t56197),(6,t56198)])
theorem t28966_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,0,4,3,2] [] [] t28966 = true := by
  dsimp only [t28966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56193_ok,t56194_ok,t56195_ok,t56196_ok,t56197_ok,t56198_ok]
  decide +kernel
def t28965 : CertTree := (.branch false t56187 [(1,t56188),(2,t56189),(4,t56190),(5,t56191),(6,t56192)])
theorem t28965_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,0,4,3,2] [] [] t28965 = true := by
  dsimp only [t28965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56187_ok,t56188_ok,t56189_ok,t56190_ok,t56191_ok,t56192_ok]
  decide +kernel
def t12085 : CertTree := (.advance 7 9 t28966)
theorem t12085_ok : checkTreeNode 11 72 7 [1,0,0,0,6,0,0,4,3,2] [] [] t12085 = true := by
  dsimp only [t12085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28966_ok]
  decide +kernel
def t12084 : CertTree := (.advance 7 9 t28965)
theorem t12084_ok : checkTreeNode 11 72 7 [1,0,0,6,0,0,0,4,3,2] [] [] t12084 = true := by
  dsimp only [t12084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28965_ok]
  decide +kernel
end Pure11L72
