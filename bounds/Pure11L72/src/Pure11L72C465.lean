import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221796 : CertTree := (.conflictDup 3 6 6 10)
theorem t221796_ok : checkTreeNode 11 72 15 [1,11,13,8,10,5,14,2,4,3] [] [] t221796 = true := by
  decide +kernel
def t221795 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221795_ok : checkTreeNode 11 72 15 [1,11,13,8,10,5,0,2,4,3] [14] [] t221795 = true := by
  decide +kernel
def t221794 : CertTree := (.conflictDup 0 3 6 10)
theorem t221794_ok : checkTreeNode 11 72 15 [1,12,10,8,11,5,14,2,4,3] [] [] t221794 = true := by
  decide +kernel
def t221793 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221793_ok : checkTreeNode 11 72 15 [1,12,10,8,11,5,0,2,4,3] [14] [] t221793 = true := by
  decide +kernel
def t221792 : CertTree := (.conflictDup 3 5 6 10)
theorem t221792_ok : checkTreeNode 11 72 15 [1,11,8,13,10,5,14,2,4,3] [] [] t221792 = true := by
  decide +kernel
def t221791 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221791_ok : checkTreeNode 11 72 15 [1,11,8,13,10,5,0,2,4,3] [14] [] t221791 = true := by
  decide +kernel
def t210855 : CertTree := (.conflictDup 4 6 6 8)
theorem t210855_ok : checkTreeNode 11 72 14 [1,11,0,8,10,5,13,2,4,3] [] [] t210855 = true := by
  decide +kernel
def t210854 : CertTree := (.branch false t221795 [(6,t221796)])
theorem t210854_ok : checkTreeNode 11 72 14 [1,11,13,8,10,5,0,2,4,3] [] [] t210854 = true := by
  dsimp only [t210854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221795_ok,t221796_ok]
  decide +kernel
def t210853 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t210853_ok : checkTreeNode 11 72 14 [1,11,0,8,10,5,0,2,4,3] [13] [] t210853 = true := by
  decide +kernel
def t210852 : CertTree := (.branch false t221793 [(6,t221794)])
theorem t210852_ok : checkTreeNode 11 72 14 [1,12,10,8,11,5,0,2,4,3] [] [] t210852 = true := by
  dsimp only [t210852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221793_ok,t221794_ok]
  decide +kernel
def t210851 : CertTree := (.conflictDup 0 3 6 10)
theorem t210851_ok : checkTreeNode 11 72 14 [1,11,10,8,0,5,13,2,4,3] [] [] t210851 = true := by
  decide +kernel
def t210850 : CertTree := (.conflictDup 2 4 4 6)
theorem t210850_ok : checkTreeNode 11 72 14 [1,11,10,8,13,5,0,2,4,3] [] [] t210850 = true := by
  decide +kernel
def t210849 : CertTree := (.dual 1 [] [])
theorem t210849_ok : checkTreeNode 11 72 14 [1,11,10,8,0,5,0,2,4,3] [13] [] t210849 = true := by
  decide +kernel
def t210848 : CertTree := (.conflictDup 1 3 6 9)
theorem t210848_ok : checkTreeNode 11 72 14 [1,11,8,0,10,5,13,2,4,3] [] [] t210848 = true := by
  decide +kernel
def t210847 : CertTree := (.branch false t221791 [(6,t221792)])
theorem t210847_ok : checkTreeNode 11 72 14 [1,11,8,13,10,5,0,2,4,3] [] [] t210847 = true := by
  dsimp only [t210847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221791_ok,t221792_ok]
  decide +kernel
def t210846 : CertTree := (.dual 5 [(1,p 0x4c83982106)] [])
theorem t210846_ok : checkTreeNode 11 72 14 [1,11,8,0,10,5,0,2,4,3] [13] [] t210846 = true := by
  decide +kernel
def t210845 : CertTree := (.conflictDup 1 3 6 9)
theorem t210845_ok : checkTreeNode 11 72 14 [1,11,8,10,0,5,13,2,4,3] [] [] t210845 = true := by
  decide +kernel
def t210844 : CertTree := (.conflictDup 2 4 4 6)
theorem t210844_ok : checkTreeNode 11 72 14 [1,11,8,10,13,5,0,2,4,3] [] [] t210844 = true := by
  decide +kernel
def t210843 : CertTree := (.dual 1 [] [])
theorem t210843_ok : checkTreeNode 11 72 14 [1,11,8,10,0,5,0,2,4,3] [13] [] t210843 = true := by
  decide +kernel
def t189624 : CertTree := (.conflictDup 2 4 6 10)
theorem t189624_ok : checkTreeNode 11 72 13 [1,0,11,10,8,5,12,2,4,3] [] [] t189624 = true := by
  decide +kernel
def t189623 : CertTree := (.conflictDup 0 2 4 6)
theorem t189623_ok : checkTreeNode 11 72 13 [1,12,11,10,8,5,0,2,4,3] [] [] t189623 = true := by
  decide +kernel
def t189622 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189622_ok : checkTreeNode 11 72 13 [1,0,11,10,8,5,0,2,4,3] [12] [] t189622 = true := by
  decide +kernel
def t189621 : CertTree := (.conflictDup 2 4 6 10)
theorem t189621_ok : checkTreeNode 11 72 13 [1,0,10,11,8,5,12,2,4,3] [] [] t189621 = true := by
  decide +kernel
def t189620 : CertTree := (.conflictDup 0 2 4 6)
theorem t189620_ok : checkTreeNode 11 72 13 [1,12,10,11,8,5,0,2,4,3] [] [] t189620 = true := by
  decide +kernel
def t189619 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t189619_ok : checkTreeNode 11 72 13 [1,0,10,11,8,5,0,2,4,3] [12] [] t189619 = true := by
  decide +kernel
def t189618 : CertTree := (.conflictDup 3 5 6 9)
theorem t189618_ok : checkTreeNode 11 72 13 [1,0,11,8,10,5,12,2,4,3] [] [] t189618 = true := by
  decide +kernel
def t189617 : CertTree := (.conflictDup 1 3 3 6)
theorem t189617_ok : checkTreeNode 11 72 13 [1,12,11,8,10,5,0,2,4,3] [] [] t189617 = true := by
  decide +kernel
def t189616 : CertTree := (.dual 10004 [(78,p 0x54a39849ca24e41a2882),(310,p 0x2a49cc1ce5122082),(620,p 0x1524e6122082),(310,p 0x1520e6122082),(232,p 0x1ce70a1082),(698,p 0xa1082)] [])
theorem t189616_ok : checkTreeNode 11 72 13 [1,0,11,8,10,5,0,2,4,3] [12] [] t189616 = true := by
  decide +kernel
def t189615 : CertTree := (.branch false t210853 [(2,t210854),(6,t210855)])
theorem t189615_ok : checkTreeNode 11 72 13 [1,11,0,8,10,5,0,2,4,3] [] [] t189615 = true := by
  dsimp only [t189615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210853_ok,t210854_ok,t210855_ok]
  decide +kernel
def t189614 : CertTree := (.conflictDup 2 4 6 9)
theorem t189614_ok : checkTreeNode 11 72 13 [1,0,10,8,11,5,12,2,4,3] [] [] t189614 = true := by
  decide +kernel
def t189613 : CertTree := (.advance 0 2 t210852)
theorem t189613_ok : checkTreeNode 11 72 13 [1,12,10,8,11,5,0,2,4,3] [] [] t189613 = true := by
  dsimp only [t189613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210852_ok]
  decide +kernel
def t189612 : CertTree := (.dual 10002 [(833,p 0x1524e6122082),(834,p 0x1320e6122082)] [])
theorem t189612_ok : checkTreeNode 11 72 13 [1,0,10,8,11,5,0,2,4,3] [12] [] t189612 = true := by
  decide +kernel
def t189611 : CertTree := (.branch false t210849 [(4,t210850),(6,t210851)])
theorem t189611_ok : checkTreeNode 11 72 13 [1,11,10,8,0,5,0,2,4,3] [] [] t189611 = true := by
  dsimp only [t189611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210849_ok,t210850_ok,t210851_ok]
  decide +kernel
def t189610 : CertTree := (.conflictDup 3 5 6 10)
theorem t189610_ok : checkTreeNode 11 72 13 [1,0,8,11,10,5,12,2,4,3] [] [] t189610 = true := by
  decide +kernel
def t189609 : CertTree := (.conflictDup 0 3 3 5)
theorem t189609_ok : checkTreeNode 11 72 13 [1,12,8,11,10,5,0,2,4,3] [] [] t189609 = true := by
  decide +kernel
def t189608 : CertTree := (.dual 10004 [(78,p 0x54a39849ca24e41a2882),(310,p 0x2a49cc1ce5122082),(620,p 0x1524e6122082),(310,p 0x1520e6122082),(232,p 0x1ce70a1082),(698,p 0xa1082)] [])
theorem t189608_ok : checkTreeNode 11 72 13 [1,0,8,11,10,5,0,2,4,3] [12] [] t189608 = true := by
  decide +kernel
def t189607 : CertTree := (.branch false t210846 [(3,t210847),(6,t210848)])
theorem t189607_ok : checkTreeNode 11 72 13 [1,11,8,0,10,5,0,2,4,3] [] [] t189607 = true := by
  dsimp only [t189607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210846_ok,t210847_ok,t210848_ok]
  decide +kernel
def t189606 : CertTree := (.conflictDup 3 5 6 10)
theorem t189606_ok : checkTreeNode 11 72 13 [1,0,8,10,11,5,12,2,4,3] [] [] t189606 = true := by
  decide +kernel
def t189605 : CertTree := (.conflictDup 0 3 3 5)
theorem t189605_ok : checkTreeNode 11 72 13 [1,12,8,10,11,5,0,2,4,3] [] [] t189605 = true := by
  decide +kernel
def t189604 : CertTree := (.dual 10000 [(1111,p 0x2a51cc1ce5122082),(1667,p 0x1884)] [])
theorem t189604_ok : checkTreeNode 11 72 13 [1,0,8,10,11,5,0,2,4,3] [12] [] t189604 = true := by
  decide +kernel
def t189603 : CertTree := (.branch false t210843 [(4,t210844),(6,t210845)])
theorem t189603_ok : checkTreeNode 11 72 13 [1,11,8,10,0,5,0,2,4,3] [] [] t189603 = true := by
  dsimp only [t189603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210843_ok,t210844_ok,t210845_ok]
  decide +kernel
def t159561 : CertTree := (.conflictDup 4 6 6 8)
theorem t159561_ok : checkTreeNode 11 72 12 [1,0,0,10,8,5,11,2,4,3] [] [] t159561 = true := by
  decide +kernel
def t159560 : CertTree := (.branch false t189622 [(1,t189623),(6,t189624)])
theorem t159560_ok : checkTreeNode 11 72 12 [1,0,11,10,8,5,0,2,4,3] [] [] t159560 = true := by
  dsimp only [t159560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189622_ok,t189623_ok,t189624_ok]
  decide +kernel
def t159559 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t159559_ok : checkTreeNode 11 72 12 [1,11,0,10,8,5,0,2,4,3] [] [] t159559 = true := by
  decide +kernel
def t159558 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t159558_ok : checkTreeNode 11 72 12 [1,0,0,10,8,5,0,2,4,3] [11] [] t159558 = true := by
  decide +kernel
def t159557 : CertTree := (.conflictDup 4 6 6 8)
theorem t159557_ok : checkTreeNode 11 72 12 [1,0,10,0,8,5,11,2,4,3] [] [] t159557 = true := by
  decide +kernel
def t159556 : CertTree := (.branch false t189619 [(1,t189620),(6,t189621)])
theorem t159556_ok : checkTreeNode 11 72 12 [1,0,10,11,8,5,0,2,4,3] [] [] t159556 = true := by
  dsimp only [t159556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189619_ok,t189620_ok,t189621_ok]
  decide +kernel
def t159555 : CertTree := (.dual 10000 [(3333,p 0x4473982108),(6667,p 0x2108)] [])
theorem t159555_ok : checkTreeNode 11 72 12 [1,11,10,0,8,5,0,2,4,3] [] [] t159555 = true := by
  decide +kernel
def t159554 : CertTree := (.dual 8 [(1,p 0x1520e60e728d1483122082),(1,p 0x39ce10840a1082)] [])
theorem t159554_ok : checkTreeNode 11 72 12 [1,0,10,0,8,5,0,2,4,3] [11] [] t159554 = true := by
  decide +kernel
def t159553 : CertTree := (.conflictDup 3 5 5 8)
theorem t159553_ok : checkTreeNode 11 72 12 [1,0,0,8,10,5,11,2,4,3] [] [] t159553 = true := by
  decide +kernel
def t159552 : CertTree := (.branch false t189616 [(1,t189617),(6,t189618)])
theorem t159552_ok : checkTreeNode 11 72 12 [1,0,11,8,10,5,0,2,4,3] [] [] t159552 = true := by
  dsimp only [t159552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189616_ok,t189617_ok,t189618_ok]
  decide +kernel
def t159551 : CertTree := (.advance 0 2 t189615)
theorem t159551_ok : checkTreeNode 11 72 12 [1,11,0,8,10,5,0,2,4,3] [] [] t159551 = true := by
  dsimp only [t159551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189615_ok]
  decide +kernel
def t159550 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t159550_ok : checkTreeNode 11 72 12 [1,0,0,8,10,5,0,2,4,3] [11] [] t159550 = true := by
  decide +kernel
def t159549 : CertTree := (.conflictDup 2 4 5 8)
theorem t159549_ok : checkTreeNode 11 72 12 [1,0,10,8,0,5,11,2,4,3] [] [] t159549 = true := by
  decide +kernel
def t159548 : CertTree := (.branch false t189612 [(1,t189613),(6,t189614)])
theorem t159548_ok : checkTreeNode 11 72 12 [1,0,10,8,11,5,0,2,4,3] [] [] t159548 = true := by
  dsimp only [t159548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189612_ok,t189613_ok,t189614_ok]
  decide +kernel
def t159547 : CertTree := (.advance 0 2 t189611)
theorem t159547_ok : checkTreeNode 11 72 12 [1,11,10,8,0,5,0,2,4,3] [] [] t159547 = true := by
  dsimp only [t159547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189611_ok]
  decide +kernel
def t159546 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t159546_ok : checkTreeNode 11 72 12 [1,0,10,8,0,5,0,2,4,3] [11] [] t159546 = true := by
  decide +kernel
def t159545 : CertTree := (.dual 4 [(1,p 0xb10830e1882)] [])
theorem t159545_ok : checkTreeNode 11 72 12 [1,0,8,0,10,5,11,2,4,3] [] [] t159545 = true := by
  decide +kernel
def t159544 : CertTree := (.branch false t189608 [(1,t189609),(6,t189610)])
theorem t159544_ok : checkTreeNode 11 72 12 [1,0,8,11,10,5,0,2,4,3] [] [] t159544 = true := by
  dsimp only [t159544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189608_ok,t189609_ok,t189610_ok]
  decide +kernel
def t159543 : CertTree := (.advance 0 2 t189607)
theorem t159543_ok : checkTreeNode 11 72 12 [1,11,8,0,10,5,0,2,4,3] [] [] t159543 = true := by
  dsimp only [t159543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189607_ok]
  decide +kernel
def t159542 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t159542_ok : checkTreeNode 11 72 12 [1,0,8,0,10,5,0,2,4,3] [11] [] t159542 = true := by
  decide +kernel
def t159541 : CertTree := (.conflictDup 2 4 5 8)
theorem t159541_ok : checkTreeNode 11 72 12 [1,0,8,10,0,5,11,2,4,3] [] [] t159541 = true := by
  decide +kernel
def t159540 : CertTree := (.branch false t189604 [(1,t189605),(6,t189606)])
theorem t159540_ok : checkTreeNode 11 72 12 [1,0,8,10,11,5,0,2,4,3] [] [] t159540 = true := by
  dsimp only [t159540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189604_ok,t189605_ok,t189606_ok]
  decide +kernel
def t159539 : CertTree := (.advance 0 2 t189603)
theorem t159539_ok : checkTreeNode 11 72 12 [1,11,8,10,0,5,0,2,4,3] [] [] t159539 = true := by
  dsimp only [t159539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189603_ok]
  decide +kernel
def t159538 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t159538_ok : checkTreeNode 11 72 12 [1,0,8,10,0,5,0,2,4,3] [11] [] t159538 = true := by
  decide +kernel
def t123139 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t123139_ok : checkTreeNode 11 72 11 [1,0,0,0,8,5,10,2,4,3] [] [] t123139 = true := by
  decide +kernel
def t123138 : CertTree := (.branch false t159558 [(1,t159559),(2,t159560),(6,t159561)])
theorem t123138_ok : checkTreeNode 11 72 11 [1,0,0,10,8,5,0,2,4,3] [] [] t123138 = true := by
  dsimp only [t123138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159558_ok,t159559_ok,t159560_ok,t159561_ok]
  decide +kernel
def t123137 : CertTree := (.branch false t159554 [(1,t159555),(3,t159556),(6,t159557)])
theorem t123137_ok : checkTreeNode 11 72 11 [1,0,10,0,8,5,0,2,4,3] [] [] t123137 = true := by
  dsimp only [t123137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159554_ok,t159555_ok,t159556_ok,t159557_ok]
  decide +kernel
def t123136 : CertTree := (.dual 10000 [(3333,p 0x111ce61218c6),(6667,p 0x1218c6)] [])
theorem t123136_ok : checkTreeNode 11 72 11 [1,10,0,0,8,5,0,2,4,3] [] [] t123136 = true := by
  decide +kernel
def t123135 : CertTree := (.dual 16 [(1,p 0x2a49cc24e51a6962882),(2,p 0x24e71638e1082),(1,p 0x1638a1082),(1,p 0x18c6)] [])
theorem t123135_ok : checkTreeNode 11 72 11 [1,0,0,0,8,5,0,2,4,3] [10] [] t123135 = true := by
  decide +kernel
def t123134 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t123134_ok : checkTreeNode 11 72 11 [1,0,0,8,0,5,10,2,4,3] [] [] t123134 = true := by
  decide +kernel
def t123133 : CertTree := (.branch false t159550 [(1,t159551),(2,t159552),(6,t159553)])
theorem t123133_ok : checkTreeNode 11 72 11 [1,0,0,8,10,5,0,2,4,3] [] [] t123133 = true := by
  dsimp only [t123133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159550_ok,t159551_ok,t159552_ok,t159553_ok]
  decide +kernel
def t123132 : CertTree := (.branch false t159546 [(1,t159547),(4,t159548),(6,t159549)])
theorem t123132_ok : checkTreeNode 11 72 11 [1,0,10,8,0,5,0,2,4,3] [] [] t123132 = true := by
  dsimp only [t123132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159546_ok,t159547_ok,t159548_ok,t159549_ok]
  decide +kernel
def t123131 : CertTree := (.dual 2 [(1,p 0x10738529418c6),(1,p 0x529418c6)] [])
theorem t123131_ok : checkTreeNode 11 72 11 [1,10,0,8,0,5,0,2,4,3] [] [] t123131 = true := by
  decide +kernel
def t123130 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t123130_ok : checkTreeNode 11 72 11 [1,0,0,8,0,5,0,2,4,3] [10] [] t123130 = true := by
  decide +kernel
def t123129 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t123129_ok : checkTreeNode 11 72 11 [1,0,8,0,0,5,10,2,4,3] [] [] t123129 = true := by
  decide +kernel
def t123128 : CertTree := (.branch false t159542 [(1,t159543),(3,t159544),(6,t159545)])
theorem t123128_ok : checkTreeNode 11 72 11 [1,0,8,0,10,5,0,2,4,3] [] [] t123128 = true := by
  dsimp only [t123128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159542_ok,t159543_ok,t159544_ok,t159545_ok]
  decide +kernel
def t123127 : CertTree := (.branch false t159538 [(1,t159539),(4,t159540),(6,t159541)])
theorem t123127_ok : checkTreeNode 11 72 11 [1,0,8,10,0,5,0,2,4,3] [] [] t123127 = true := by
  dsimp only [t123127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159538_ok,t159539_ok,t159540_ok,t159541_ok]
  decide +kernel
def t123126 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t123126_ok : checkTreeNode 11 72 11 [1,10,8,0,0,5,0,2,4,3] [] [] t123126 = true := by
  decide +kernel
def t123125 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t123125_ok : checkTreeNode 11 72 11 [1,0,8,0,0,5,0,2,4,3] [10] [] t123125 = true := by
  decide +kernel
def t84490 : CertTree := (.branch false t123135 [(1,t123136),(2,t123137),(3,t123138),(6,t123139)])
theorem t84490_ok : checkTreeNode 11 72 10 [1,0,0,0,8,5,0,2,4,3] [] [] t84490 = true := by
  dsimp only [t84490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123135_ok,t123136_ok,t123137_ok,t123138_ok,t123139_ok]
  decide +kernel
def t84489 : CertTree := (.branch false t123130 [(1,t123131),(2,t123132),(4,t123133),(6,t123134)])
theorem t84489_ok : checkTreeNode 11 72 10 [1,0,0,8,0,5,0,2,4,3] [] [] t84489 = true := by
  dsimp only [t84489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123130_ok,t123131_ok,t123132_ok,t123133_ok,t123134_ok]
  decide +kernel
def t84488 : CertTree := (.branch false t123125 [(1,t123126),(3,t123127),(4,t123128),(6,t123129)])
theorem t84488_ok : checkTreeNode 11 72 10 [1,0,8,0,0,5,0,2,4,3] [] [] t84488 = true := by
  dsimp only [t84488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123125_ok,t123126_ok,t123127_ok,t123128_ok,t123129_ok]
  decide +kernel
def t50471 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t50471_ok : checkTreeNode 11 72 9 [1,0,0,0,0,5,8,2,4,3] [] [] t50471 = true := by
  decide +kernel
def t50470 : CertTree := (.advance 7 10 t84490)
theorem t50470_ok : checkTreeNode 11 72 9 [1,0,0,0,8,5,0,2,4,3] [] [] t50470 = true := by
  dsimp only [t50470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84490_ok]
  decide +kernel
def t50469 : CertTree := (.advance 7 10 t84489)
theorem t50469_ok : checkTreeNode 11 72 9 [1,0,0,8,0,5,0,2,4,3] [] [] t50469 = true := by
  dsimp only [t50469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84489_ok]
  decide +kernel
def t50468 : CertTree := (.advance 7 10 t84488)
theorem t50468_ok : checkTreeNode 11 72 9 [1,0,8,0,0,5,0,2,4,3] [] [] t50468 = true := by
  dsimp only [t50468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84488_ok]
  decide +kernel
def t50467 : CertTree := (.conflictDup 0 2 7 10)
theorem t50467_ok : checkTreeNode 11 72 9 [1,8,0,0,0,5,0,2,4,3] [] [] t50467 = true := by
  decide +kernel
def t50466 : CertTree := (.dual 8 [(1,p 0x54839879a5922082),(1,p 0x739c69238a1082)] [])
theorem t50466_ok : checkTreeNode 11 72 9 [1,0,0,0,0,5,0,2,4,3] [8] [] t50466 = true := by
  decide +kernel
def t25868 : CertTree := (.branch false t50466 [(1,t50467),(2,t50468),(3,t50469),(4,t50470),(6,t50471)])
theorem t25868_ok : checkTreeNode 11 72 8 [1,0,0,0,0,5,0,2,4,3] [] [] t25868 = true := by
  dsimp only [t25868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50466_ok,t50467_ok,t50468_ok,t50469_ok,t50470_ok,t50471_ok]
  decide +kernel
def t10504 : CertTree := (.advance 8 10 t25868)
theorem t10504_ok : checkTreeNode 11 72 7 [1,0,0,0,0,5,0,2,4,3] [] [] t10504 = true := by
  dsimp only [t10504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25868_ok]
  decide +kernel
def t3305 : CertTree := (.dual 9 [(1,p 0x54a524aa679e58a41842082102),(1,p 0x1529492679e6922106),(1,p 0x54a52499e6962108),(1,p 0x54a52479a294a)] [])
theorem t3305_ok : checkTreeNode 11 72 6 [1,3,5,0,0,0,0,0,2,0] [] [] t3305 = true := by
  decide +kernel
def t3304 : CertTree := (.dual 30 [(1,p 0xa94a49555544f34518828c2),(2,p 0xa94a4955513cd2c418820c2),(2,p 0xa94a4953cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t3304_ok : checkTreeNode 11 72 6 [1,3,0,0,0,0,0,0,2,0] [5] [] t3304 = true := by
  decide +kernel
def t3303 : CertTree := (.conflictDup 6 8 8 10)
theorem t3303_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,5,2,4,3] [] [] t3303 = true := by
  decide +kernel
def t3302 : CertTree := (.advance 7 9 t10504)
theorem t3302_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,0,2,4,3] [] [] t3302 = true := by
  dsimp only [t3302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10504_ok]
  decide +kernel
end Pure11L72
