import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228865 : CertTree := (.conflictDup 0 3 6 10)
theorem t228865_ok : checkTreeNode 11 72 17 [1,11,14,6,9,4,16,2,5,3] [] [] t228865 = true := by
  decide +kernel
def t228864 : CertTree := (.dual 1 [] [])
theorem t228864_ok : checkTreeNode 11 72 17 [1,11,14,6,9,4,0,2,5,3] [16] [] t228864 = true := by
  decide +kernel
def t226482 : CertTree := (.branch false t228864 [(6,t228865)])
theorem t226482_ok : checkTreeNode 11 72 16 [1,11,14,6,9,4,0,2,5,3] [] [] t226482 = true := by
  dsimp only [t226482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228864_ok,t228865_ok]
  decide +kernel
def t226481 : CertTree := (.conflictDup 1 3 6 8)
theorem t226481_ok : checkTreeNode 11 72 16 [1,11,6,14,9,4,15,2,5,3] [] [] t226481 = true := by
  decide +kernel
def t226480 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t226480_ok : checkTreeNode 11 72 16 [1,11,6,14,9,4,0,2,5,3] [15] [] t226480 = true := by
  decide +kernel
def t221790 : CertTree := (.conflictDup 1 3 6 9)
theorem t221790_ok : checkTreeNode 11 72 15 [1,12,8,11,5,10,14,2,4,3] [] [] t221790 = true := by
  decide +kernel
def t221789 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221789_ok : checkTreeNode 11 72 15 [1,12,8,11,5,10,0,2,4,3] [14] [] t221789 = true := by
  decide +kernel
def t221788 : CertTree := (.conflictDup 0 3 6 9)
theorem t221788_ok : checkTreeNode 11 72 15 [1,11,8,13,5,10,14,2,4,3] [] [] t221788 = true := by
  decide +kernel
def t221787 : CertTree := (.dual 1 [] [])
theorem t221787_ok : checkTreeNode 11 72 15 [1,11,8,13,5,10,0,2,4,3] [14] [] t221787 = true := by
  decide +kernel
def t221786 : CertTree := (.conflictDup 2 5 6 10)
theorem t221786_ok : checkTreeNode 11 72 15 [1,12,8,10,5,11,14,2,4,3] [] [] t221786 = true := by
  decide +kernel
def t221785 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221785_ok : checkTreeNode 11 72 15 [1,12,8,10,5,11,0,2,4,3] [14] [] t221785 = true := by
  decide +kernel
def t221784 : CertTree := (.conflictDup 0 3 6 10)
theorem t221784_ok : checkTreeNode 11 72 15 [1,12,10,5,11,8,14,2,4,3] [] [] t221784 = true := by
  decide +kernel
def t221783 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221783_ok : checkTreeNode 11 72 15 [1,12,10,5,11,8,0,2,4,3] [14] [] t221783 = true := by
  decide +kernel
def t221782 : CertTree := (.conflictDup 0 4 5 9)
theorem t221782_ok : checkTreeNode 11 72 15 [1,12,5,10,11,8,14,2,4,3] [] [] t221782 = true := by
  decide +kernel
def t221781 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221781_ok : checkTreeNode 11 72 15 [1,12,5,10,11,8,0,2,4,3] [14] [] t221781 = true := by
  decide +kernel
def t221780 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221780_ok : checkTreeNode 11 72 15 [1,11,0,6,9,4,14,2,5,3] [] [] t221780 = true := by
  decide +kernel
def t221779 : CertTree := (.advance 3 5 t226482)
theorem t221779_ok : checkTreeNode 11 72 15 [1,11,14,6,9,4,0,2,5,3] [] [] t221779 = true := by
  dsimp only [t221779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226482_ok]
  decide +kernel
def t221778 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221778_ok : checkTreeNode 11 72 15 [1,11,0,6,9,4,0,2,5,3] [14] [] t221778 = true := by
  decide +kernel
def t221777 : CertTree := (.conflictDup 0 3 6 9)
theorem t221777_ok : checkTreeNode 11 72 15 [1,11,9,6,13,4,14,2,5,3] [] [] t221777 = true := by
  decide +kernel
def t221776 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221776_ok : checkTreeNode 11 72 15 [1,11,9,6,13,4,0,2,5,3] [14] [] t221776 = true := by
  decide +kernel
def t221775 : CertTree := (.conflictDup 0 3 5 7)
theorem t221775_ok : checkTreeNode 11 72 15 [1,11,6,0,9,4,14,2,5,3] [] [] t221775 = true := by
  decide +kernel
def t221774 : CertTree := (.branch false t226480 [(6,t226481)])
theorem t221774_ok : checkTreeNode 11 72 15 [1,11,6,14,9,4,0,2,5,3] [] [] t221774 = true := by
  dsimp only [t221774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226480_ok,t226481_ok]
  decide +kernel
def t221773 : CertTree := (.dual 10 [(1,p 0x2a51cc20e51a2906),(5,p 0x2108)] [])
theorem t221773_ok : checkTreeNode 11 72 15 [1,11,6,0,9,4,0,2,5,3] [14] [] t221773 = true := by
  decide +kernel
def t210842 : CertTree := (.branch false t221789 [(6,t221790)])
theorem t210842_ok : checkTreeNode 11 72 14 [1,12,8,11,5,10,0,2,4,3] [] [] t210842 = true := by
  dsimp only [t210842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221789_ok,t221790_ok]
  decide +kernel
def t210841 : CertTree := (.conflictDup 1 3 6 9)
theorem t210841_ok : checkTreeNode 11 72 14 [1,11,8,0,5,10,13,2,4,3] [] [] t210841 = true := by
  decide +kernel
def t210840 : CertTree := (.branch false t221787 [(6,t221788)])
theorem t210840_ok : checkTreeNode 11 72 14 [1,11,8,13,5,10,0,2,4,3] [] [] t210840 = true := by
  dsimp only [t210840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221787_ok,t221788_ok]
  decide +kernel
def t210839 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t210839_ok : checkTreeNode 11 72 14 [1,11,8,0,5,10,0,2,4,3] [13] [] t210839 = true := by
  decide +kernel
def t210838 : CertTree := (.branch false t221785 [(6,t221786)])
theorem t210838_ok : checkTreeNode 11 72 14 [1,12,8,10,5,11,0,2,4,3] [] [] t210838 = true := by
  dsimp only [t210838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221785_ok,t221786_ok]
  decide +kernel
def t210837 : CertTree := (.conflictDup 1 3 6 9)
theorem t210837_ok : checkTreeNode 11 72 14 [1,11,8,10,5,0,13,2,4,3] [] [] t210837 = true := by
  decide +kernel
def t210836 : CertTree := (.conflictDup 2 4 4 6)
theorem t210836_ok : checkTreeNode 11 72 14 [1,11,8,10,5,13,0,2,4,3] [] [] t210836 = true := by
  decide +kernel
def t210835 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t210835_ok : checkTreeNode 11 72 14 [1,11,8,10,5,0,0,2,4,3] [13] [] t210835 = true := by
  decide +kernel
def t210834 : CertTree := (.conflictDup 3 5 6 8)
theorem t210834_ok : checkTreeNode 11 72 14 [1,11,0,5,10,8,13,2,4,3] [] [] t210834 = true := by
  decide +kernel
def t210833 : CertTree := (.conflictDup 2 4 4 6)
theorem t210833_ok : checkTreeNode 11 72 14 [1,11,13,5,10,8,0,2,4,3] [] [] t210833 = true := by
  decide +kernel
def t210832 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t210832_ok : checkTreeNode 11 72 14 [1,11,0,5,10,8,0,2,4,3] [13] [] t210832 = true := by
  decide +kernel
def t210831 : CertTree := (.branch false t221783 [(6,t221784)])
theorem t210831_ok : checkTreeNode 11 72 14 [1,12,10,5,11,8,0,2,4,3] [] [] t210831 = true := by
  dsimp only [t210831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221783_ok,t221784_ok]
  decide +kernel
def t210830 : CertTree := (.conflictDup 0 3 6 10)
theorem t210830_ok : checkTreeNode 11 72 14 [1,11,10,5,0,8,13,2,4,3] [] [] t210830 = true := by
  decide +kernel
def t210829 : CertTree := (.conflictDup 1 3 4 6)
theorem t210829_ok : checkTreeNode 11 72 14 [1,11,10,5,13,8,0,2,4,3] [] [] t210829 = true := by
  decide +kernel
def t210828 : CertTree := (.dual 1 [] [])
theorem t210828_ok : checkTreeNode 11 72 14 [1,11,10,5,0,8,0,2,4,3] [13] [] t210828 = true := by
  decide +kernel
def t210827 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t210827_ok : checkTreeNode 11 72 14 [1,11,5,0,10,8,13,2,4,3] [] [] t210827 = true := by
  decide +kernel
def t210826 : CertTree := (.conflictDup 2 4 4 6)
theorem t210826_ok : checkTreeNode 11 72 14 [1,11,5,13,10,8,0,2,4,3] [] [] t210826 = true := by
  decide +kernel
def t210825 : CertTree := (.dual 5 [(1,p 0x4c83982106)] [])
theorem t210825_ok : checkTreeNode 11 72 14 [1,11,5,0,10,8,0,2,4,3] [13] [] t210825 = true := by
  decide +kernel
def t210824 : CertTree := (.branch false t221781 [(6,t221782)])
theorem t210824_ok : checkTreeNode 11 72 14 [1,12,5,10,11,8,0,2,4,3] [] [] t210824 = true := by
  dsimp only [t210824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221781_ok,t221782_ok]
  decide +kernel
def t210823 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t210823_ok : checkTreeNode 11 72 14 [1,11,5,0,8,10,13,2,4,3] [] [] t210823 = true := by
  decide +kernel
def t210822 : CertTree := (.conflictDup 2 4 4 6)
theorem t210822_ok : checkTreeNode 11 72 14 [1,11,5,13,8,10,0,2,4,3] [] [] t210822 = true := by
  decide +kernel
def t210821 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t210821_ok : checkTreeNode 11 72 14 [1,11,5,0,8,10,0,2,4,3] [13] [] t210821 = true := by
  decide +kernel
def t210820 : CertTree := (.branch false t221778 [(2,t221779),(6,t221780)])
theorem t210820_ok : checkTreeNode 11 72 14 [1,11,0,6,9,4,0,2,5,3] [] [] t210820 = true := by
  dsimp only [t210820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221778_ok,t221779_ok,t221780_ok]
  decide +kernel
def t210819 : CertTree := (.conflictDup 1 3 6 9)
theorem t210819_ok : checkTreeNode 11 72 14 [1,11,9,6,0,4,13,2,5,3] [] [] t210819 = true := by
  decide +kernel
def t210818 : CertTree := (.branch false t221776 [(6,t221777)])
theorem t210818_ok : checkTreeNode 11 72 14 [1,11,9,6,13,4,0,2,5,3] [] [] t210818 = true := by
  dsimp only [t210818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221776_ok,t221777_ok]
  decide +kernel
def t210817 : CertTree := (.dual 5 [(1,p 0x1320e61a3148),(1,p 0x294a)] [])
theorem t210817_ok : checkTreeNode 11 72 14 [1,11,9,6,0,4,0,2,5,3] [13] [] t210817 = true := by
  decide +kernel
def t210816 : CertTree := (.branch false t221773 [(3,t221774),(6,t221775)])
theorem t210816_ok : checkTreeNode 11 72 14 [1,11,6,0,9,4,0,2,5,3] [] [] t210816 = true := by
  dsimp only [t210816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221773_ok,t221774_ok,t221775_ok]
  decide +kernel
def t210815 : CertTree := (.conflictDup 2 4 6 8)
theorem t210815_ok : checkTreeNode 11 72 14 [1,11,6,9,0,4,13,2,5,3] [] [] t210815 = true := by
  decide +kernel
def t210814 : CertTree := (.conflictDup 1 3 4 6)
theorem t210814_ok : checkTreeNode 11 72 14 [1,11,6,9,13,4,0,2,5,3] [] [] t210814 = true := by
  decide +kernel
def t210813 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t210813_ok : checkTreeNode 11 72 14 [1,11,6,9,0,4,0,2,5,3] [13] [] t210813 = true := by
  decide +kernel
def t189602 : CertTree := (.conflictDup 2 4 6 10)
theorem t189602_ok : checkTreeNode 11 72 13 [1,0,8,12,5,10,11,2,4,3] [] [] t189602 = true := by
  decide +kernel
def t189601 : CertTree := (.conflictDup 1 3 6 10)
theorem t189601_ok : checkTreeNode 11 72 13 [1,12,8,0,5,10,11,2,4,3] [] [] t189601 = true := by
  decide +kernel
def t189600 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t189600_ok : checkTreeNode 11 72 13 [1,0,8,0,5,10,11,2,4,3] [12] [] t189600 = true := by
  decide +kernel
def t189599 : CertTree := (.conflictDup 2 5 5 8)
theorem t189599_ok : checkTreeNode 11 72 13 [1,0,8,11,5,10,12,2,4,3] [] [] t189599 = true := by
  decide +kernel
def t189598 : CertTree := (.advance 0 2 t210842)
theorem t189598_ok : checkTreeNode 11 72 13 [1,12,8,11,5,10,0,2,4,3] [] [] t189598 = true := by
  dsimp only [t189598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210842_ok]
  decide +kernel
def t189597 : CertTree := (.dual 16 [(1,p 0x2a49cc24e5162882),(2,p 0x24e70e1082),(1,p 0xa1082)] [])
theorem t189597_ok : checkTreeNode 11 72 13 [1,0,8,11,5,10,0,2,4,3] [12] [] t189597 = true := by
  decide +kernel
def t189596 : CertTree := (.branch false t210839 [(3,t210840),(6,t210841)])
theorem t189596_ok : checkTreeNode 11 72 13 [1,11,8,0,5,10,0,2,4,3] [] [] t189596 = true := by
  dsimp only [t189596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210839_ok,t210840_ok,t210841_ok]
  decide +kernel
def t189595 : CertTree := (.conflictDup 2 4 6 9)
theorem t189595_ok : checkTreeNode 11 72 13 [1,0,8,10,5,11,12,2,4,3] [] [] t189595 = true := by
  decide +kernel
def t189594 : CertTree := (.advance 0 2 t210838)
theorem t189594_ok : checkTreeNode 11 72 13 [1,12,8,10,5,11,0,2,4,3] [] [] t189594 = true := by
  dsimp only [t189594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210838_ok]
  decide +kernel
def t189593 : CertTree := (.dual 10000 [(833,p 0x2a49cc24e5162882),(834,p 0x20e70e1882)] [])
theorem t189593_ok : checkTreeNode 11 72 13 [1,0,8,10,5,11,0,2,4,3] [12] [] t189593 = true := by
  decide +kernel
def t189592 : CertTree := (.branch false t210835 [(5,t210836),(6,t210837)])
theorem t189592_ok : checkTreeNode 11 72 13 [1,11,8,10,5,0,0,2,4,3] [] [] t189592 = true := by
  dsimp only [t189592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210835_ok,t210836_ok,t210837_ok]
  decide +kernel
def t189591 : CertTree := (.conflictDup 4 6 6 9)
theorem t189591_ok : checkTreeNode 11 72 13 [1,0,11,5,10,8,12,2,4,3] [] [] t189591 = true := by
  decide +kernel
def t189590 : CertTree := (.conflictDup 1 3 3 6)
theorem t189590_ok : checkTreeNode 11 72 13 [1,12,11,5,10,8,0,2,4,3] [] [] t189590 = true := by
  decide +kernel
def t189589 : CertTree := (.dual 10002 [(833,p 0x1524e6122082),(834,p 0x1320e6122082)] [])
theorem t189589_ok : checkTreeNode 11 72 13 [1,0,11,5,10,8,0,2,4,3] [12] [] t189589 = true := by
  decide +kernel
def t189588 : CertTree := (.branch false t210832 [(2,t210833),(6,t210834)])
theorem t189588_ok : checkTreeNode 11 72 13 [1,11,0,5,10,8,0,2,4,3] [] [] t189588 = true := by
  dsimp only [t189588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210832_ok,t210833_ok,t210834_ok]
  decide +kernel
def t189587 : CertTree := (.conflictDup 2 5 5 9)
theorem t189587_ok : checkTreeNode 11 72 13 [1,0,10,5,11,8,12,2,4,3] [] [] t189587 = true := by
  decide +kernel
def t189586 : CertTree := (.advance 0 2 t210831)
theorem t189586_ok : checkTreeNode 11 72 13 [1,12,10,5,11,8,0,2,4,3] [] [] t189586 = true := by
  dsimp only [t189586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210831_ok]
  decide +kernel
def t189585 : CertTree := (.dual 10002 [(833,p 0x1524e6122082),(834,p 0x1320e6122082)] [])
theorem t189585_ok : checkTreeNode 11 72 13 [1,0,10,5,11,8,0,2,4,3] [12] [] t189585 = true := by
  decide +kernel
def t189584 : CertTree := (.branch false t210828 [(4,t210829),(6,t210830)])
theorem t189584_ok : checkTreeNode 11 72 13 [1,11,10,5,0,8,0,2,4,3] [] [] t189584 = true := by
  dsimp only [t189584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210828_ok,t210829_ok,t210830_ok]
  decide +kernel
def t189583 : CertTree := (.conflictDup 3 5 6 10)
theorem t189583_ok : checkTreeNode 11 72 13 [1,0,5,11,10,8,12,2,4,3] [] [] t189583 = true := by
  decide +kernel
def t189582 : CertTree := (.conflictDup 0 3 4 6)
theorem t189582_ok : checkTreeNode 11 72 13 [1,12,5,11,10,8,0,2,4,3] [] [] t189582 = true := by
  decide +kernel
def t189581 : CertTree := (.dual 10000 [(1111,p 0x2a51cc1ce5122082),(1667,p 0x1884)] [])
theorem t189581_ok : checkTreeNode 11 72 13 [1,0,5,11,10,8,0,2,4,3] [12] [] t189581 = true := by
  decide +kernel
def t189580 : CertTree := (.branch false t210825 [(3,t210826),(6,t210827)])
theorem t189580_ok : checkTreeNode 11 72 13 [1,11,5,0,10,8,0,2,4,3] [] [] t189580 = true := by
  dsimp only [t189580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210825_ok,t210826_ok,t210827_ok]
  decide +kernel
def t189579 : CertTree := (.conflictDup 3 5 6 10)
theorem t189579_ok : checkTreeNode 11 72 13 [1,0,5,10,11,8,12,2,4,3] [] [] t189579 = true := by
  decide +kernel
def t189578 : CertTree := (.advance 0 2 t210824)
theorem t189578_ok : checkTreeNode 11 72 13 [1,12,5,10,11,8,0,2,4,3] [] [] t189578 = true := by
  dsimp only [t189578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210824_ok]
  decide +kernel
def t189577 : CertTree := (.dual 10000 [(1111,p 0x2a51cc1ce5122082),(1667,p 0x1884)] [])
theorem t189577_ok : checkTreeNode 11 72 13 [1,0,5,10,11,8,0,2,4,3] [12] [] t189577 = true := by
  decide +kernel
def t189576 : CertTree := (.conflictDup 4 6 6 9)
theorem t189576_ok : checkTreeNode 11 72 13 [1,0,5,11,8,10,12,2,4,3] [] [] t189576 = true := by
  decide +kernel
def t189575 : CertTree := (.conflictDup 0 3 4 6)
theorem t189575_ok : checkTreeNode 11 72 13 [1,12,5,11,8,10,0,2,4,3] [] [] t189575 = true := by
  decide +kernel
def t189574 : CertTree := (.dual 10002 [(833,p 0x1524e6122082),(834,p 0x1320e6122082)] [])
theorem t189574_ok : checkTreeNode 11 72 13 [1,0,5,11,8,10,0,2,4,3] [12] [] t189574 = true := by
  decide +kernel
def t189573 : CertTree := (.branch false t210821 [(3,t210822),(6,t210823)])
theorem t189573_ok : checkTreeNode 11 72 13 [1,11,5,0,8,10,0,2,4,3] [] [] t189573 = true := by
  dsimp only [t189573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210821_ok,t210822_ok,t210823_ok]
  decide +kernel
def t189572 : CertTree := (.conflictDup 3 5 6 9)
theorem t189572_ok : checkTreeNode 11 72 13 [1,0,5,10,8,11,12,2,4,3] [] [] t189572 = true := by
  decide +kernel
def t189571 : CertTree := (.conflictDup 0 3 3 5)
theorem t189571_ok : checkTreeNode 11 72 13 [1,12,5,10,8,11,0,2,4,3] [] [] t189571 = true := by
  decide +kernel
def t189570 : CertTree := (.dual 10000 [(833,p 0x2a49cc24e5162882),(834,p 0x20e70e1882)] [])
theorem t189570_ok : checkTreeNode 11 72 13 [1,0,5,10,8,11,0,2,4,3] [12] [] t189570 = true := by
  decide +kernel
def t189569 : CertTree := (.conflictDup 4 6 6 10)
theorem t189569_ok : checkTreeNode 11 72 13 [1,0,5,8,11,10,12,2,4,3] [] [] t189569 = true := by
  decide +kernel
def t189568 : CertTree := (.conflictDup 0 2 2 4)
theorem t189568_ok : checkTreeNode 11 72 13 [1,12,5,8,11,10,0,2,4,3] [] [] t189568 = true := by
  decide +kernel
def t189567 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189567_ok : checkTreeNode 11 72 13 [1,0,5,8,11,10,0,2,4,3] [12] [] t189567 = true := by
  decide +kernel
def t189566 : CertTree := (.conflictDup 4 6 6 10)
theorem t189566_ok : checkTreeNode 11 72 13 [1,0,5,8,10,11,12,2,4,3] [] [] t189566 = true := by
  decide +kernel
def t189565 : CertTree := (.conflictDup 0 3 3 5)
theorem t189565_ok : checkTreeNode 11 72 13 [1,12,5,8,10,11,0,2,4,3] [] [] t189565 = true := by
  decide +kernel
def t189564 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t189564_ok : checkTreeNode 11 72 13 [1,0,5,8,10,11,0,2,4,3] [12] [] t189564 = true := by
  decide +kernel
def t189563 : CertTree := (.conflictDup 3 6 6 9)
theorem t189563_ok : checkTreeNode 11 72 13 [1,0,11,6,9,4,12,2,5,3] [] [] t189563 = true := by
  decide +kernel
def t189562 : CertTree := (.conflictDup 0 2 4 6)
theorem t189562_ok : checkTreeNode 11 72 13 [1,12,11,6,9,4,0,2,5,3] [] [] t189562 = true := by
  decide +kernel
def t189561 : CertTree := (.dual 10004 [(78,p 0x54a39849ca24e41a2882),(310,p 0x2a49cc1ce5122082),(620,p 0x1524e6122082),(310,p 0x1520e6122082),(232,p 0x1ce70a1082),(698,p 0xa1082)] [])
theorem t189561_ok : checkTreeNode 11 72 13 [1,0,11,6,9,4,0,2,5,3] [12] [] t189561 = true := by
  decide +kernel
def t189560 : CertTree := (.advance 4 6 t210820)
theorem t189560_ok : checkTreeNode 11 72 13 [1,11,0,6,9,4,0,2,5,3] [] [] t189560 = true := by
  dsimp only [t189560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210820_ok]
  decide +kernel
def t189559 : CertTree := (.branch false t210817 [(4,t210818),(6,t210819)])
theorem t189559_ok : checkTreeNode 11 72 13 [1,11,9,6,0,4,0,2,5,3] [] [] t189559 = true := by
  dsimp only [t189559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210817_ok,t210818_ok,t210819_ok]
  decide +kernel
def t189558 : CertTree := (.conflictDup 2 5 5 10)
theorem t189558_ok : checkTreeNode 11 72 13 [1,0,6,11,9,4,12,2,5,3] [] [] t189558 = true := by
  decide +kernel
def t189557 : CertTree := (.conflictDup 0 2 4 6)
theorem t189557_ok : checkTreeNode 11 72 13 [1,12,6,11,9,4,0,2,5,3] [] [] t189557 = true := by
  decide +kernel
def t189556 : CertTree := (.dual 10000 [(1111,p 0x2a51cc1ce5122082),(1667,p 0x1884)] [])
theorem t189556_ok : checkTreeNode 11 72 13 [1,0,6,11,9,4,0,2,5,3] [12] [] t189556 = true := by
  decide +kernel
def t189555 : CertTree := (.advance 4 6 t210816)
theorem t189555_ok : checkTreeNode 11 72 13 [1,11,6,0,9,4,0,2,5,3] [] [] t189555 = true := by
  dsimp only [t189555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210816_ok]
  decide +kernel
def t189554 : CertTree := (.branch false t210813 [(4,t210814),(6,t210815)])
theorem t189554_ok : checkTreeNode 11 72 13 [1,11,6,9,0,4,0,2,5,3] [] [] t189554 = true := by
  dsimp only [t189554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210813_ok,t210814_ok,t210815_ok]
  decide +kernel
def t159537 : CertTree := (.branch false t189600 [(1,t189601),(3,t189602)])
theorem t159537_ok : checkTreeNode 11 72 12 [1,0,8,0,5,10,11,2,4,3] [] [] t159537 = true := by
  dsimp only [t159537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189600_ok,t189601_ok,t189602_ok]
  decide +kernel
def t159536 : CertTree := (.branch false t189597 [(1,t189598),(6,t189599)])
theorem t159536_ok : checkTreeNode 11 72 12 [1,0,8,11,5,10,0,2,4,3] [] [] t159536 = true := by
  dsimp only [t159536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189597_ok,t189598_ok,t189599_ok]
  decide +kernel
def t159535 : CertTree := (.advance 0 2 t189596)
theorem t159535_ok : checkTreeNode 11 72 12 [1,11,8,0,5,10,0,2,4,3] [] [] t159535 = true := by
  dsimp only [t159535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189596_ok]
  decide +kernel
def t159534 : CertTree := (.dual 16 [(1,p 0x1524e612728d1883162882),(2,p 0x49ce14840e1082),(1,p 0x14840a1082)] [])
theorem t159534_ok : checkTreeNode 11 72 12 [1,0,8,0,5,10,0,2,4,3] [11] [] t159534 = true := by
  decide +kernel
def t159533 : CertTree := (.dual 2 [(1,p 0xd18c50a1082)] [])
theorem t159533_ok : checkTreeNode 11 72 12 [1,0,8,10,5,0,11,2,4,3] [] [] t159533 = true := by
  decide +kernel
def t159532 : CertTree := (.branch false t189593 [(1,t189594),(6,t189595)])
theorem t159532_ok : checkTreeNode 11 72 12 [1,0,8,10,5,11,0,2,4,3] [] [] t159532 = true := by
  dsimp only [t159532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189593_ok,t189594_ok,t189595_ok]
  decide +kernel
def t159531 : CertTree := (.advance 0 2 t189592)
theorem t159531_ok : checkTreeNode 11 72 12 [1,11,8,10,5,0,0,2,4,3] [] [] t159531 = true := by
  dsimp only [t159531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189592_ok]
  decide +kernel
def t159530 : CertTree := (.dual 16 [(1,p 0x154c9314318818c3162882),(2,p 0x4cd18c50e1082),(1,p 0xd18c50a1082)] [])
theorem t159530_ok : checkTreeNode 11 72 12 [1,0,8,10,5,0,0,2,4,3] [11] [] t159530 = true := by
  decide +kernel
def t159529 : CertTree := (.dual 2 [(1,p 0x48a1082)] [])
theorem t159529_ok : checkTreeNode 11 72 12 [1,0,0,5,10,8,11,2,4,3] [] [] t159529 = true := by
  decide +kernel
def t159528 : CertTree := (.branch false t189589 [(1,t189590),(6,t189591)])
theorem t159528_ok : checkTreeNode 11 72 12 [1,0,11,5,10,8,0,2,4,3] [] [] t159528 = true := by
  dsimp only [t159528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189589_ok,t189590_ok,t189591_ok]
  decide +kernel
def t159527 : CertTree := (.advance 0 2 t189588)
theorem t159527_ok : checkTreeNode 11 72 12 [1,11,0,5,10,8,0,2,4,3] [] [] t159527 = true := by
  dsimp only [t159527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189588_ok]
  decide +kernel
def t159526 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t159526_ok : checkTreeNode 11 72 12 [1,0,0,5,10,8,0,2,4,3] [11] [] t159526 = true := by
  decide +kernel
def t159525 : CertTree := (.dual 4 [(1,p 0xd14a40a1082),(1,p 0x14a50a1082)] [])
theorem t159525_ok : checkTreeNode 11 72 12 [1,0,10,5,0,8,11,2,4,3] [] [] t159525 = true := by
  decide +kernel
def t159524 : CertTree := (.branch false t189585 [(1,t189586),(6,t189587)])
theorem t159524_ok : checkTreeNode 11 72 12 [1,0,10,5,11,8,0,2,4,3] [] [] t159524 = true := by
  dsimp only [t159524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189585_ok,t189586_ok,t189587_ok]
  decide +kernel
def t159523 : CertTree := (.advance 0 2 t189584)
theorem t159523_ok : checkTreeNode 11 72 12 [1,11,10,5,0,8,0,2,4,3] [] [] t159523 = true := by
  dsimp only [t159523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189584_ok]
  decide +kernel
def t159522 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t159522_ok : checkTreeNode 11 72 12 [1,0,10,5,0,8,0,2,4,3] [11] [] t159522 = true := by
  decide +kernel
def t159521 : CertTree := (.dual 4 [(1,p 0xb10830e1882)] [])
theorem t159521_ok : checkTreeNode 11 72 12 [1,0,5,0,10,8,11,2,4,3] [] [] t159521 = true := by
  decide +kernel
def t159520 : CertTree := (.branch false t189581 [(1,t189582),(6,t189583)])
theorem t159520_ok : checkTreeNode 11 72 12 [1,0,5,11,10,8,0,2,4,3] [] [] t159520 = true := by
  dsimp only [t159520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189581_ok,t189582_ok,t189583_ok]
  decide +kernel
def t159519 : CertTree := (.advance 0 2 t189580)
theorem t159519_ok : checkTreeNode 11 72 12 [1,11,5,0,10,8,0,2,4,3] [] [] t159519 = true := by
  dsimp only [t159519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189580_ok]
  decide +kernel
def t159518 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t159518_ok : checkTreeNode 11 72 12 [1,0,5,0,10,8,0,2,4,3] [11] [] t159518 = true := by
  decide +kernel
def t159517 : CertTree := (.dual 10002 [(417,p 0x1a314818a3122082),(1458,p 0x1a294814a30e1882),(417,p 0x18a50e1882),(833,p 0x294a)] [])
theorem t159517_ok : checkTreeNode 11 72 12 [1,0,5,10,0,8,11,2,4,3] [] [] t159517 = true := by
  decide +kernel
def t159516 : CertTree := (.branch false t189577 [(1,t189578),(6,t189579)])
theorem t159516_ok : checkTreeNode 11 72 12 [1,0,5,10,11,8,0,2,4,3] [] [] t159516 = true := by
  dsimp only [t159516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189577_ok,t189578_ok,t189579_ok]
  decide +kernel
def t159515 : CertTree := (.dual 2 [(1,p 0x839c294a),(1,p 0x294a)] [])
theorem t159515_ok : checkTreeNode 11 72 12 [1,11,5,10,0,8,0,2,4,3] [] [] t159515 = true := by
  decide +kernel
def t159514 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t159514_ok : checkTreeNode 11 72 12 [1,0,5,10,0,8,0,2,4,3] [11] [] t159514 = true := by
  decide +kernel
def t159513 : CertTree := (.dual 4 [(1,p 0xb10830e1882)] [])
theorem t159513_ok : checkTreeNode 11 72 12 [1,0,5,0,8,10,11,2,4,3] [] [] t159513 = true := by
  decide +kernel
def t159512 : CertTree := (.branch false t189574 [(1,t189575),(6,t189576)])
theorem t159512_ok : checkTreeNode 11 72 12 [1,0,5,11,8,10,0,2,4,3] [] [] t159512 = true := by
  dsimp only [t159512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189574_ok,t189575_ok,t189576_ok]
  decide +kernel
def t159511 : CertTree := (.advance 0 2 t189573)
theorem t159511_ok : checkTreeNode 11 72 12 [1,11,5,0,8,10,0,2,4,3] [] [] t159511 = true := by
  dsimp only [t159511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189573_ok]
  decide +kernel
def t159510 : CertTree := (.dual 10002 [(417,p 0xa92730d1883122082),(625,p 0xa90730b14830e1882),(833,p 0x12738b14830e1882),(417,p 0x10738910830e1882)] [])
theorem t159510_ok : checkTreeNode 11 72 12 [1,0,5,0,8,10,0,2,4,3] [11] [] t159510 = true := by
  decide +kernel
def t159509 : CertTree := (.dual 4 [(1,p 0xf18c50e1882)] [])
theorem t159509_ok : checkTreeNode 11 72 12 [1,0,5,10,8,0,11,2,4,3] [] [] t159509 = true := by
  decide +kernel
def t159508 : CertTree := (.branch false t189570 [(1,t189571),(6,t189572)])
theorem t159508_ok : checkTreeNode 11 72 12 [1,0,5,10,8,11,0,2,4,3] [] [] t159508 = true := by
  dsimp only [t159508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189570_ok,t189571_ok,t189572_ok]
  decide +kernel
def t159507 : CertTree := (.dual 2 [(1,p 0x89a318a)] [])
theorem t159507_ok : checkTreeNode 11 72 12 [1,11,5,10,8,0,0,2,4,3] [] [] t159507 = true := by
  decide +kernel
def t159506 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t159506_ok : checkTreeNode 11 72 12 [1,0,5,10,8,0,0,2,4,3] [11] [] t159506 = true := by
  decide +kernel
def t159505 : CertTree := (.conflictDup 2 4 6 8)
theorem t159505_ok : checkTreeNode 11 72 12 [1,0,5,8,0,10,11,2,4,3] [] [] t159505 = true := by
  decide +kernel
def t159504 : CertTree := (.branch false t189567 [(1,t189568),(6,t189569)])
theorem t159504_ok : checkTreeNode 11 72 12 [1,0,5,8,11,10,0,2,4,3] [] [] t159504 = true := by
  dsimp only [t159504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189567_ok,t189568_ok,t189569_ok]
  decide +kernel
def t159503 : CertTree := (.dual 2 [(1,p 0x20e7162948)] [])
theorem t159503_ok : checkTreeNode 11 72 12 [1,11,5,8,0,10,0,2,4,3] [] [] t159503 = true := by
  decide +kernel
def t159502 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t159502_ok : checkTreeNode 11 72 12 [1,0,5,8,0,10,0,2,4,3] [11] [] t159502 = true := by
  decide +kernel
def t159501 : CertTree := (.conflictDup 2 4 6 8)
theorem t159501_ok : checkTreeNode 11 72 12 [1,0,5,8,10,0,11,2,4,3] [] [] t159501 = true := by
  decide +kernel
def t159500 : CertTree := (.branch false t189564 [(1,t189565),(6,t189566)])
theorem t159500_ok : checkTreeNode 11 72 12 [1,0,5,8,10,11,0,2,4,3] [] [] t159500 = true := by
  dsimp only [t159500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189564_ok,t189565_ok,t189566_ok]
  decide +kernel
def t159499 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t159499_ok : checkTreeNode 11 72 12 [1,11,5,8,10,0,0,2,4,3] [] [] t159499 = true := by
  decide +kernel
def t159498 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t159498_ok : checkTreeNode 11 72 12 [1,0,5,8,10,0,0,2,4,3] [11] [] t159498 = true := by
  decide +kernel
def t159455 : CertTree := (.conflictDup 4 6 6 8)
theorem t159455_ok : checkTreeNode 11 72 12 [1,0,0,6,9,4,11,2,5,3] [] [] t159455 = true := by
  decide +kernel
def t159454 : CertTree := (.branch false t189561 [(1,t189562),(6,t189563)])
theorem t159454_ok : checkTreeNode 11 72 12 [1,0,11,6,9,4,0,2,5,3] [] [] t159454 = true := by
  dsimp only [t159454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189561_ok,t189562_ok,t189563_ok]
  decide +kernel
def t159453 : CertTree := (.advance 0 2 t189560)
theorem t159453_ok : checkTreeNode 11 72 12 [1,11,0,6,9,4,0,2,5,3] [] [] t159453 = true := by
  dsimp only [t159453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189560_ok]
  decide +kernel
def t159452 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t159452_ok : checkTreeNode 11 72 12 [1,0,0,6,9,4,0,2,5,3] [11] [] t159452 = true := by
  decide +kernel
def t159451 : CertTree := (.conflictDup 2 4 5 7)
theorem t159451_ok : checkTreeNode 11 72 12 [1,0,9,6,0,4,11,2,5,3] [] [] t159451 = true := by
  decide +kernel
def t159450 : CertTree := (.conflictDup 2 4 4 6)
theorem t159450_ok : checkTreeNode 11 72 12 [1,0,9,6,11,4,0,2,5,3] [] [] t159450 = true := by
  decide +kernel
def t159449 : CertTree := (.advance 0 2 t189559)
theorem t159449_ok : checkTreeNode 11 72 12 [1,11,9,6,0,4,0,2,5,3] [] [] t159449 = true := by
  dsimp only [t159449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189559_ok]
  decide +kernel
def t159448 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t159448_ok : checkTreeNode 11 72 12 [1,0,9,6,0,4,0,2,5,3] [11] [] t159448 = true := by
  decide +kernel
def t159447 : CertTree := (.conflictDup 4 6 6 8)
theorem t159447_ok : checkTreeNode 11 72 12 [1,0,6,0,9,4,11,2,5,3] [] [] t159447 = true := by
  decide +kernel
def t159446 : CertTree := (.branch false t189556 [(1,t189557),(6,t189558)])
theorem t159446_ok : checkTreeNode 11 72 12 [1,0,6,11,9,4,0,2,5,3] [] [] t159446 = true := by
  dsimp only [t159446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189556_ok,t189557_ok,t189558_ok]
  decide +kernel
def t159445 : CertTree := (.advance 0 2 t189555)
theorem t159445_ok : checkTreeNode 11 72 12 [1,11,6,0,9,4,0,2,5,3] [] [] t159445 = true := by
  dsimp only [t159445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189555_ok]
  decide +kernel
def t159444 : CertTree := (.dual 8 [(1,p 0x1520e60e728d1483122082),(1,p 0x39ce10840a1082)] [])
theorem t159444_ok : checkTreeNode 11 72 12 [1,0,6,0,9,4,0,2,5,3] [11] [] t159444 = true := by
  decide +kernel
def t159443 : CertTree := (.conflictDup 2 4 5 7)
theorem t159443_ok : checkTreeNode 11 72 12 [1,0,6,9,0,4,11,2,5,3] [] [] t159443 = true := by
  decide +kernel
def t159442 : CertTree := (.conflictDup 2 4 4 6)
theorem t159442_ok : checkTreeNode 11 72 12 [1,0,6,9,11,4,0,2,5,3] [] [] t159442 = true := by
  decide +kernel
def t159441 : CertTree := (.advance 0 2 t189554)
theorem t159441_ok : checkTreeNode 11 72 12 [1,11,6,9,0,4,0,2,5,3] [] [] t159441 = true := by
  dsimp only [t159441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189554_ok]
  decide +kernel
def t159440 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t159440_ok : checkTreeNode 11 72 12 [1,0,6,9,0,4,0,2,5,3] [11] [] t159440 = true := by
  decide +kernel
def t123124 : CertTree := (.dual 2 [(1,p 0x1a318a14840a1082)] [])
theorem t123124_ok : checkTreeNode 11 72 11 [1,0,8,0,5,0,10,2,4,3] [] [] t123124 = true := by
  decide +kernel
def t123123 : CertTree := (.branch false t159534 [(1,t159535),(3,t159536),(6,t159537)])
theorem t123123_ok : checkTreeNode 11 72 11 [1,0,8,0,5,10,0,2,4,3] [] [] t123123 = true := by
  dsimp only [t123123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159534_ok,t159535_ok,t159536_ok,t159537_ok]
  decide +kernel
def t123122 : CertTree := (.branch false t159530 [(1,t159531),(5,t159532),(6,t159533)])
theorem t123122_ok : checkTreeNode 11 72 11 [1,0,8,10,5,0,0,2,4,3] [] [] t123122 = true := by
  dsimp only [t123122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159530_ok,t159531_ok,t159532_ok,t159533_ok]
  decide +kernel
def t123121 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t123121_ok : checkTreeNode 11 72 11 [1,10,8,0,5,0,0,2,4,3] [] [] t123121 = true := by
  decide +kernel
def t123120 : CertTree := (.dual 16 [(1,p 0x2a992628d1883162882),(2,p 0x99a318a14840e1082),(1,p 0x1a318a14840a1082)] [])
theorem t123120_ok : checkTreeNode 11 72 11 [1,0,8,0,5,0,0,2,4,3] [10] [] t123120 = true := by
  decide +kernel
def t123119 : CertTree := (.dual 4 [(1,p 0x34529048a1082),(1,p 0x529438a1082)] [])
theorem t123119_ok : checkTreeNode 11 72 11 [1,0,0,5,0,8,10,2,4,3] [] [] t123119 = true := by
  decide +kernel
def t123118 : CertTree := (.branch false t159526 [(1,t159527),(2,t159528),(6,t159529)])
theorem t123118_ok : checkTreeNode 11 72 11 [1,0,0,5,10,8,0,2,4,3] [] [] t123118 = true := by
  dsimp only [t123118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159526_ok,t159527_ok,t159528_ok,t159529_ok]
  decide +kernel
def t123117 : CertTree := (.branch false t159522 [(1,t159523),(4,t159524),(6,t159525)])
theorem t123117_ok : checkTreeNode 11 72 11 [1,0,10,5,0,8,0,2,4,3] [] [] t123117 = true := by
  dsimp only [t123117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159522_ok,t159523_ok,t159524_ok,t159525_ok]
  decide +kernel
def t123116 : CertTree := (.dual 2 [(1,p 0x10738529418c6),(1,p 0x529418c6)] [])
theorem t123116_ok : checkTreeNode 11 72 11 [1,10,0,5,0,8,0,2,4,3] [] [] t123116 = true := by
  decide +kernel
def t123115 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t123115_ok : checkTreeNode 11 72 11 [1,0,0,5,0,8,0,2,4,3] [10] [] t123115 = true := by
  decide +kernel
def t123114 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t123114_ok : checkTreeNode 11 72 11 [1,0,5,0,0,8,10,2,4,3] [] [] t123114 = true := by
  decide +kernel
def t123113 : CertTree := (.branch false t159518 [(1,t159519),(3,t159520),(6,t159521)])
theorem t123113_ok : checkTreeNode 11 72 11 [1,0,5,0,10,8,0,2,4,3] [] [] t123113 = true := by
  dsimp only [t123113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159518_ok,t159519_ok,t159520_ok,t159521_ok]
  decide +kernel
def t123112 : CertTree := (.branch false t159514 [(1,t159515),(4,t159516),(6,t159517)])
theorem t123112_ok : checkTreeNode 11 72 11 [1,0,5,10,0,8,0,2,4,3] [] [] t123112 = true := by
  dsimp only [t123112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159514_ok,t159515_ok,t159516_ok,t159517_ok]
  decide +kernel
def t123111 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t123111_ok : checkTreeNode 11 72 11 [1,10,5,0,0,8,0,2,4,3] [] [] t123111 = true := by
  decide +kernel
def t123110 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t123110_ok : checkTreeNode 11 72 11 [1,0,5,0,0,8,0,2,4,3] [10] [] t123110 = true := by
  decide +kernel
def t123109 : CertTree := (.dual 4 [(1,p 0x88c628b14830e1882)] [])
theorem t123109_ok : checkTreeNode 11 72 11 [1,0,5,0,8,0,10,2,4,3] [] [] t123109 = true := by
  decide +kernel
def t123108 : CertTree := (.branch false t159510 [(1,t159511),(3,t159512),(6,t159513)])
theorem t123108_ok : checkTreeNode 11 72 11 [1,0,5,0,8,10,0,2,4,3] [] [] t123108 = true := by
  dsimp only [t123108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159510_ok,t159511_ok,t159512_ok,t159513_ok]
  decide +kernel
def t123107 : CertTree := (.branch false t159506 [(1,t159507),(5,t159508),(6,t159509)])
theorem t123107_ok : checkTreeNode 11 72 11 [1,0,5,10,8,0,0,2,4,3] [] [] t123107 = true := by
  dsimp only [t123107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159506_ok,t159507_ok,t159508_ok,t159509_ok]
  decide +kernel
def t123106 : CertTree := (.dual 2 [(1,p 0x1118c6122106)] [])
theorem t123106_ok : checkTreeNode 11 72 11 [1,10,5,0,8,0,0,2,4,3] [] [] t123106 = true := by
  decide +kernel
def t123105 : CertTree := (.dual 10002 [(417,p 0x2a98c628d1883122082),(625,p 0x2a88c628b14830e1882),(833,p 0x2668c628b14830e1882),(417,p 0x2268c628910830e1882),(2083,p 0x318c)] [])
theorem t123105_ok : checkTreeNode 11 72 11 [1,0,5,0,8,0,0,2,4,3] [10] [] t123105 = true := by
  decide +kernel
def t123104 : CertTree := (.dual 2 [(1,p 0xd14a50a1082)] [])
theorem t123104_ok : checkTreeNode 11 72 11 [1,0,5,8,0,0,10,2,4,3] [] [] t123104 = true := by
  decide +kernel
def t123103 : CertTree := (.branch false t159502 [(1,t159503),(4,t159504),(6,t159505)])
theorem t123103_ok : checkTreeNode 11 72 11 [1,0,5,8,0,10,0,2,4,3] [] [] t123103 = true := by
  dsimp only [t123103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159502_ok,t159503_ok,t159504_ok,t159505_ok]
  decide +kernel
def t123102 : CertTree := (.branch false t159498 [(1,t159499),(5,t159500),(6,t159501)])
theorem t123102_ok : checkTreeNode 11 72 11 [1,0,5,8,10,0,0,2,4,3] [] [] t123102 = true := by
  dsimp only [t123102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159498_ok,t159499_ok,t159500_ok,t159501_ok]
  decide +kernel
def t123101 : CertTree := (.dual 1 [(1,p 0x79a294a)] [])
theorem t123101_ok : checkTreeNode 11 72 11 [1,10,5,8,0,0,0,2,4,3] [] [] t123101 = true := by
  decide +kernel
def t123100 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t123100_ok : checkTreeNode 11 72 11 [1,0,5,8,0,0,0,2,4,3] [10] [] t123100 = true := by
  decide +kernel
def t123041 : CertTree := (.branch false t159452 [(1,t159453),(2,t159454),(6,t159455)])
theorem t123041_ok : checkTreeNode 11 72 11 [1,0,0,6,9,4,0,2,5,3] [] [] t123041 = true := by
  dsimp only [t123041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159452_ok,t159453_ok,t159454_ok,t159455_ok]
  decide +kernel
def t123040 : CertTree := (.branch false t159448 [(1,t159449),(4,t159450),(6,t159451)])
theorem t123040_ok : checkTreeNode 11 72 11 [1,0,9,6,0,4,0,2,5,3] [] [] t123040 = true := by
  dsimp only [t123040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159448_ok,t159449_ok,t159450_ok,t159451_ok]
  decide +kernel
def t123039 : CertTree := (.branch false t159444 [(1,t159445),(3,t159446),(6,t159447)])
theorem t123039_ok : checkTreeNode 11 72 11 [1,0,6,0,9,4,0,2,5,3] [] [] t123039 = true := by
  dsimp only [t123039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159444_ok,t159445_ok,t159446_ok,t159447_ok]
  decide +kernel
def t123038 : CertTree := (.branch false t159440 [(1,t159441),(4,t159442),(6,t159443)])
theorem t123038_ok : checkTreeNode 11 72 11 [1,0,6,9,0,4,0,2,5,3] [] [] t123038 = true := by
  dsimp only [t123038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159440_ok,t159441_ok,t159442_ok,t159443_ok]
  decide +kernel
def t84487 : CertTree := (.branch false t123120 [(1,t123121),(3,t123122),(5,t123123),(6,t123124)])
theorem t84487_ok : checkTreeNode 11 72 10 [1,0,8,0,5,0,0,2,4,3] [] [] t84487 = true := by
  dsimp only [t84487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123120_ok,t123121_ok,t123122_ok,t123123_ok,t123124_ok]
  decide +kernel
def t84486 : CertTree := (.branch false t123115 [(1,t123116),(2,t123117),(4,t123118),(6,t123119)])
theorem t84486_ok : checkTreeNode 11 72 10 [1,0,0,5,0,8,0,2,4,3] [] [] t84486 = true := by
  dsimp only [t84486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123115_ok,t123116_ok,t123117_ok,t123118_ok,t123119_ok]
  decide +kernel
def t84485 : CertTree := (.branch false t123110 [(1,t123111),(3,t123112),(4,t123113),(6,t123114)])
theorem t84485_ok : checkTreeNode 11 72 10 [1,0,5,0,0,8,0,2,4,3] [] [] t84485 = true := by
  dsimp only [t84485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123110_ok,t123111_ok,t123112_ok,t123113_ok,t123114_ok]
  decide +kernel
def t84484 : CertTree := (.branch false t123105 [(1,t123106),(3,t123107),(5,t123108),(6,t123109)])
theorem t84484_ok : checkTreeNode 11 72 10 [1,0,5,0,8,0,0,2,4,3] [] [] t84484 = true := by
  dsimp only [t84484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123105_ok,t123106_ok,t123107_ok,t123108_ok,t123109_ok]
  decide +kernel
def t84483 : CertTree := (.branch false t123100 [(1,t123101),(4,t123102),(5,t123103),(6,t123104)])
theorem t84483_ok : checkTreeNode 11 72 10 [1,0,5,8,0,0,0,2,4,3] [] [] t84483 = true := by
  dsimp only [t84483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123100_ok,t123101_ok,t123102_ok,t123103_ok,t123104_ok]
  decide +kernel
def t84437 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c629048e1882)] [])
theorem t84437_ok : checkTreeNode 11 72 10 [1,0,0,6,0,4,9,2,5,3] [] [] t84437 = true := by
  decide +kernel
def t84436 : CertTree := (.advance 7 10 t123041)
theorem t84436_ok : checkTreeNode 11 72 10 [1,0,0,6,9,4,0,2,5,3] [] [] t84436 = true := by
  dsimp only [t84436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123041_ok]
  decide +kernel
def t84435 : CertTree := (.advance 7 10 t123040)
theorem t84435_ok : checkTreeNode 11 72 10 [1,0,9,6,0,4,0,2,5,3] [] [] t84435 = true := by
  dsimp only [t84435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123040_ok]
  decide +kernel
def t84434 : CertTree := (.conflictDup 0 2 7 10)
theorem t84434_ok : checkTreeNode 11 72 10 [1,9,0,6,0,4,0,2,5,3] [] [] t84434 = true := by
  decide +kernel
def t84433 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t84433_ok : checkTreeNode 11 72 10 [1,0,0,6,0,4,0,2,5,3] [9] [] t84433 = true := by
  decide +kernel
def t84432 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t84432_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,9,2,5,3] [] [] t84432 = true := by
  decide +kernel
def t84431 : CertTree := (.advance 7 10 t123039)
theorem t84431_ok : checkTreeNode 11 72 10 [1,0,6,0,9,4,0,2,5,3] [] [] t84431 = true := by
  dsimp only [t84431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123039_ok]
  decide +kernel
def t84430 : CertTree := (.advance 7 10 t123038)
theorem t84430_ok : checkTreeNode 11 72 10 [1,0,6,9,0,4,0,2,5,3] [] [] t84430 = true := by
  dsimp only [t84430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123038_ok]
  decide +kernel
def t84429 : CertTree := (.conflictDup 0 2 7 10)
theorem t84429_ok : checkTreeNode 11 72 10 [1,9,6,0,0,4,0,2,5,3] [] [] t84429 = true := by
  decide +kernel
def t84428 : CertTree := (.dual 10002 [(417,p 0x2a49cc34d1883122082),(625,p 0x2a41cc34b14830e1882),(833,p 0x49ce34b14830e1882),(417,p 0x41ce34910830e1882),(833,p 0x294a)] [])
theorem t84428_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,0,2,5,3] [9] [] t84428 = true := by
  decide +kernel
def t50465 : CertTree := (.dual 2 [(1,p 0x18c61238a1082),(1,p 0x63182108)] [])
theorem t50465_ok : checkTreeNode 11 72 9 [1,0,0,0,5,0,8,2,4,3] [] [] t50465 = true := by
  decide +kernel
def t50464 : CertTree := (.dual 2 [(1,p 0x20e71638a1082),(1,p 0x18c6)] [])
theorem t50464_ok : checkTreeNode 11 72 9 [1,0,0,0,5,8,0,2,4,3] [] [] t50464 = true := by
  decide +kernel
def t50463 : CertTree := (.dual 2 [(1,p 0x1134631448a1082)] [])
theorem t50463_ok : checkTreeNode 11 72 9 [1,0,0,8,5,0,0,2,4,3] [] [] t50463 = true := by
  decide +kernel
def t50462 : CertTree := (.advance 7 10 t84487)
theorem t50462_ok : checkTreeNode 11 72 9 [1,0,8,0,5,0,0,2,4,3] [] [] t50462 = true := by
  dsimp only [t50462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84487_ok]
  decide +kernel
def t50461 : CertTree := (.conflictDup 0 2 7 10)
theorem t50461_ok : checkTreeNode 11 72 9 [1,8,0,0,5,0,0,2,4,3] [] [] t50461 = true := by
  decide +kernel
def t50460 : CertTree := (.dual 16 [(1,p 0x55324c51a6962882),(2,p 0x4cd18c51638e1082),(1,p 0xd18c51638a1082),(1,p 0x18c6)] [])
theorem t50460_ok : checkTreeNode 11 72 9 [1,0,0,0,5,0,0,2,4,3] [8] [] t50460 = true := by
  decide +kernel
def t50459 : CertTree := (.dual 2 [(1,p 0x34529438a1082),(1,p 0x1a294a)] [])
theorem t50459_ok : checkTreeNode 11 72 9 [1,0,0,5,0,0,8,2,4,3] [] [] t50459 = true := by
  decide +kernel
def t50458 : CertTree := (.advance 7 10 t84486)
theorem t50458_ok : checkTreeNode 11 72 9 [1,0,0,5,0,8,0,2,4,3] [] [] t50458 = true := by
  dsimp only [t50458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84486_ok]
  decide +kernel
def t50457 : CertTree := (.dual 2 [(1,p 0x1134631448a1082)] [])
theorem t50457_ok : checkTreeNode 11 72 9 [1,0,0,5,8,0,0,2,4,3] [] [] t50457 = true := by
  decide +kernel
def t50456 : CertTree := (.dual 2 [(1,p 0x1134b14a40a1082),(1,p 0x318c)] [])
theorem t50456_ok : checkTreeNode 11 72 9 [1,0,8,5,0,0,0,2,4,3] [] [] t50456 = true := by
  decide +kernel
def t50455 : CertTree := (.conflictDup 0 2 7 10)
theorem t50455_ok : checkTreeNode 11 72 9 [1,8,0,5,0,0,0,2,4,3] [] [] t50455 = true := by
  decide +kernel
def t50454 : CertTree := (.dual 10004 [(78,p 0x5554c929069a2882),(310,p 0x5533c62905922082),(620,p 0x5533462905922082),(310,p 0x5513462905922082),(232,p 0x3cd34629048a1082),(698,p 0x34b14a40a1082)] [])
theorem t50454_ok : checkTreeNode 11 72 9 [1,0,0,5,0,0,0,2,4,3] [8] [] t50454 = true := by
  decide +kernel
def t50453 : CertTree := (.dual 8 [(1,p 0x1134b10830a1082),(1,p 0xd2c910830a1082),(2,p 0x34b10840a1082),(1,p 0x6962108)] [])
theorem t50453_ok : checkTreeNode 11 72 9 [1,0,5,0,0,0,8,2,4,3] [] [] t50453 = true := by
  decide +kernel
def t50452 : CertTree := (.advance 7 10 t84485)
theorem t50452_ok : checkTreeNode 11 72 9 [1,0,5,0,0,8,0,2,4,3] [] [] t50452 = true := by
  dsimp only [t50452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84485_ok]
  decide +kernel
def t50451 : CertTree := (.advance 7 10 t84484)
theorem t50451_ok : checkTreeNode 11 72 9 [1,0,5,0,8,0,0,2,4,3] [] [] t50451 = true := by
  dsimp only [t50451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84484_ok]
  decide +kernel
def t50450 : CertTree := (.advance 7 10 t84483)
theorem t50450_ok : checkTreeNode 11 72 9 [1,0,5,8,0,0,0,2,4,3] [] [] t50450 = true := by
  dsimp only [t50450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84483_ok]
  decide +kernel
def t50449 : CertTree := (.conflictDup 0 2 7 10)
theorem t50449_ok : checkTreeNode 11 72 9 [1,8,5,0,0,0,0,2,4,3] [] [] t50449 = true := by
  decide +kernel
def t50448 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t50448_ok : checkTreeNode 11 72 9 [1,0,5,0,0,0,0,2,4,3] [8] [] t50448 = true := by
  decide +kernel
def t50409 : CertTree := (.branch false t84433 [(1,t84434),(2,t84435),(4,t84436),(6,t84437)])
theorem t50409_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,0,2,5,3] [] [] t50409 = true := by
  dsimp only [t50409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84433_ok,t84434_ok,t84435_ok,t84436_ok,t84437_ok]
  decide +kernel
def t50408 : CertTree := (.branch false t84428 [(1,t84429),(3,t84430),(4,t84431),(6,t84432)])
theorem t50408_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,0,2,5,3] [] [] t50408 = true := by
  dsimp only [t50408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84428_ok,t84429_ok,t84430_ok,t84431_ok,t84432_ok]
  decide +kernel
def t25867 : CertTree := (.branch false t50460 [(1,t50461),(2,t50462),(3,t50463),(5,t50464),(6,t50465)])
theorem t25867_ok : checkTreeNode 11 72 8 [1,0,0,0,5,0,0,2,4,3] [] [] t25867 = true := by
  dsimp only [t25867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50460_ok,t50461_ok,t50462_ok,t50463_ok,t50464_ok,t50465_ok]
  decide +kernel
def t25866 : CertTree := (.branch false t50454 [(1,t50455),(2,t50456),(4,t50457),(5,t50458),(6,t50459)])
theorem t25866_ok : checkTreeNode 11 72 8 [1,0,0,5,0,0,0,2,4,3] [] [] t25866 = true := by
  dsimp only [t25866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50454_ok,t50455_ok,t50456_ok,t50457_ok,t50458_ok,t50459_ok]
  decide +kernel
def t25865 : CertTree := (.branch false t50448 [(1,t50449),(3,t50450),(4,t50451),(5,t50452),(6,t50453)])
theorem t25865_ok : checkTreeNode 11 72 8 [1,0,5,0,0,0,0,2,4,3] [] [] t25865 = true := by
  dsimp only [t25865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50448_ok,t50449_ok,t50450_ok,t50451_ok,t50452_ok,t50453_ok]
  decide +kernel
def t25846 : CertTree := (.advance 8 10 t50409)
theorem t25846_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,2,5,3] [] [] t25846 = true := by
  dsimp only [t25846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50409_ok]
  decide +kernel
def t25845 : CertTree := (.advance 8 10 t50408)
theorem t25845_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,2,5,3] [] [] t25845 = true := by
  dsimp only [t25845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50408_ok]
  decide +kernel
def t10503 : CertTree := (.advance 8 10 t25867)
theorem t10503_ok : checkTreeNode 11 72 7 [1,0,0,0,5,0,0,2,4,3] [] [] t10503 = true := by
  dsimp only [t10503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25867_ok]
  decide +kernel
def t10502 : CertTree := (.advance 8 10 t25866)
theorem t10502_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,0,2,4,3] [] [] t10502 = true := by
  dsimp only [t10502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25866_ok]
  decide +kernel
def t10501 : CertTree := (.advance 8 10 t25865)
theorem t10501_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,0,2,4,3] [] [] t10501 = true := by
  dsimp only [t10501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25865_ok]
  decide +kernel
def t10497 : CertTree := (.conflictDup 6 8 8 10)
theorem t10497_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,6,2,5,3] [] [] t10497 = true := by
  decide +kernel
def t10496 : CertTree := (.conflictDup 4 6 7 10)
theorem t10496_ok : checkTreeNode 11 72 7 [1,0,0,0,6,4,0,2,5,3] [] [] t10496 = true := by
  decide +kernel
def t10495 : CertTree := (.advance 7 9 t25846)
theorem t10495_ok : checkTreeNode 11 72 7 [1,0,0,6,0,4,0,2,5,3] [] [] t10495 = true := by
  dsimp only [t10495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25846_ok]
  decide +kernel
def t10494 : CertTree := (.advance 7 9 t25845)
theorem t10494_ok : checkTreeNode 11 72 7 [1,0,6,0,0,4,0,2,5,3] [] [] t10494 = true := by
  dsimp only [t10494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25845_ok]
  decide +kernel
def t10493 : CertTree := (.conflictDup 0 2 7 9)
theorem t10493_ok : checkTreeNode 11 72 7 [1,6,0,0,0,4,0,2,5,3] [] [] t10493 = true := by
  decide +kernel
def t10492 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t10492_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,2,5,3] [6] [] t10492 = true := by
  decide +kernel
def t3301 : CertTree := (.advance 7 9 t10503)
theorem t3301_ok : checkTreeNode 11 72 6 [1,0,0,0,5,0,0,2,4,3] [] [] t3301 = true := by
  dsimp only [t3301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10503_ok]
  decide +kernel
def t3300 : CertTree := (.advance 7 9 t10502)
theorem t3300_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,0,2,4,3] [] [] t3300 = true := by
  dsimp only [t3300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10502_ok]
  decide +kernel
def t3299 : CertTree := (.advance 7 9 t10501)
theorem t3299_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,0,2,4,3] [] [] t3299 = true := by
  dsimp only [t3299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10501_ok]
  decide +kernel
def t3298 : CertTree := (.conflictDup 0 2 7 9)
theorem t3298_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,0,2,4,3] [] [] t3298 = true := by
  decide +kernel
def t3297 : CertTree := (.dual 30 [(1,p 0xaaa89e6962882),(2,p 0xaa279a5922082),(2,p 0x79e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t3297_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,0,2,4,3] [5] [] t3297 = true := by
  decide +kernel
def t3289 : CertTree := (.branch false t10492 [(1,t10493),(2,t10494),(3,t10495),(4,t10496),(6,t10497)])
theorem t3289_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,0,2,5,3] [] [] t3289 = true := by
  dsimp only [t3289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10492_ok,t10493_ok,t10494_ok,t10495_ok,t10496_ok,t10497_ok]
  decide +kernel
end Pure11L72
