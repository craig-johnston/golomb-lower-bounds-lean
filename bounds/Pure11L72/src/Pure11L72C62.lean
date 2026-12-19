import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t184794 : CertTree := (.conflictDup 4 6 6 8)
theorem t184794_ok : checkTreeNode 11 72 13 [1,0,2,4,7,12,10,9,5,3] [] [] t184794 = true := by
  decide +kernel
def t184793 : CertTree := (.conflictDup 1 3 7 9)
theorem t184793_ok : checkTreeNode 11 72 13 [1,12,2,4,7,0,10,9,5,3] [] [] t184793 = true := by
  decide +kernel
def t184792 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t184792_ok : checkTreeNode 11 72 13 [1,0,2,4,7,0,10,9,5,3] [12] [] t184792 = true := by
  decide +kernel
def t184791 : CertTree := (.conflictDup 4 6 6 8)
theorem t184791_ok : checkTreeNode 11 72 13 [1,0,2,4,7,12,9,10,5,3] [] [] t184791 = true := by
  decide +kernel
def t184790 : CertTree := (.conflictDup 1 4 7 10)
theorem t184790_ok : checkTreeNode 11 72 13 [1,12,2,4,7,0,9,10,5,3] [] [] t184790 = true := by
  decide +kernel
def t184789 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t184789_ok : checkTreeNode 11 72 13 [1,0,2,4,7,0,9,10,5,3] [12] [] t184789 = true := by
  decide +kernel
def t184788 : CertTree := (.conflictDup 2 6 6 8)
theorem t184788_ok : checkTreeNode 11 72 13 [1,0,2,4,7,9,12,10,5,3] [] [] t184788 = true := by
  decide +kernel
def t184787 : CertTree := (.conflictDup 1 4 7 10)
theorem t184787_ok : checkTreeNode 11 72 13 [1,12,2,4,7,9,0,10,5,3] [] [] t184787 = true := by
  decide +kernel
def t184786 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t184786_ok : checkTreeNode 11 72 13 [1,0,2,4,7,9,0,10,5,3] [12] [] t184786 = true := by
  decide +kernel
def t152826 : CertTree := (.conflictDup 3 5 7 10)
theorem t152826_ok : checkTreeNode 11 72 12 [1,0,2,4,11,10,9,7,5,3] [] [] t152826 = true := by
  decide +kernel
def t152825 : CertTree := (.conflictDup 0 2 7 9)
theorem t152825_ok : checkTreeNode 11 72 12 [1,11,2,4,0,10,9,7,5,3] [] [] t152825 = true := by
  decide +kernel
def t152824 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152824_ok : checkTreeNode 11 72 12 [1,0,2,4,0,10,9,7,5,3] [11] [] t152824 = true := by
  decide +kernel
def t152823 : CertTree := (.conflictDup 3 5 7 10)
theorem t152823_ok : checkTreeNode 11 72 12 [1,0,2,4,11,9,10,7,5,3] [] [] t152823 = true := by
  decide +kernel
def t152822 : CertTree := (.conflictDup 0 2 7 9)
theorem t152822_ok : checkTreeNode 11 72 12 [1,11,2,4,0,9,10,7,5,3] [] [] t152822 = true := by
  decide +kernel
def t152821 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152821_ok : checkTreeNode 11 72 12 [1,0,2,4,0,9,10,7,5,3] [11] [] t152821 = true := by
  decide +kernel
def t152820 : CertTree := (.conflictDup 3 6 6 9)
theorem t152820_ok : checkTreeNode 11 72 12 [1,0,2,4,10,9,11,7,5,3] [] [] t152820 = true := by
  decide +kernel
def t152819 : CertTree := (.conflictDup 0 2 7 9)
theorem t152819_ok : checkTreeNode 11 72 12 [1,11,2,4,10,9,0,7,5,3] [] [] t152819 = true := by
  decide +kernel
def t152818 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t152818_ok : checkTreeNode 11 72 12 [1,0,2,4,10,9,0,7,5,3] [11] [] t152818 = true := by
  decide +kernel
def t152817 : CertTree := (.conflictDup 3 5 7 9)
theorem t152817_ok : checkTreeNode 11 72 12 [1,0,2,4,11,9,7,10,5,3] [] [] t152817 = true := by
  decide +kernel
def t152816 : CertTree := (.conflictDup 0 4 7 10)
theorem t152816_ok : checkTreeNode 11 72 12 [1,11,2,4,0,9,7,10,5,3] [] [] t152816 = true := by
  decide +kernel
def t152815 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152815_ok : checkTreeNode 11 72 12 [1,0,2,4,0,9,7,10,5,3] [11] [] t152815 = true := by
  decide +kernel
def t152814 : CertTree := (.conflictDup 4 6 7 10)
theorem t152814_ok : checkTreeNode 11 72 12 [1,0,2,4,9,10,7,11,5,3] [] [] t152814 = true := by
  decide +kernel
def t152813 : CertTree := (.conflictDup 1 4 5 7)
theorem t152813_ok : checkTreeNode 11 72 12 [1,11,2,4,9,10,7,0,5,3] [] [] t152813 = true := by
  decide +kernel
def t152812 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t152812_ok : checkTreeNode 11 72 12 [1,0,2,4,9,10,7,0,5,3] [11] [] t152812 = true := by
  decide +kernel
def t152811 : CertTree := (.conflictDup 4 6 7 10)
theorem t152811_ok : checkTreeNode 11 72 12 [1,0,2,4,11,7,9,10,5,3] [] [] t152811 = true := by
  decide +kernel
def t152810 : CertTree := (.conflictDup 0 4 7 10)
theorem t152810_ok : checkTreeNode 11 72 12 [1,11,2,4,0,7,9,10,5,3] [] [] t152810 = true := by
  decide +kernel
def t152809 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152809_ok : checkTreeNode 11 72 12 [1,0,2,4,0,7,9,10,5,3] [11] [] t152809 = true := by
  decide +kernel
def t152808 : CertTree := (.conflictDup 4 6 7 9)
theorem t152808_ok : checkTreeNode 11 72 12 [1,0,2,4,9,7,10,11,5,3] [] [] t152808 = true := by
  decide +kernel
def t152807 : CertTree := (.conflictDup 1 4 5 7)
theorem t152807_ok : checkTreeNode 11 72 12 [1,11,2,4,9,7,10,0,5,3] [] [] t152807 = true := by
  decide +kernel
def t152806 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t152806_ok : checkTreeNode 11 72 12 [1,0,2,4,9,7,10,0,5,3] [11] [] t152806 = true := by
  decide +kernel
def t152805 : CertTree := (.branch false t184792 [(1,t184793),(5,t184794)])
theorem t152805_ok : checkTreeNode 11 72 12 [1,0,2,4,7,0,10,9,5,3] [] [] t152805 = true := by
  dsimp only [t152805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184792_ok,t184793_ok,t184794_ok]
  decide +kernel
def t152804 : CertTree := (.branch false t184789 [(1,t184790),(5,t184791)])
theorem t152804_ok : checkTreeNode 11 72 12 [1,0,2,4,7,0,9,10,5,3] [] [] t152804 = true := by
  dsimp only [t152804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184789_ok,t184790_ok,t184791_ok]
  decide +kernel
def t152803 : CertTree := (.branch false t184786 [(1,t184787),(6,t184788)])
theorem t152803_ok : checkTreeNode 11 72 12 [1,0,2,4,7,9,0,10,5,3] [] [] t152803 = true := by
  dsimp only [t152803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184786_ok,t184787_ok,t184788_ok]
  decide +kernel
def t152802 : CertTree := (.conflictDup 3 5 7 9)
theorem t152802_ok : checkTreeNode 11 72 12 [1,0,2,4,11,9,5,8,7,3] [] [] t152802 = true := by
  decide +kernel
def t152801 : CertTree := (.conflictDup 0 4 7 10)
theorem t152801_ok : checkTreeNode 11 72 12 [1,11,2,4,0,9,5,8,7,3] [] [] t152801 = true := by
  decide +kernel
def t152800 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152800_ok : checkTreeNode 11 72 12 [1,0,2,4,0,9,5,8,7,3] [11] [] t152800 = true := by
  decide +kernel
def t152799 : CertTree := (.conflictDup 4 6 7 10)
theorem t152799_ok : checkTreeNode 11 72 12 [1,0,2,4,11,8,5,9,7,3] [] [] t152799 = true := by
  decide +kernel
def t152798 : CertTree := (.conflictDup 0 3 6 8)
theorem t152798_ok : checkTreeNode 11 72 12 [1,11,2,4,0,8,5,9,7,3] [] [] t152798 = true := by
  decide +kernel
def t152797 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152797_ok : checkTreeNode 11 72 12 [1,0,2,4,0,8,5,9,7,3] [11] [] t152797 = true := by
  decide +kernel
def t152796 : CertTree := (.conflictDup 3 5 7 9)
theorem t152796_ok : checkTreeNode 11 72 12 [1,0,2,4,11,5,9,8,7,3] [] [] t152796 = true := by
  decide +kernel
def t152795 : CertTree := (.conflictDup 0 4 7 10)
theorem t152795_ok : checkTreeNode 11 72 12 [1,11,2,4,0,5,9,8,7,3] [] [] t152795 = true := by
  decide +kernel
def t152794 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152794_ok : checkTreeNode 11 72 12 [1,0,2,4,0,5,9,8,7,3] [11] [] t152794 = true := by
  decide +kernel
def t152793 : CertTree := (.conflictDup 4 6 7 9)
theorem t152793_ok : checkTreeNode 11 72 12 [1,0,2,4,11,5,8,9,7,3] [] [] t152793 = true := by
  decide +kernel
def t152792 : CertTree := (.conflictDup 1 4 6 8)
theorem t152792_ok : checkTreeNode 11 72 12 [1,11,2,4,0,5,8,9,7,3] [] [] t152792 = true := by
  decide +kernel
def t152791 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152791_ok : checkTreeNode 11 72 12 [1,0,2,4,0,5,8,9,7,3] [11] [] t152791 = true := by
  decide +kernel
def t114792 : CertTree := (.branch false t152824 [(1,t152825),(4,t152826)])
theorem t114792_ok : checkTreeNode 11 72 11 [1,0,2,4,0,10,9,7,5,3] [] [] t114792 = true := by
  dsimp only [t114792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152824_ok,t152825_ok,t152826_ok]
  decide +kernel
def t114791 : CertTree := (.conflictDup 2 5 6 8)
theorem t114791_ok : checkTreeNode 11 72 11 [1,0,2,4,10,0,9,7,5,3] [] [] t114791 = true := by
  decide +kernel
def t114790 : CertTree := (.conflictDup 1 3 7 9)
theorem t114790_ok : checkTreeNode 11 72 11 [1,10,2,4,0,0,9,7,5,3] [] [] t114790 = true := by
  decide +kernel
def t114789 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t114789_ok : checkTreeNode 11 72 11 [1,0,2,4,0,0,9,7,5,3] [10] [] t114789 = true := by
  decide +kernel
def t114788 : CertTree := (.branch false t152821 [(1,t152822),(4,t152823)])
theorem t114788_ok : checkTreeNode 11 72 11 [1,0,2,4,0,9,10,7,5,3] [] [] t114788 = true := by
  dsimp only [t114788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152821_ok,t152822_ok,t152823_ok]
  decide +kernel
def t114787 : CertTree := (.branch false t152818 [(1,t152819),(6,t152820)])
theorem t114787_ok : checkTreeNode 11 72 11 [1,0,2,4,10,9,0,7,5,3] [] [] t114787 = true := by
  dsimp only [t114787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152818_ok,t152819_ok,t152820_ok]
  decide +kernel
def t114786 : CertTree := (.conflictDup 1 3 7 9)
theorem t114786_ok : checkTreeNode 11 72 11 [1,10,2,4,0,9,0,7,5,3] [] [] t114786 = true := by
  decide +kernel
def t114785 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114785_ok : checkTreeNode 11 72 11 [1,0,2,4,0,9,0,7,5,3] [10] [] t114785 = true := by
  decide +kernel
def t114784 : CertTree := (.conflictDup 5 7 7 10)
theorem t114784_ok : checkTreeNode 11 72 11 [1,0,2,4,0,10,7,9,5,3] [] [] t114784 = true := by
  decide +kernel
def t114783 : CertTree := (.conflictDup 3 5 7 9)
theorem t114783_ok : checkTreeNode 11 72 11 [1,0,2,4,10,0,7,9,5,3] [] [] t114783 = true := by
  decide +kernel
def t114782 : CertTree := (.conflictDup 0 4 7 10)
theorem t114782_ok : checkTreeNode 11 72 11 [1,10,2,4,0,0,7,9,5,3] [] [] t114782 = true := by
  decide +kernel
def t114781 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t114781_ok : checkTreeNode 11 72 11 [1,0,2,4,0,0,7,9,5,3] [10] [] t114781 = true := by
  decide +kernel
def t114780 : CertTree := (.branch false t152815 [(1,t152816),(4,t152817)])
theorem t114780_ok : checkTreeNode 11 72 11 [1,0,2,4,0,9,7,10,5,3] [] [] t114780 = true := by
  dsimp only [t114780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152815_ok,t152816_ok,t152817_ok]
  decide +kernel
def t114779 : CertTree := (.conflictDup 2 5 5 7)
theorem t114779_ok : checkTreeNode 11 72 11 [1,0,2,4,10,9,7,0,5,3] [] [] t114779 = true := by
  decide +kernel
def t114778 : CertTree := (.conflictDup 1 4 5 7)
theorem t114778_ok : checkTreeNode 11 72 11 [1,10,2,4,0,9,7,0,5,3] [] [] t114778 = true := by
  decide +kernel
def t114777 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114777_ok : checkTreeNode 11 72 11 [1,0,2,4,0,9,7,0,5,3] [10] [] t114777 = true := by
  decide +kernel
def t114776 : CertTree := (.conflictDup 2 5 7 9)
theorem t114776_ok : checkTreeNode 11 72 11 [1,0,2,4,9,0,7,10,5,3] [] [] t114776 = true := by
  decide +kernel
def t114775 : CertTree := (.branch false t152812 [(1,t152813),(7,t152814)])
theorem t114775_ok : checkTreeNode 11 72 11 [1,0,2,4,9,10,7,0,5,3] [] [] t114775 = true := by
  dsimp only [t114775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152812_ok,t152813_ok,t152814_ok]
  decide +kernel
def t114774 : CertTree := (.conflictDup 0 3 3 5)
theorem t114774_ok : checkTreeNode 11 72 11 [1,10,2,4,9,0,7,0,5,3] [] [] t114774 = true := by
  decide +kernel
def t114773 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114773_ok : checkTreeNode 11 72 11 [1,0,2,4,9,0,7,0,5,3] [10] [] t114773 = true := by
  decide +kernel
def t114772 : CertTree := (.conflictDup 5 7 7 10)
theorem t114772_ok : checkTreeNode 11 72 11 [1,0,2,4,0,7,10,9,5,3] [] [] t114772 = true := by
  decide +kernel
def t114771 : CertTree := (.conflictDup 4 6 7 10)
theorem t114771_ok : checkTreeNode 11 72 11 [1,0,2,4,10,7,0,9,5,3] [] [] t114771 = true := by
  decide +kernel
def t114770 : CertTree := (.conflictDup 0 4 7 10)
theorem t114770_ok : checkTreeNode 11 72 11 [1,10,2,4,0,7,0,9,5,3] [] [] t114770 = true := by
  decide +kernel
def t114769 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114769_ok : checkTreeNode 11 72 11 [1,0,2,4,0,7,0,9,5,3] [10] [] t114769 = true := by
  decide +kernel
def t114768 : CertTree := (.branch false t152809 [(1,t152810),(4,t152811)])
theorem t114768_ok : checkTreeNode 11 72 11 [1,0,2,4,0,7,9,10,5,3] [] [] t114768 = true := by
  dsimp only [t114768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152809_ok,t152810_ok,t152811_ok]
  decide +kernel
def t114767 : CertTree := (.conflictDup 2 5 5 7)
theorem t114767_ok : checkTreeNode 11 72 11 [1,0,2,4,10,7,9,0,5,3] [] [] t114767 = true := by
  decide +kernel
def t114766 : CertTree := (.conflictDup 1 4 5 7)
theorem t114766_ok : checkTreeNode 11 72 11 [1,10,2,4,0,7,9,0,5,3] [] [] t114766 = true := by
  decide +kernel
def t114765 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114765_ok : checkTreeNode 11 72 11 [1,0,2,4,0,7,9,0,5,3] [10] [] t114765 = true := by
  decide +kernel
def t114764 : CertTree := (.conflictDup 2 5 7 9)
theorem t114764_ok : checkTreeNode 11 72 11 [1,0,2,4,9,7,0,10,5,3] [] [] t114764 = true := by
  decide +kernel
def t114763 : CertTree := (.branch false t152806 [(1,t152807),(7,t152808)])
theorem t114763_ok : checkTreeNode 11 72 11 [1,0,2,4,9,7,10,0,5,3] [] [] t114763 = true := by
  dsimp only [t114763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152806_ok,t152807_ok,t152808_ok]
  decide +kernel
def t114762 : CertTree := (.conflictDup 1 4 4 6)
theorem t114762_ok : checkTreeNode 11 72 11 [1,10,2,4,9,7,0,0,5,3] [] [] t114762 = true := by
  decide +kernel
def t114761 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t114761_ok : checkTreeNode 11 72 11 [1,0,2,4,9,7,0,0,5,3] [10] [] t114761 = true := by
  decide +kernel
def t114760 : CertTree := (.advance 3 5 t152805)
theorem t114760_ok : checkTreeNode 11 72 11 [1,0,2,4,7,0,10,9,5,3] [] [] t114760 = true := by
  dsimp only [t114760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152805_ok]
  decide +kernel
def t114759 : CertTree := (.conflictDup 4 6 7 10)
theorem t114759_ok : checkTreeNode 11 72 11 [1,0,2,4,7,10,0,9,5,3] [] [] t114759 = true := by
  decide +kernel
def t114758 : CertTree := (.conflictDup 0 4 7 10)
theorem t114758_ok : checkTreeNode 11 72 11 [1,10,2,4,7,0,0,9,5,3] [] [] t114758 = true := by
  decide +kernel
def t114757 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t114757_ok : checkTreeNode 11 72 11 [1,0,2,4,7,0,0,9,5,3] [10] [] t114757 = true := by
  decide +kernel
def t114756 : CertTree := (.advance 3 5 t152804)
theorem t114756_ok : checkTreeNode 11 72 11 [1,0,2,4,7,0,9,10,5,3] [] [] t114756 = true := by
  dsimp only [t114756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152804_ok]
  decide +kernel
def t114755 : CertTree := (.dual 8 [(1,p 0x2a520e2106162882)] [])
theorem t114755_ok : checkTreeNode 11 72 11 [1,0,2,4,7,10,9,0,5,3] [] [] t114755 = true := by
  decide +kernel
def t114754 : CertTree := (.conflictDup 0 2 3 5)
theorem t114754_ok : checkTreeNode 11 72 11 [1,10,2,4,7,0,9,0,5,3] [] [] t114754 = true := by
  decide +kernel
def t114753 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114753_ok : checkTreeNode 11 72 11 [1,0,2,4,7,0,9,0,5,3] [10] [] t114753 = true := by
  decide +kernel
def t114752 : CertTree := (.advance 3 5 t152803)
theorem t114752_ok : checkTreeNode 11 72 11 [1,0,2,4,7,9,0,10,5,3] [] [] t114752 = true := by
  dsimp only [t114752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152803_ok]
  decide +kernel
def t114751 : CertTree := (.dual 8 [(1,p 0x2a520e2106162882)] [])
theorem t114751_ok : checkTreeNode 11 72 11 [1,0,2,4,7,9,10,0,5,3] [] [] t114751 = true := by
  decide +kernel
def t114750 : CertTree := (.conflictDup 1 4 4 6)
theorem t114750_ok : checkTreeNode 11 72 11 [1,10,2,4,7,9,0,0,5,3] [] [] t114750 = true := by
  decide +kernel
def t114749 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t114749_ok : checkTreeNode 11 72 11 [1,0,2,4,7,9,0,0,5,3] [10] [] t114749 = true := by
  decide +kernel
def t114748 : CertTree := (.branch false t152800 [(1,t152801),(4,t152802)])
theorem t114748_ok : checkTreeNode 11 72 11 [1,0,2,4,0,9,5,8,7,3] [] [] t114748 = true := by
  dsimp only [t114748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152800_ok,t152801_ok,t152802_ok]
  decide +kernel
def t114747 : CertTree := (.branch false t152797 [(1,t152798),(4,t152799)])
theorem t114747_ok : checkTreeNode 11 72 11 [1,0,2,4,0,8,5,9,7,3] [] [] t114747 = true := by
  dsimp only [t114747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152797_ok,t152798_ok,t152799_ok]
  decide +kernel
def t114746 : CertTree := (.conflictDup 4 6 7 9)
theorem t114746_ok : checkTreeNode 11 72 11 [1,0,2,4,10,7,5,9,8,3] [] [] t114746 = true := by
  decide +kernel
def t114745 : CertTree := (.conflictDup 0 2 8 10)
theorem t114745_ok : checkTreeNode 11 72 11 [1,10,2,4,0,7,5,9,8,3] [] [] t114745 = true := by
  decide +kernel
def t114744 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114744_ok : checkTreeNode 11 72 11 [1,0,2,4,0,7,5,9,8,3] [10] [] t114744 = true := by
  decide +kernel
def t114743 : CertTree := (.branch false t152794 [(1,t152795),(4,t152796)])
theorem t114743_ok : checkTreeNode 11 72 11 [1,0,2,4,0,5,9,8,7,3] [] [] t114743 = true := by
  dsimp only [t114743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152794_ok,t152795_ok,t152796_ok]
  decide +kernel
def t114742 : CertTree := (.branch false t152791 [(1,t152792),(4,t152793)])
theorem t114742_ok : checkTreeNode 11 72 11 [1,0,2,4,0,5,8,9,7,3] [] [] t114742 = true := by
  dsimp only [t114742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152791_ok,t152792_ok,t152793_ok]
  decide +kernel
def t114741 : CertTree := (.conflictDup 4 6 7 9)
theorem t114741_ok : checkTreeNode 11 72 11 [1,0,2,4,10,5,9,7,8,3] [] [] t114741 = true := by
  decide +kernel
def t114740 : CertTree := (.conflictDup 0 2 8 10)
theorem t114740_ok : checkTreeNode 11 72 11 [1,10,2,4,0,5,9,7,8,3] [] [] t114740 = true := by
  decide +kernel
def t114739 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114739_ok : checkTreeNode 11 72 11 [1,0,2,4,0,5,9,7,8,3] [10] [] t114739 = true := by
  decide +kernel
def t114738 : CertTree := (.conflictDup 3 6 7 10)
theorem t114738_ok : checkTreeNode 11 72 11 [1,0,2,4,10,5,8,7,9,3] [] [] t114738 = true := by
  decide +kernel
def t114737 : CertTree := (.conflictDup 1 3 8 10)
theorem t114737_ok : checkTreeNode 11 72 11 [1,10,2,4,0,5,8,7,9,3] [] [] t114737 = true := by
  decide +kernel
def t114736 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114736_ok : checkTreeNode 11 72 11 [1,0,2,4,0,5,8,7,9,3] [10] [] t114736 = true := by
  decide +kernel
def t114735 : CertTree := (.conflictDup 2 5 6 8)
theorem t114735_ok : checkTreeNode 11 72 11 [1,0,2,4,10,5,7,9,8,3] [] [] t114735 = true := by
  decide +kernel
def t114734 : CertTree := (.conflictDup 0 2 8 10)
theorem t114734_ok : checkTreeNode 11 72 11 [1,10,2,4,0,5,7,9,8,3] [] [] t114734 = true := by
  decide +kernel
def t114733 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114733_ok : checkTreeNode 11 72 11 [1,0,2,4,0,5,7,9,8,3] [10] [] t114733 = true := by
  decide +kernel
def t76052 : CertTree := (.branch false t114789 [(1,t114790),(4,t114791),(5,t114792)])
theorem t76052_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,9,7,5,3] [] [] t76052 = true := by
  dsimp only [t76052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114789_ok,t114790_ok,t114791_ok,t114792_ok]
  decide +kernel
def t76051 : CertTree := (.branch false t114785 [(1,t114786),(4,t114787),(6,t114788)])
theorem t76051_ok : checkTreeNode 11 72 10 [1,0,2,4,0,9,0,7,5,3] [] [] t76051 = true := by
  dsimp only [t76051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114785_ok,t114786_ok,t114787_ok,t114788_ok]
  decide +kernel
def t76050 : CertTree := (.conflictDup 2 5 7 10)
theorem t76050_ok : checkTreeNode 11 72 10 [1,0,2,4,9,0,0,7,5,3] [] [] t76050 = true := by
  decide +kernel
def t76049 : CertTree := (.conflictDup 1 4 7 10)
theorem t76049_ok : checkTreeNode 11 72 10 [1,9,2,4,0,0,0,7,5,3] [] [] t76049 = true := by
  decide +kernel
def t76048 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t76048_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,0,7,5,3] [9] [] t76048 = true := by
  decide +kernel
def t76047 : CertTree := (.branch false t114781 [(1,t114782),(4,t114783),(5,t114784)])
theorem t76047_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,7,9,5,3] [] [] t76047 = true := by
  dsimp only [t76047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114781_ok,t114782_ok,t114783_ok,t114784_ok]
  decide +kernel
def t76046 : CertTree := (.branch false t114777 [(1,t114778),(4,t114779),(7,t114780)])
theorem t76046_ok : checkTreeNode 11 72 10 [1,0,2,4,0,9,7,0,5,3] [] [] t76046 = true := by
  dsimp only [t76046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114777_ok,t114778_ok,t114779_ok,t114780_ok]
  decide +kernel
def t76045 : CertTree := (.branch false t114773 [(1,t114774),(5,t114775),(7,t114776)])
theorem t76045_ok : checkTreeNode 11 72 10 [1,0,2,4,9,0,7,0,5,3] [] [] t76045 = true := by
  dsimp only [t76045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114773_ok,t114774_ok,t114775_ok,t114776_ok]
  decide +kernel
def t76044 : CertTree := (.dual 5 [(1,p 0x990838f2c52902946),(1,p 0x44841c7962948),(1,p 0x318c)] [])
theorem t76044_ok : checkTreeNode 11 72 10 [1,9,2,4,0,0,7,0,5,3] [] [] t76044 = true := by
  decide +kernel
def t76043 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t76043_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,7,0,5,3] [9] [] t76043 = true := by
  decide +kernel
def t76042 : CertTree := (.branch false t114769 [(1,t114770),(4,t114771),(6,t114772)])
theorem t76042_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,0,9,5,3] [] [] t76042 = true := by
  dsimp only [t76042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114769_ok,t114770_ok,t114771_ok,t114772_ok]
  decide +kernel
def t76041 : CertTree := (.branch false t114765 [(1,t114766),(4,t114767),(7,t114768)])
theorem t76041_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,9,0,5,3] [] [] t76041 = true := by
  dsimp only [t76041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114765_ok,t114766_ok,t114767_ok,t114768_ok]
  decide +kernel
def t76040 : CertTree := (.branch false t114761 [(1,t114762),(6,t114763),(7,t114764)])
theorem t76040_ok : checkTreeNode 11 72 10 [1,0,2,4,9,7,0,0,5,3] [] [] t76040 = true := by
  dsimp only [t76040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114761_ok,t114762_ok,t114763_ok,t114764_ok]
  decide +kernel
def t76039 : CertTree := (.dual 5 [(1,p 0xaa239cc3462902946),(1,p 0x89e39cc)] [])
theorem t76039_ok : checkTreeNode 11 72 10 [1,9,2,4,0,7,0,0,5,3] [] [] t76039 = true := by
  decide +kernel
def t76038 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t76038_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,0,0,5,3] [9] [] t76038 = true := by
  decide +kernel
def t76037 : CertTree := (.branch false t114757 [(1,t114758),(5,t114759),(6,t114760)])
theorem t76037_ok : checkTreeNode 11 72 10 [1,0,2,4,7,0,0,9,5,3] [] [] t76037 = true := by
  dsimp only [t76037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114757_ok,t114758_ok,t114759_ok,t114760_ok]
  decide +kernel
def t76036 : CertTree := (.branch false t114753 [(1,t114754),(5,t114755),(7,t114756)])
theorem t76036_ok : checkTreeNode 11 72 10 [1,0,2,4,7,0,9,0,5,3] [] [] t76036 = true := by
  dsimp only [t76036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114753_ok,t114754_ok,t114755_ok,t114756_ok]
  decide +kernel
def t76035 : CertTree := (.branch false t114749 [(1,t114750),(6,t114751),(7,t114752)])
theorem t76035_ok : checkTreeNode 11 72 10 [1,0,2,4,7,9,0,0,5,3] [] [] t76035 = true := by
  dsimp only [t76035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114749_ok,t114750_ok,t114751_ok,t114752_ok]
  decide +kernel
def t76034 : CertTree := (.conflictDup 1 3 3 5)
theorem t76034_ok : checkTreeNode 11 72 10 [1,9,2,4,7,0,0,0,5,3] [] [] t76034 = true := by
  decide +kernel
def t76033 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t76033_ok : checkTreeNode 11 72 10 [1,0,2,4,7,0,0,0,5,3] [9] [] t76033 = true := by
  decide +kernel
def t76032 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t76032_ok : checkTreeNode 11 72 10 [1,0,2,4,0,9,8,5,7,3] [] [] t76032 = true := by
  decide +kernel
def t76031 : CertTree := (.conflictDup 2 5 7 10)
theorem t76031_ok : checkTreeNode 11 72 10 [1,0,2,4,9,0,8,5,7,3] [] [] t76031 = true := by
  decide +kernel
def t76030 : CertTree := (.conflictDup 0 2 8 10)
theorem t76030_ok : checkTreeNode 11 72 10 [1,9,2,4,0,0,8,5,7,3] [] [] t76030 = true := by
  decide +kernel
def t76029 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t76029_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,8,5,7,3] [9] [] t76029 = true := by
  decide +kernel
def t76028 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t76028_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,9,5,7,3] [] [] t76028 = true := by
  decide +kernel
def t76027 : CertTree := (.conflictDup 2 5 7 10)
theorem t76027_ok : checkTreeNode 11 72 10 [1,0,2,4,9,8,0,5,7,3] [] [] t76027 = true := by
  decide +kernel
def t76026 : CertTree := (.conflictDup 0 2 8 10)
theorem t76026_ok : checkTreeNode 11 72 10 [1,9,2,4,0,8,0,5,7,3] [] [] t76026 = true := by
  decide +kernel
def t76025 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t76025_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,0,5,7,3] [9] [] t76025 = true := by
  decide +kernel
def t76024 : CertTree := (.conflictDup 5 7 7 10)
theorem t76024_ok : checkTreeNode 11 72 10 [1,0,2,4,0,9,7,5,8,3] [] [] t76024 = true := by
  decide +kernel
def t76023 : CertTree := (.conflictDup 3 5 7 9)
theorem t76023_ok : checkTreeNode 11 72 10 [1,0,2,4,9,0,7,5,8,3] [] [] t76023 = true := by
  decide +kernel
def t76022 : CertTree := (.conflictDup 1 3 8 10)
theorem t76022_ok : checkTreeNode 11 72 10 [1,9,2,4,0,0,7,5,8,3] [] [] t76022 = true := by
  decide +kernel
def t76021 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t76021_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,7,5,8,3] [9] [] t76021 = true := by
  decide +kernel
def t76020 : CertTree := (.conflictDup 6 8 8 10)
theorem t76020_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,7,5,9,3] [] [] t76020 = true := by
  decide +kernel
def t76019 : CertTree := (.conflictDup 2 5 5 7)
theorem t76019_ok : checkTreeNode 11 72 10 [1,0,2,4,9,8,7,5,0,3] [] [] t76019 = true := by
  decide +kernel
def t76018 : CertTree := (.conflictDup 0 3 6 8)
theorem t76018_ok : checkTreeNode 11 72 10 [1,9,2,4,0,8,7,5,0,3] [] [] t76018 = true := by
  decide +kernel
def t76017 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76017_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,7,5,0,3] [9] [] t76017 = true := by
  decide +kernel
def t76016 : CertTree := (.conflictDup 5 7 7 10)
theorem t76016_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,9,5,8,3] [] [] t76016 = true := by
  decide +kernel
def t76015 : CertTree := (.conflictDup 4 6 7 10)
theorem t76015_ok : checkTreeNode 11 72 10 [1,0,2,4,9,7,0,5,8,3] [] [] t76015 = true := by
  decide +kernel
def t76014 : CertTree := (.conflictDup 1 3 8 10)
theorem t76014_ok : checkTreeNode 11 72 10 [1,9,2,4,0,7,0,5,8,3] [] [] t76014 = true := by
  decide +kernel
def t76013 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t76013_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,0,5,8,3] [9] [] t76013 = true := by
  decide +kernel
def t76012 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t76012_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,8,5,9,3] [] [] t76012 = true := by
  decide +kernel
def t76011 : CertTree := (.conflictDup 3 5 6 8)
theorem t76011_ok : checkTreeNode 11 72 10 [1,0,2,4,9,7,8,5,0,3] [] [] t76011 = true := by
  decide +kernel
def t76010 : CertTree := (.conflictDup 1 4 5 7)
theorem t76010_ok : checkTreeNode 11 72 10 [1,9,2,4,0,7,8,5,0,3] [] [] t76010 = true := by
  decide +kernel
def t76009 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76009_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,8,5,0,3] [9] [] t76009 = true := by
  decide +kernel
def t76008 : CertTree := (.advance 8 10 t114748)
theorem t76008_ok : checkTreeNode 11 72 10 [1,0,2,4,0,9,5,8,7,3] [] [] t76008 = true := by
  dsimp only [t76008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114748_ok]
  decide +kernel
def t76007 : CertTree := (.conflictDup 2 5 7 9)
theorem t76007_ok : checkTreeNode 11 72 10 [1,0,2,4,9,0,5,8,7,3] [] [] t76007 = true := by
  decide +kernel
def t76006 : CertTree := (.conflictDup 0 2 8 10)
theorem t76006_ok : checkTreeNode 11 72 10 [1,9,2,4,0,0,5,8,7,3] [] [] t76006 = true := by
  decide +kernel
def t76005 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t76005_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,5,8,7,3] [9] [] t76005 = true := by
  decide +kernel
def t76004 : CertTree := (.advance 8 10 t114747)
theorem t76004_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,5,9,7,3] [] [] t76004 = true := by
  dsimp only [t76004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114747_ok]
  decide +kernel
def t76003 : CertTree := (.conflictDup 3 5 5 7)
theorem t76003_ok : checkTreeNode 11 72 10 [1,0,2,4,9,8,5,0,7,3] [] [] t76003 = true := by
  decide +kernel
def t76002 : CertTree := (.conflictDup 0 2 8 10)
theorem t76002_ok : checkTreeNode 11 72 10 [1,9,2,4,0,8,5,0,7,3] [] [] t76002 = true := by
  decide +kernel
def t76001 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76001_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,5,0,7,3] [9] [] t76001 = true := by
  decide +kernel
def t76000 : CertTree := (.conflictDup 2 5 6 8)
theorem t76000_ok : checkTreeNode 11 72 10 [1,0,2,4,8,0,5,9,7,3] [] [] t76000 = true := by
  decide +kernel
def t75999 : CertTree := (.conflictDup 2 5 5 7)
theorem t75999_ok : checkTreeNode 11 72 10 [1,0,2,4,8,9,5,0,7,3] [] [] t75999 = true := by
  decide +kernel
def t75998 : CertTree := (.conflictDup 0 2 8 10)
theorem t75998_ok : checkTreeNode 11 72 10 [1,9,2,4,8,0,5,0,7,3] [] [] t75998 = true := by
  decide +kernel
def t75997 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t75997_ok : checkTreeNode 11 72 10 [1,0,2,4,8,0,5,0,7,3] [9] [] t75997 = true := by
  decide +kernel
def t75996 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t75996_ok : checkTreeNode 11 72 10 [1,0,2,4,0,9,5,7,8,3] [] [] t75996 = true := by
  decide +kernel
def t75995 : CertTree := (.conflictDup 2 5 7 9)
theorem t75995_ok : checkTreeNode 11 72 10 [1,0,2,4,9,0,5,7,8,3] [] [] t75995 = true := by
  decide +kernel
def t75994 : CertTree := (.conflictDup 1 3 8 10)
theorem t75994_ok : checkTreeNode 11 72 10 [1,9,2,4,0,0,5,7,8,3] [] [] t75994 = true := by
  decide +kernel
def t75993 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t75993_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,5,7,8,3] [9] [] t75993 = true := by
  decide +kernel
def t75992 : CertTree := (.conflictDup 6 8 8 10)
theorem t75992_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,5,7,9,3] [] [] t75992 = true := by
  decide +kernel
def t75991 : CertTree := (.conflictDup 3 5 5 7)
theorem t75991_ok : checkTreeNode 11 72 10 [1,0,2,4,9,8,5,7,0,3] [] [] t75991 = true := by
  decide +kernel
def t75990 : CertTree := (.conflictDup 0 3 6 8)
theorem t75990_ok : checkTreeNode 11 72 10 [1,9,2,4,0,8,5,7,0,3] [] [] t75990 = true := by
  decide +kernel
def t75989 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t75989_ok : checkTreeNode 11 72 10 [1,0,2,4,0,8,5,7,0,3] [9] [] t75989 = true := by
  decide +kernel
def t75988 : CertTree := (.branch false t114744 [(1,t114745),(4,t114746)])
theorem t75988_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,5,9,8,3] [] [] t75988 = true := by
  dsimp only [t75988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114744_ok,t114745_ok,t114746_ok]
  decide +kernel
def t75987 : CertTree := (.dual 10002 [(833,p 0x2a520e2106122082),(834,p 0x152507122082)] [])
theorem t75987_ok : checkTreeNode 11 72 10 [1,0,2,4,9,7,5,0,8,3] [] [] t75987 = true := by
  decide +kernel
def t75986 : CertTree := (.conflictDup 1 3 8 10)
theorem t75986_ok : checkTreeNode 11 72 10 [1,9,2,4,0,7,5,0,8,3] [] [] t75986 = true := by
  decide +kernel
def t75985 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75985_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,5,0,8,3] [9] [] t75985 = true := by
  decide +kernel
def t75984 : CertTree := (.conflictDup 5 7 8 10)
theorem t75984_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,5,8,9,3] [] [] t75984 = true := by
  decide +kernel
def t75983 : CertTree := (.conflictDup 3 5 6 8)
theorem t75983_ok : checkTreeNode 11 72 10 [1,0,2,4,9,7,5,8,0,3] [] [] t75983 = true := by
  decide +kernel
def t75982 : CertTree := (.conflictDup 0 3 5 7)
theorem t75982_ok : checkTreeNode 11 72 10 [1,9,2,4,0,7,5,8,0,3] [] [] t75982 = true := by
  decide +kernel
def t75981 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t75981_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,5,8,0,3] [9] [] t75981 = true := by
  decide +kernel
def t75980 : CertTree := (.advance 8 10 t114743)
theorem t75980_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,9,8,7,3] [] [] t75980 = true := by
  dsimp only [t75980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114743_ok]
  decide +kernel
def t75979 : CertTree := (.conflictDup 3 6 7 10)
theorem t75979_ok : checkTreeNode 11 72 10 [1,0,2,4,9,5,0,8,7,3] [] [] t75979 = true := by
  decide +kernel
def t75978 : CertTree := (.conflictDup 0 2 8 10)
theorem t75978_ok : checkTreeNode 11 72 10 [1,9,2,4,0,5,0,8,7,3] [] [] t75978 = true := by
  decide +kernel
def t75977 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t75977_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,0,8,7,3] [9] [] t75977 = true := by
  decide +kernel
def t75976 : CertTree := (.advance 8 10 t114742)
theorem t75976_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,8,9,7,3] [] [] t75976 = true := by
  dsimp only [t75976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114742_ok]
  decide +kernel
def t75975 : CertTree := (.conflictDup 3 5 5 7)
theorem t75975_ok : checkTreeNode 11 72 10 [1,0,2,4,9,5,8,0,7,3] [] [] t75975 = true := by
  decide +kernel
def t75974 : CertTree := (.conflictDup 0 2 8 10)
theorem t75974_ok : checkTreeNode 11 72 10 [1,9,2,4,0,5,8,0,7,3] [] [] t75974 = true := by
  decide +kernel
def t75973 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75973_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,8,0,7,3] [9] [] t75973 = true := by
  decide +kernel
def t75972 : CertTree := (.branch false t114739 [(1,t114740),(4,t114741)])
theorem t75972_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,9,7,8,3] [] [] t75972 = true := by
  dsimp only [t75972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114739_ok,t114740_ok,t114741_ok]
  decide +kernel
def t75971 : CertTree := (.conflictDup 3 6 7 10)
theorem t75971_ok : checkTreeNode 11 72 10 [1,0,2,4,9,5,0,7,8,3] [] [] t75971 = true := by
  decide +kernel
def t75970 : CertTree := (.conflictDup 1 3 8 10)
theorem t75970_ok : checkTreeNode 11 72 10 [1,9,2,4,0,5,0,7,8,3] [] [] t75970 = true := by
  decide +kernel
def t75969 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t75969_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,0,7,8,3] [9] [] t75969 = true := by
  decide +kernel
def t75968 : CertTree := (.branch false t114736 [(1,t114737),(4,t114738)])
theorem t75968_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,8,7,9,3] [] [] t75968 = true := by
  dsimp only [t75968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114736_ok,t114737_ok,t114738_ok]
  decide +kernel
def t75967 : CertTree := (.conflictDup 2 5 6 8)
theorem t75967_ok : checkTreeNode 11 72 10 [1,0,2,4,9,5,8,7,0,3] [] [] t75967 = true := by
  decide +kernel
def t75966 : CertTree := (.conflictDup 1 4 6 8)
theorem t75966_ok : checkTreeNode 11 72 10 [1,9,2,4,0,5,8,7,0,3] [] [] t75966 = true := by
  decide +kernel
def t75965 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t75965_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,8,7,0,3] [9] [] t75965 = true := by
  decide +kernel
def t75964 : CertTree := (.branch false t114733 [(1,t114734),(4,t114735)])
theorem t75964_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,7,9,8,3] [] [] t75964 = true := by
  dsimp only [t75964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114733_ok,t114734_ok,t114735_ok]
  decide +kernel
def t75963 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t75963_ok : checkTreeNode 11 72 10 [1,0,2,4,9,5,7,0,8,3] [] [] t75963 = true := by
  decide +kernel
def t75962 : CertTree := (.conflictDup 1 3 8 10)
theorem t75962_ok : checkTreeNode 11 72 10 [1,9,2,4,0,5,7,0,8,3] [] [] t75962 = true := by
  decide +kernel
def t75961 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t75961_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,7,0,8,3] [9] [] t75961 = true := by
  decide +kernel
def t75960 : CertTree := (.conflictDup 5 7 8 10)
theorem t75960_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,7,8,9,3] [] [] t75960 = true := by
  decide +kernel
def t75959 : CertTree := (.conflictDup 2 5 6 8)
theorem t75959_ok : checkTreeNode 11 72 10 [1,0,2,4,9,5,7,8,0,3] [] [] t75959 = true := by
  decide +kernel
def t75958 : CertTree := (.conflictDup 1 4 6 8)
theorem t75958_ok : checkTreeNode 11 72 10 [1,9,2,4,0,5,7,8,0,3] [] [] t75958 = true := by
  decide +kernel
def t75957 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t75957_ok : checkTreeNode 11 72 10 [1,0,2,4,0,5,7,8,0,3] [9] [] t75957 = true := by
  decide +kernel
def t43078 : CertTree := (.branch false t76048 [(1,t76049),(4,t76050),(5,t76051),(6,t76052)])
theorem t43078_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,0,7,5,3] [] [] t43078 = true := by
  dsimp only [t43078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76048_ok,t76049_ok,t76050_ok,t76051_ok,t76052_ok]
  decide +kernel
def t43077 : CertTree := (.branch false t76043 [(1,t76044),(4,t76045),(5,t76046),(7,t76047)])
theorem t43077_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,7,0,5,3] [] [] t43077 = true := by
  dsimp only [t43077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76043_ok,t76044_ok,t76045_ok,t76046_ok,t76047_ok]
  decide +kernel
def t43076 : CertTree := (.branch false t76038 [(1,t76039),(4,t76040),(6,t76041),(7,t76042)])
theorem t43076_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,0,0,5,3] [] [] t43076 = true := by
  dsimp only [t43076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76038_ok,t76039_ok,t76040_ok,t76041_ok,t76042_ok]
  decide +kernel
def t43075 : CertTree := (.branch false t76033 [(1,t76034),(5,t76035),(6,t76036),(7,t76037)])
theorem t43075_ok : checkTreeNode 11 72 9 [1,0,2,4,7,0,0,0,5,3] [] [] t43075 = true := by
  dsimp only [t43075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76033_ok,t76034_ok,t76035_ok,t76036_ok,t76037_ok]
  decide +kernel
def t43074 : CertTree := (.branch false t76029 [(1,t76030),(4,t76031),(5,t76032)])
theorem t43074_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,8,5,7,3] [] [] t43074 = true := by
  dsimp only [t43074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76029_ok,t76030_ok,t76031_ok,t76032_ok]
  decide +kernel
def t43073 : CertTree := (.branch false t76025 [(1,t76026),(4,t76027),(6,t76028)])
theorem t43073_ok : checkTreeNode 11 72 9 [1,0,2,4,0,8,0,5,7,3] [] [] t43073 = true := by
  dsimp only [t43073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76025_ok,t76026_ok,t76027_ok,t76028_ok]
  decide +kernel
def t43072 : CertTree := (.conflictDup 3 5 7 9)
theorem t43072_ok : checkTreeNode 11 72 9 [1,0,2,4,8,0,0,5,7,3] [] [] t43072 = true := by
  decide +kernel
def t43071 : CertTree := (.conflictDup 1 3 8 10)
theorem t43071_ok : checkTreeNode 11 72 9 [1,8,2,4,0,0,0,5,7,3] [] [] t43071 = true := by
  decide +kernel
def t43070 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t43070_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,0,5,7,3] [8] [] t43070 = true := by
  decide +kernel
def t43069 : CertTree := (.branch false t76021 [(1,t76022),(4,t76023),(5,t76024)])
theorem t43069_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,7,5,8,3] [] [] t43069 = true := by
  dsimp only [t43069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76021_ok,t76022_ok,t76023_ok,t76024_ok]
  decide +kernel
def t43068 : CertTree := (.branch false t76017 [(1,t76018),(4,t76019),(8,t76020)])
theorem t43068_ok : checkTreeNode 11 72 9 [1,0,2,4,0,8,7,5,0,3] [] [] t43068 = true := by
  dsimp only [t43068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76017_ok,t76018_ok,t76019_ok,t76020_ok]
  decide +kernel
def t43067 : CertTree := (.conflictDup 3 5 6 8)
theorem t43067_ok : checkTreeNode 11 72 9 [1,0,2,4,8,0,7,5,0,3] [] [] t43067 = true := by
  decide +kernel
def t43066 : CertTree := (.dual 4 [(1,p 0x5494a07962948),(1,p 0x94a47962948)] [])
theorem t43066_ok : checkTreeNode 11 72 9 [1,8,2,4,0,0,7,5,0,3] [] [] t43066 = true := by
  decide +kernel
def t43065 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t43065_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,7,5,0,3] [8] [] t43065 = true := by
  decide +kernel
def t43064 : CertTree := (.branch false t76013 [(1,t76014),(4,t76015),(6,t76016)])
theorem t43064_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,0,5,8,3] [] [] t43064 = true := by
  dsimp only [t43064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76013_ok,t76014_ok,t76015_ok,t76016_ok]
  decide +kernel
def t43063 : CertTree := (.branch false t76009 [(1,t76010),(4,t76011),(8,t76012)])
theorem t43063_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,8,5,0,3] [] [] t43063 = true := by
  dsimp only [t43063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76009_ok,t76010_ok,t76011_ok,t76012_ok]
  decide +kernel
def t43062 : CertTree := (.dual 10002 [(294,p 0x54a4a0a94730839441c820e31a3082),(1177,p 0x1529282241cc1ce5122082)] [])
theorem t43062_ok : checkTreeNode 11 72 9 [1,0,2,4,8,7,0,5,0,3] [] [] t43062 = true := by
  decide +kernel
def t43061 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43061_ok : checkTreeNode 11 72 9 [1,8,2,4,0,7,0,5,0,3] [] [] t43061 = true := by
  decide +kernel
def t43060 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t43060_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,0,5,0,3] [8] [] t43060 = true := by
  decide +kernel
def t43059 : CertTree := (.conflictDup 3 5 8 10)
theorem t43059_ok : checkTreeNode 11 72 9 [1,0,2,4,7,0,0,5,8,3] [] [] t43059 = true := by
  decide +kernel
def t43058 : CertTree := (.conflictDup 2 5 6 8)
theorem t43058_ok : checkTreeNode 11 72 9 [1,0,2,4,7,0,8,5,0,3] [] [] t43058 = true := by
  decide +kernel
def t43057 : CertTree := (.dual 10002 [(294,p 0x54a4a0a94730839441c820e31a3082),(1177,p 0x1529282241cc1ce5122082)] [])
theorem t43057_ok : checkTreeNode 11 72 9 [1,0,2,4,7,8,0,5,0,3] [] [] t43057 = true := by
  decide +kernel
def t43056 : CertTree := (.conflictDup 0 3 3 5)
theorem t43056_ok : checkTreeNode 11 72 9 [1,8,2,4,7,0,0,5,0,3] [] [] t43056 = true := by
  decide +kernel
def t43055 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t43055_ok : checkTreeNode 11 72 9 [1,0,2,4,7,0,0,5,0,3] [8] [] t43055 = true := by
  decide +kernel
def t43054 : CertTree := (.branch false t76005 [(1,t76006),(4,t76007),(5,t76008)])
theorem t43054_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,5,8,7,3] [] [] t43054 = true := by
  dsimp only [t43054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76005_ok,t76006_ok,t76007_ok,t76008_ok]
  decide +kernel
def t43053 : CertTree := (.branch false t76001 [(1,t76002),(4,t76003),(7,t76004)])
theorem t43053_ok : checkTreeNode 11 72 9 [1,0,2,4,0,8,5,0,7,3] [] [] t43053 = true := by
  dsimp only [t43053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76001_ok,t76002_ok,t76003_ok,t76004_ok]
  decide +kernel
def t43052 : CertTree := (.branch false t75997 [(1,t75998),(5,t75999),(7,t76000)])
theorem t43052_ok : checkTreeNode 11 72 9 [1,0,2,4,8,0,5,0,7,3] [] [] t43052 = true := by
  dsimp only [t43052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75997_ok,t75998_ok,t75999_ok,t76000_ok]
  decide +kernel
def t43051 : CertTree := (.conflictDup 1 3 8 10)
theorem t43051_ok : checkTreeNode 11 72 9 [1,8,2,4,0,0,5,0,7,3] [] [] t43051 = true := by
  decide +kernel
def t43050 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t43050_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,5,0,7,3] [8] [] t43050 = true := by
  decide +kernel
def t43049 : CertTree := (.branch false t75993 [(1,t75994),(4,t75995),(5,t75996)])
theorem t43049_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,5,7,8,3] [] [] t43049 = true := by
  dsimp only [t43049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75993_ok,t75994_ok,t75995_ok,t75996_ok]
  decide +kernel
def t43048 : CertTree := (.branch false t75989 [(1,t75990),(4,t75991),(8,t75992)])
theorem t43048_ok : checkTreeNode 11 72 9 [1,0,2,4,0,8,5,7,0,3] [] [] t43048 = true := by
  dsimp only [t43048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75989_ok,t75990_ok,t75991_ok,t75992_ok]
  decide +kernel
def t43047 : CertTree := (.conflictDup 3 5 6 8)
theorem t43047_ok : checkTreeNode 11 72 9 [1,0,2,4,8,0,5,7,0,3] [] [] t43047 = true := by
  decide +kernel
def t43046 : CertTree := (.dual 4 [(1,p 0x5494a07962948),(1,p 0x94a47962948)] [])
theorem t43046_ok : checkTreeNode 11 72 9 [1,8,2,4,0,0,5,7,0,3] [] [] t43046 = true := by
  decide +kernel
def t43045 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t43045_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,5,7,0,3] [8] [] t43045 = true := by
  decide +kernel
def t43044 : CertTree := (.branch false t75985 [(1,t75986),(4,t75987),(7,t75988)])
theorem t43044_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,5,0,8,3] [] [] t43044 = true := by
  dsimp only [t43044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75985_ok,t75986_ok,t75987_ok,t75988_ok]
  decide +kernel
def t43043 : CertTree := (.branch false t75981 [(1,t75982),(4,t75983),(8,t75984)])
theorem t43043_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,5,8,0,3] [] [] t43043 = true := by
  dsimp only [t43043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75981_ok,t75982_ok,t75983_ok,t75984_ok]
  decide +kernel
def t43042 : CertTree := (.conflictDup 3 5 5 7)
theorem t43042_ok : checkTreeNode 11 72 9 [1,0,2,4,8,7,5,0,0,3] [] [] t43042 = true := by
  decide +kernel
def t43041 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t43041_ok : checkTreeNode 11 72 9 [1,8,2,4,0,7,5,0,0,3] [] [] t43041 = true := by
  decide +kernel
def t43040 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43040_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,5,0,0,3] [8] [] t43040 = true := by
  decide +kernel
def t43039 : CertTree := (.branch false t75977 [(1,t75978),(4,t75979),(6,t75980)])
theorem t43039_ok : checkTreeNode 11 72 9 [1,0,2,4,0,5,0,8,7,3] [] [] t43039 = true := by
  dsimp only [t43039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75977_ok,t75978_ok,t75979_ok,t75980_ok]
  decide +kernel
def t43038 : CertTree := (.branch false t75973 [(1,t75974),(4,t75975),(7,t75976)])
theorem t43038_ok : checkTreeNode 11 72 9 [1,0,2,4,0,5,8,0,7,3] [] [] t43038 = true := by
  dsimp only [t43038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75973_ok,t75974_ok,t75975_ok,t75976_ok]
  decide +kernel
def t43037 : CertTree := (.dual 16 [(1,p 0x2aa94730839439c81ce31a3082),(1,p 0xaa239cc1ce5122082)] [])
theorem t43037_ok : checkTreeNode 11 72 9 [1,0,2,4,8,5,0,0,7,3] [] [] t43037 = true := by
  decide +kernel
def t43036 : CertTree := (.conflictDup 1 3 8 10)
theorem t43036_ok : checkTreeNode 11 72 9 [1,8,2,4,0,5,0,0,7,3] [] [] t43036 = true := by
  decide +kernel
def t43035 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t43035_ok : checkTreeNode 11 72 9 [1,0,2,4,0,5,0,0,7,3] [8] [] t43035 = true := by
  decide +kernel
def t43034 : CertTree := (.branch false t75969 [(1,t75970),(4,t75971),(6,t75972)])
theorem t43034_ok : checkTreeNode 11 72 9 [1,0,2,4,0,5,0,7,8,3] [] [] t43034 = true := by
  dsimp only [t43034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75969_ok,t75970_ok,t75971_ok,t75972_ok]
  decide +kernel
def t43033 : CertTree := (.branch false t75965 [(1,t75966),(4,t75967),(8,t75968)])
theorem t43033_ok : checkTreeNode 11 72 9 [1,0,2,4,0,5,8,7,0,3] [] [] t43033 = true := by
  dsimp only [t43033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75965_ok,t75966_ok,t75967_ok,t75968_ok]
  decide +kernel
def t43032 : CertTree := (.dual 10002 [(294,p 0x54a4a0a94730839441c820e31a3082),(1177,p 0x1529282241cc1ce5122082)] [])
theorem t43032_ok : checkTreeNode 11 72 9 [1,0,2,4,8,5,0,7,0,3] [] [] t43032 = true := by
  decide +kernel
def t43031 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43031_ok : checkTreeNode 11 72 9 [1,8,2,4,0,5,0,7,0,3] [] [] t43031 = true := by
  decide +kernel
def t43030 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t43030_ok : checkTreeNode 11 72 9 [1,0,2,4,0,5,0,7,0,3] [8] [] t43030 = true := by
  decide +kernel
def t43029 : CertTree := (.branch false t75961 [(1,t75962),(4,t75963),(7,t75964)])
theorem t43029_ok : checkTreeNode 11 72 9 [1,0,2,4,0,5,7,0,8,3] [] [] t43029 = true := by
  dsimp only [t43029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75961_ok,t75962_ok,t75963_ok,t75964_ok]
  decide +kernel
def t43028 : CertTree := (.branch false t75957 [(1,t75958),(4,t75959),(8,t75960)])
theorem t43028_ok : checkTreeNode 11 72 9 [1,0,2,4,0,5,7,8,0,3] [] [] t43028 = true := by
  dsimp only [t43028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75957_ok,t75958_ok,t75959_ok,t75960_ok]
  decide +kernel
def t43027 : CertTree := (.conflictDup 3 5 5 7)
theorem t43027_ok : checkTreeNode 11 72 9 [1,0,2,4,8,5,7,0,0,3] [] [] t43027 = true := by
  decide +kernel
def t43026 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t43026_ok : checkTreeNode 11 72 9 [1,8,2,4,0,5,7,0,0,3] [] [] t43026 = true := by
  decide +kernel
def t43025 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43025_ok : checkTreeNode 11 72 9 [1,0,2,4,0,5,7,0,0,3] [8] [] t43025 = true := by
  decide +kernel
def t20875 : CertTree := (.advance 8 10 t43078)
theorem t20875_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,0,7,5,3] [] [] t20875 = true := by
  dsimp only [t20875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43078_ok]
  decide +kernel
def t20874 : CertTree := (.advance 8 10 t43077)
theorem t20874_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,7,0,5,3] [] [] t20874 = true := by
  dsimp only [t20874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43077_ok]
  decide +kernel
def t20873 : CertTree := (.advance 8 10 t43076)
theorem t20873_ok : checkTreeNode 11 72 8 [1,0,2,4,0,7,0,0,5,3] [] [] t20873 = true := by
  dsimp only [t20873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43076_ok]
  decide +kernel
def t20872 : CertTree := (.advance 8 10 t43075)
theorem t20872_ok : checkTreeNode 11 72 8 [1,0,2,4,7,0,0,0,5,3] [] [] t20872 = true := by
  dsimp only [t20872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43075_ok]
  decide +kernel
def t20871 : CertTree := (.conflictDup 0 2 8 10)
theorem t20871_ok : checkTreeNode 11 72 8 [1,7,2,4,0,0,0,0,5,3] [] [] t20871 = true := by
  decide +kernel
def t20870 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t20870_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,0,0,5,3] [7] [] t20870 = true := by
  decide +kernel
def t20869 : CertTree := (.branch false t43070 [(1,t43071),(4,t43072),(5,t43073),(6,t43074)])
theorem t20869_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,0,5,7,3] [] [] t20869 = true := by
  dsimp only [t20869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43070_ok,t43071_ok,t43072_ok,t43073_ok,t43074_ok]
  decide +kernel
def t20868 : CertTree := (.branch false t43065 [(1,t43066),(4,t43067),(5,t43068),(8,t43069)])
theorem t20868_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,7,5,0,3] [] [] t20868 = true := by
  dsimp only [t20868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43065_ok,t43066_ok,t43067_ok,t43068_ok,t43069_ok]
  decide +kernel
def t20867 : CertTree := (.branch false t43060 [(1,t43061),(4,t43062),(6,t43063),(8,t43064)])
theorem t20867_ok : checkTreeNode 11 72 8 [1,0,2,4,0,7,0,5,0,3] [] [] t20867 = true := by
  dsimp only [t20867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43060_ok,t43061_ok,t43062_ok,t43063_ok,t43064_ok]
  decide +kernel
def t20866 : CertTree := (.branch false t43055 [(1,t43056),(5,t43057),(6,t43058),(8,t43059)])
theorem t20866_ok : checkTreeNode 11 72 8 [1,0,2,4,7,0,0,5,0,3] [] [] t20866 = true := by
  dsimp only [t20866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43055_ok,t43056_ok,t43057_ok,t43058_ok,t43059_ok]
  decide +kernel
def t20865 : CertTree := (.dual 10003 [(541,p 0xa94941144f18a40a51852882942),(1081,p 0x1529282289a2948),(270,p 0x1529282279a2948),(540,p 0x152528227962948),(271,p 0x1525281e7962948)] [])
theorem t20865_ok : checkTreeNode 11 72 8 [1,7,2,4,0,0,0,5,0,3] [] [] t20865 = true := by
  decide +kernel
def t20864 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t20864_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,0,5,0,3] [7] [] t20864 = true := by
  decide +kernel
def t20863 : CertTree := (.branch false t43050 [(1,t43051),(4,t43052),(5,t43053),(7,t43054)])
theorem t20863_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,5,0,7,3] [] [] t20863 = true := by
  dsimp only [t20863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43050_ok,t43051_ok,t43052_ok,t43053_ok,t43054_ok]
  decide +kernel
def t20862 : CertTree := (.branch false t43045 [(1,t43046),(4,t43047),(5,t43048),(8,t43049)])
theorem t20862_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,5,7,0,3] [] [] t20862 = true := by
  dsimp only [t20862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43045_ok,t43046_ok,t43047_ok,t43048_ok,t43049_ok]
  decide +kernel
def t20861 : CertTree := (.branch false t43040 [(1,t43041),(4,t43042),(7,t43043),(8,t43044)])
theorem t20861_ok : checkTreeNode 11 72 8 [1,0,2,4,0,7,5,0,0,3] [] [] t20861 = true := by
  dsimp only [t20861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43040_ok,t43041_ok,t43042_ok,t43043_ok,t43044_ok]
  decide +kernel
def t20860 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t20860_ok : checkTreeNode 11 72 8 [1,0,2,4,7,0,5,0,0,3] [] [] t20860 = true := by
  decide +kernel
def t20859 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t20859_ok : checkTreeNode 11 72 8 [1,7,2,4,0,0,5,0,0,3] [] [] t20859 = true := by
  decide +kernel
def t20858 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t20858_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,5,0,0,3] [7] [] t20858 = true := by
  decide +kernel
def t20857 : CertTree := (.branch false t43035 [(1,t43036),(4,t43037),(6,t43038),(7,t43039)])
theorem t20857_ok : checkTreeNode 11 72 8 [1,0,2,4,0,5,0,0,7,3] [] [] t20857 = true := by
  dsimp only [t20857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43035_ok,t43036_ok,t43037_ok,t43038_ok,t43039_ok]
  decide +kernel
def t20856 : CertTree := (.branch false t43030 [(1,t43031),(4,t43032),(6,t43033),(8,t43034)])
theorem t20856_ok : checkTreeNode 11 72 8 [1,0,2,4,0,5,0,7,0,3] [] [] t20856 = true := by
  dsimp only [t20856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43030_ok,t43031_ok,t43032_ok,t43033_ok,t43034_ok]
  decide +kernel
def t20855 : CertTree := (.branch false t43025 [(1,t43026),(4,t43027),(7,t43028),(8,t43029)])
theorem t20855_ok : checkTreeNode 11 72 8 [1,0,2,4,0,5,7,0,0,3] [] [] t20855 = true := by
  dsimp only [t20855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43025_ok,t43026_ok,t43027_ok,t43028_ok,t43029_ok]
  decide +kernel
def t20854 : CertTree := (.dual 10000 [(185,p 0xaaaa90730739439c81ce31a3082),(926,p 0x2aaaa41cc1ce5122082),(185,p 0x2aaa641cc1ce5122082),(371,p 0x1554f1ce60e1882)] [])
theorem t20854_ok : checkTreeNode 11 72 8 [1,0,2,4,7,5,0,0,0,3] [] [] t20854 = true := by
  decide +kernel
def t20853 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t20853_ok : checkTreeNode 11 72 8 [1,7,2,4,0,5,0,0,0,3] [] [] t20853 = true := by
  decide +kernel
def t20852 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t20852_ok : checkTreeNode 11 72 8 [1,0,2,4,0,5,0,0,0,3] [7] [] t20852 = true := by
  decide +kernel
def t7695 : CertTree := (.branch false t20870 [(1,t20871),(4,t20872),(5,t20873),(6,t20874),(7,t20875)])
theorem t7695_ok : checkTreeNode 11 72 7 [1,0,2,4,0,0,0,0,5,3] [] [] t7695 = true := by
  dsimp only [t7695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20870_ok,t20871_ok,t20872_ok,t20873_ok,t20874_ok,t20875_ok]
  decide +kernel
def t7694 : CertTree := (.branch false t20864 [(1,t20865),(4,t20866),(5,t20867),(6,t20868),(8,t20869)])
theorem t7694_ok : checkTreeNode 11 72 7 [1,0,2,4,0,0,0,5,0,3] [] [] t7694 = true := by
  dsimp only [t7694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20864_ok,t20865_ok,t20866_ok,t20867_ok,t20868_ok,t20869_ok]
  decide +kernel
def t7693 : CertTree := (.branch false t20858 [(1,t20859),(4,t20860),(5,t20861),(7,t20862),(8,t20863)])
theorem t7693_ok : checkTreeNode 11 72 7 [1,0,2,4,0,0,5,0,0,3] [] [] t7693 = true := by
  dsimp only [t7693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20858_ok,t20859_ok,t20860_ok,t20861_ok,t20862_ok,t20863_ok]
  decide +kernel
def t7692 : CertTree := (.branch false t20852 [(1,t20853),(4,t20854),(6,t20855),(7,t20856),(8,t20857)])
theorem t7692_ok : checkTreeNode 11 72 7 [1,0,2,4,0,5,0,0,0,3] [] [] t7692 = true := by
  dsimp only [t7692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20852_ok,t20853_ok,t20854_ok,t20855_ok,t20856_ok,t20857_ok]
  decide +kernel
def t2220 : CertTree := (.advance 2 4 t7695)
theorem t2220_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,0,0,5,3] [] [] t2220 = true := by
  dsimp only [t2220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7695_ok]
  decide +kernel
def t2219 : CertTree := (.advance 2 4 t7694)
theorem t2219_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,0,5,0,3] [] [] t2219 = true := by
  dsimp only [t2219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7694_ok]
  decide +kernel
def t2218 : CertTree := (.advance 2 4 t7693)
theorem t2218_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,5,0,0,3] [] [] t2218 = true := by
  dsimp only [t2218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7693_ok]
  decide +kernel
def t2217 : CertTree := (.advance 2 4 t7692)
theorem t2217_ok : checkTreeNode 11 72 6 [1,0,2,4,0,5,0,0,0,3] [] [] t2217 = true := by
  dsimp only [t2217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7692_ok]
  decide +kernel
def t2216 : CertTree := (.dual 8 [(1,p 0x15555447314398818c3162882),(2,p 0x4a52)] [])
theorem t2216_ok : checkTreeNode 11 72 6 [1,0,2,4,5,0,0,0,0,3] [] [] t2216 = true := by
  decide +kernel
def t2215 : CertTree := (.conflictDup 0 2 2 4)
theorem t2215_ok : checkTreeNode 11 72 6 [1,5,2,4,0,0,0,0,0,3] [] [] t2215 = true := by
  decide +kernel
def t2214 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394818a3162882),(2,p 0x2aaaa89e314814a3122082),(2,p 0x1554f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t2214_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,0,0,0,3] [5] [] t2214 = true := by
  decide +kernel
def t442 : CertTree := (.branch false t2214 [(1,t2215),(4,t2216),(5,t2217),(6,t2218),(7,t2219),(8,t2220)])
theorem t442_ok : checkTreeNode 11 72 5 [1,0,2,4,0,0,0,0,0,3] [] [] t442 = true := by
  dsimp only [t442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2214_ok,t2215_ok,t2216_ok,t2217_ok,t2218_ok,t2219_ok,t2220_ok]
  decide +kernel
end Pure11L72
