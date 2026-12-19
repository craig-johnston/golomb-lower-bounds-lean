import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210878 : CertTree := (.conflictDup 5 8 8 10)
theorem t210878_ok : checkTreeNode 12 85 17 [3,9,1,0,8,6,11,4,16,5,2] [] [] t210878 = true := by
  decide +kernel
def t210877 : CertTree := (.conflictDup 2 4 5 7)
theorem t210877_ok : checkTreeNode 12 85 17 [3,9,1,16,8,6,11,4,0,5,2] [] [] t210877 = true := by
  decide +kernel
def t210876 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210876_ok : checkTreeNode 12 85 17 [3,9,1,0,8,6,11,4,0,5,2] [16] [] t210876 = true := by
  decide +kernel
def t210875 : CertTree := (.conflictDup 4 7 8 11)
theorem t210875_ok : checkTreeNode 12 85 17 [3,10,1,0,6,9,8,4,16,5,2] [] [] t210875 = true := by
  decide +kernel
def t210874 : CertTree := (.conflictDup 2 4 5 7)
theorem t210874_ok : checkTreeNode 12 85 17 [3,10,1,16,6,9,8,4,0,5,2] [] [] t210874 = true := by
  decide +kernel
def t210873 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210873_ok : checkTreeNode 12 85 17 [3,10,1,0,6,9,8,4,0,5,2] [16] [] t210873 = true := by
  decide +kernel
def t210872 : CertTree := (.conflictDup 5 8 8 11)
theorem t210872_ok : checkTreeNode 12 85 17 [3,9,1,0,6,8,11,4,16,5,2] [] [] t210872 = true := by
  decide +kernel
def t210871 : CertTree := (.conflictDup 2 5 5 8)
theorem t210871_ok : checkTreeNode 12 85 17 [3,9,1,16,6,8,11,4,0,5,2] [] [] t210871 = true := by
  decide +kernel
def t210870 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210870_ok : checkTreeNode 12 85 17 [3,9,1,0,6,8,11,4,0,5,2] [16] [] t210870 = true := by
  decide +kernel
def t210135 : CertTree := (.branch false t210876 [(3,t210877),(8,t210878)])
theorem t210135_ok : checkTreeNode 12 85 16 [3,9,1,0,8,6,11,4,0,5,2] [] [] t210135 = true := by
  dsimp only [t210135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210876_ok,t210877_ok,t210878_ok]
  decide +kernel
def t210134 : CertTree := (.branch false t210873 [(3,t210874),(8,t210875)])
theorem t210134_ok : checkTreeNode 12 85 16 [3,10,1,0,6,9,8,4,0,5,2] [] [] t210134 = true := by
  dsimp only [t210134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210873_ok,t210874_ok,t210875_ok]
  decide +kernel
def t210133 : CertTree := (.branch false t210870 [(3,t210871),(8,t210872)])
theorem t210133_ok : checkTreeNode 12 85 16 [3,9,1,0,6,8,11,4,0,5,2] [] [] t210133 = true := by
  dsimp only [t210133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210870_ok,t210871_ok,t210872_ok]
  decide +kernel
def t207706 : CertTree := (.advance 6 8 t210135)
theorem t207706_ok : checkTreeNode 12 85 15 [3,9,1,0,8,6,11,4,0,5,2] [] [] t207706 = true := by
  dsimp only [t207706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210135_ok]
  decide +kernel
def t207705 : CertTree := (.conflictDup 5 7 8 10)
theorem t207705_ok : checkTreeNode 12 85 15 [3,8,1,0,10,6,13,4,14,5,2] [] [] t207705 = true := by
  decide +kernel
def t207704 : CertTree := (.conflictDup 1 4 5 8)
theorem t207704_ok : checkTreeNode 12 85 15 [3,8,1,14,10,6,13,4,0,5,2] [] [] t207704 = true := by
  decide +kernel
def t207703 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207703_ok : checkTreeNode 12 85 15 [3,8,1,0,10,6,13,4,0,5,2] [14] [] t207703 = true := by
  decide +kernel
def t207702 : CertTree := (.advance 4 6 t210134)
theorem t207702_ok : checkTreeNode 12 85 15 [3,10,1,0,6,9,8,4,0,5,2] [] [] t207702 = true := by
  dsimp only [t207702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210134_ok]
  decide +kernel
def t207701 : CertTree := (.advance 6 8 t210133)
theorem t207701_ok : checkTreeNode 12 85 15 [3,9,1,0,6,8,11,4,0,5,2] [] [] t207701 = true := by
  dsimp only [t207701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210133_ok]
  decide +kernel
def t207700 : CertTree := (.conflictDup 5 7 7 10)
theorem t207700_ok : checkTreeNode 12 85 15 [3,8,1,0,6,10,13,4,14,5,2] [] [] t207700 = true := by
  decide +kernel
def t207699 : CertTree := (.conflictDup 1 4 5 7)
theorem t207699_ok : checkTreeNode 12 85 15 [3,8,1,14,6,10,13,4,0,5,2] [] [] t207699 = true := by
  decide +kernel
def t207698 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207698_ok : checkTreeNode 12 85 15 [3,8,1,0,6,10,13,4,0,5,2] [14] [] t207698 = true := by
  decide +kernel
def t200903 : CertTree := (.advance 4 6 t207706)
theorem t200903_ok : checkTreeNode 12 85 14 [3,9,1,0,8,6,11,4,0,5,2] [] [] t200903 = true := by
  dsimp only [t200903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207706_ok]
  decide +kernel
def t200902 : CertTree := (.dual 9999 [(714,p 0x890730739468c41842082102),(2143,p 0x111ce6122106)] [])
theorem t200902_ok : checkTreeNode 12 85 14 [3,8,1,0,10,6,0,4,13,5,2] [] [] t200902 = true := by
  decide +kernel
def t200901 : CertTree := (.branch false t207703 [(3,t207704),(8,t207705)])
theorem t200901_ok : checkTreeNode 12 85 14 [3,8,1,0,10,6,13,4,0,5,2] [] [] t200901 = true := by
  dsimp only [t200901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207703_ok,t207704_ok,t207705_ok]
  decide +kernel
def t200900 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t200900_ok : checkTreeNode 12 85 14 [3,8,1,13,10,6,0,4,0,5,2] [] [] t200900 = true := by
  decide +kernel
def t200899 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200899_ok : checkTreeNode 12 85 14 [3,8,1,0,10,6,0,4,0,5,2] [13] [] t200899 = true := by
  decide +kernel
def t200898 : CertTree := (.advance 0 3 t207702)
theorem t200898_ok : checkTreeNode 12 85 14 [3,10,1,0,6,9,8,4,0,5,2] [] [] t200898 = true := by
  dsimp only [t200898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207702_ok]
  decide +kernel
def t200897 : CertTree := (.advance 4 6 t207701)
theorem t200897_ok : checkTreeNode 12 85 14 [3,9,1,0,6,8,11,4,0,5,2] [] [] t200897 = true := by
  dsimp only [t200897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207701_ok]
  decide +kernel
def t200896 : CertTree := (.dual 5 [(1,p 0x2239cc2c520c2104)] [])
theorem t200896_ok : checkTreeNode 12 85 14 [3,8,1,0,6,10,0,4,13,5,2] [] [] t200896 = true := by
  decide +kernel
def t200895 : CertTree := (.branch false t207698 [(3,t207699),(8,t207700)])
theorem t200895_ok : checkTreeNode 12 85 14 [3,8,1,0,6,10,13,4,0,5,2] [] [] t200895 = true := by
  dsimp only [t200895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207698_ok,t207699_ok,t207700_ok]
  decide +kernel
def t200894 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200894_ok : checkTreeNode 12 85 14 [3,8,1,13,6,10,0,4,0,5,2] [] [] t200894 = true := by
  decide +kernel
def t200893 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200893_ok : checkTreeNode 12 85 14 [3,8,1,0,6,10,0,4,0,5,2] [13] [] t200893 = true := by
  decide +kernel
def t184981 : CertTree := (.advance 0 3 t200903)
theorem t184981_ok : checkTreeNode 12 85 13 [3,9,1,0,8,6,11,4,0,5,2] [] [] t184981 = true := by
  dsimp only [t184981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200903_ok]
  decide +kernel
def t184980 : CertTree := (.branch false t200899 [(3,t200900),(6,t200901),(8,t200902)])
theorem t184980_ok : checkTreeNode 12 85 13 [3,8,1,0,10,6,0,4,0,5,2] [] [] t184980 = true := by
  dsimp only [t184980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200899_ok,t200900_ok,t200901_ok,t200902_ok]
  decide +kernel
def t184979 : CertTree := (.advance 0 2 t200898)
theorem t184979_ok : checkTreeNode 12 85 13 [3,10,1,0,6,9,8,4,0,5,2] [] [] t184979 = true := by
  dsimp only [t184979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200898_ok]
  decide +kernel
def t184978 : CertTree := (.advance 0 3 t200897)
theorem t184978_ok : checkTreeNode 12 85 13 [3,9,1,0,6,8,11,4,0,5,2] [] [] t184978 = true := by
  dsimp only [t184978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200897_ok]
  decide +kernel
def t184977 : CertTree := (.branch false t200893 [(3,t200894),(6,t200895),(8,t200896)])
theorem t184977_ok : checkTreeNode 12 85 13 [3,8,1,0,6,10,0,4,0,5,2] [] [] t184977 = true := by
  dsimp only [t184977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200893_ok,t200894_ok,t200895_ok,t200896_ok]
  decide +kernel
def t155823 : CertTree := (.dual 9999 [(833,p 0x2641cc1ce51a2906),(1667,p 0x111ce6162106)] [])
theorem t155823_ok : checkTreeNode 12 85 12 [3,9,1,0,8,6,0,4,11,5,2] [] [] t155823 = true := by
  decide +kernel
def t155822 : CertTree := (.advance 0 2 t184981)
theorem t155822_ok : checkTreeNode 12 85 12 [3,9,1,0,8,6,11,4,0,5,2] [] [] t155822 = true := by
  dsimp only [t155822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184981_ok]
  decide +kernel
def t155821 : CertTree := (.conflictDup 0 2 2 4)
theorem t155821_ok : checkTreeNode 12 85 12 [3,9,1,11,8,6,0,4,0,5,2] [] [] t155821 = true := by
  decide +kernel
def t155820 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155820_ok : checkTreeNode 12 85 12 [3,9,1,0,8,6,0,4,0,5,2] [11] [] t155820 = true := by
  decide +kernel
def t155819 : CertTree := (.advance 0 3 t184980)
theorem t155819_ok : checkTreeNode 12 85 12 [3,8,1,0,10,6,0,4,0,5,2] [] [] t155819 = true := by
  dsimp only [t155819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184980_ok]
  decide +kernel
def t155818 : CertTree := (.advance 6 8 t184979)
theorem t155818_ok : checkTreeNode 12 85 12 [3,10,1,0,6,9,8,4,0,5,2] [] [] t155818 = true := by
  dsimp only [t155818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184979_ok]
  decide +kernel
def t155817 : CertTree := (.dual 9999 [(833,p 0x2641cc1ce51a2906),(1667,p 0x111ce6162106)] [])
theorem t155817_ok : checkTreeNode 12 85 12 [3,9,1,0,6,8,0,4,11,5,2] [] [] t155817 = true := by
  decide +kernel
def t155816 : CertTree := (.advance 0 2 t184978)
theorem t155816_ok : checkTreeNode 12 85 12 [3,9,1,0,6,8,11,4,0,5,2] [] [] t155816 = true := by
  dsimp only [t155816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184978_ok]
  decide +kernel
def t155815 : CertTree := (.conflictDup 0 2 2 4)
theorem t155815_ok : checkTreeNode 12 85 12 [3,9,1,11,6,8,0,4,0,5,2] [] [] t155815 = true := by
  decide +kernel
def t155814 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155814_ok : checkTreeNode 12 85 12 [3,9,1,0,6,8,0,4,0,5,2] [11] [] t155814 = true := by
  decide +kernel
def t155813 : CertTree := (.advance 0 3 t184977)
theorem t155813_ok : checkTreeNode 12 85 12 [3,8,1,0,6,10,0,4,0,5,2] [] [] t155813 = true := by
  dsimp only [t155813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184977_ok]
  decide +kernel
def t115801 : CertTree := (.conflictDup 5 7 8 10)
theorem t115801_ok : checkTreeNode 12 85 11 [3,0,1,0,8,6,9,4,10,5,2] [] [] t115801 = true := by
  decide +kernel
def t115800 : CertTree := (.conflictDup 2 5 5 8)
theorem t115800_ok : checkTreeNode 12 85 11 [3,0,1,10,8,6,9,4,0,5,2] [] [] t115800 = true := by
  decide +kernel
def t115799 : CertTree := (.conflictDup 0 2 6 8)
theorem t115799_ok : checkTreeNode 12 85 11 [3,10,1,0,8,6,9,4,0,5,2] [] [] t115799 = true := by
  decide +kernel
def t115798 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115798_ok : checkTreeNode 12 85 11 [3,0,1,0,8,6,9,4,0,5,2] [10] [] t115798 = true := by
  decide +kernel
def t115797 : CertTree := (.branch false t155820 [(3,t155821),(6,t155822),(8,t155823)])
theorem t115797_ok : checkTreeNode 12 85 11 [3,9,1,0,8,6,0,4,0,5,2] [] [] t115797 = true := by
  dsimp only [t115797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155820_ok,t155821_ok,t155822_ok,t155823_ok]
  decide +kernel
def t115796 : CertTree := (.dual 10 [(1,p 0x1120e61a58a41842082102),(2,p 0x4473986922106),(2,p 0x294a)] [])
theorem t115796_ok : checkTreeNode 12 85 11 [3,8,1,0,0,6,0,4,10,5,2] [] [] t115796 = true := by
  decide +kernel
def t115795 : CertTree := (.dual 10001 [(1667,p 0x5c94a06922106),(3333,p 0x94a46922106)] [])
theorem t115795_ok : checkTreeNode 12 85 11 [3,8,1,0,0,6,10,4,0,5,2] [] [] t115795 = true := by
  decide +kernel
def t115794 : CertTree := (.advance 0 2 t155819)
theorem t115794_ok : checkTreeNode 12 85 11 [3,8,1,0,10,6,0,4,0,5,2] [] [] t115794 = true := by
  dsimp only [t115794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155819_ok]
  decide +kernel
def t115793 : CertTree := (.conflictDup 0 2 2 4)
theorem t115793_ok : checkTreeNode 12 85 11 [3,8,1,10,0,6,0,4,0,5,2] [] [] t115793 = true := by
  decide +kernel
def t115792 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t115792_ok : checkTreeNode 12 85 11 [3,8,1,0,0,6,0,4,0,5,2] [10] [] t115792 = true := by
  decide +kernel
def t115791 : CertTree := (.conflictDup 5 7 8 11)
theorem t115791_ok : checkTreeNode 12 85 11 [3,0,1,0,6,9,8,4,10,5,2] [] [] t115791 = true := by
  decide +kernel
def t115790 : CertTree := (.conflictDup 2 5 5 7)
theorem t115790_ok : checkTreeNode 12 85 11 [3,0,1,10,6,9,8,4,0,5,2] [] [] t115790 = true := by
  decide +kernel
def t115789 : CertTree := (.advance 1 3 t155818)
theorem t115789_ok : checkTreeNode 12 85 11 [3,10,1,0,6,9,8,4,0,5,2] [] [] t115789 = true := by
  dsimp only [t115789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155818_ok]
  decide +kernel
def t115788 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115788_ok : checkTreeNode 12 85 11 [3,0,1,0,6,9,8,4,0,5,2] [10] [] t115788 = true := by
  decide +kernel
def t115787 : CertTree := (.conflictDup 5 7 8 11)
theorem t115787_ok : checkTreeNode 12 85 11 [3,0,1,0,6,8,9,4,10,5,2] [] [] t115787 = true := by
  decide +kernel
def t115786 : CertTree := (.conflictDup 2 5 5 7)
theorem t115786_ok : checkTreeNode 12 85 11 [3,0,1,10,6,8,9,4,0,5,2] [] [] t115786 = true := by
  decide +kernel
def t115785 : CertTree := (.conflictDup 0 2 6 8)
theorem t115785_ok : checkTreeNode 12 85 11 [3,10,1,0,6,8,9,4,0,5,2] [] [] t115785 = true := by
  decide +kernel
def t115784 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115784_ok : checkTreeNode 12 85 11 [3,0,1,0,6,8,9,4,0,5,2] [10] [] t115784 = true := by
  decide +kernel
def t115783 : CertTree := (.branch false t155814 [(3,t155815),(6,t155816),(8,t155817)])
theorem t115783_ok : checkTreeNode 12 85 11 [3,9,1,0,6,8,0,4,0,5,2] [] [] t115783 = true := by
  dsimp only [t115783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155814_ok,t155815_ok,t155816_ok,t155817_ok]
  decide +kernel
def t115782 : CertTree := (.dual 10000 [(64,p 0x1344731468c41852082902),(1082,p 0x1344731468a41842082102),(128,p 0x1144731458841842082102),(382,p 0x113c63142908),(382,p 0xf3463142108),(64,p 0x79a318a),(382,p 0x1e318c)] [])
theorem t115782_ok : checkTreeNode 12 85 11 [3,8,1,0,6,0,0,4,10,5,2] [] [] t115782 = true := by
  decide +kernel
def t115781 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e44831468c41852082902),(1,p 0x5cb4a04a4e44831458a41842082102),(2,p 0x318c)] [])
theorem t115781_ok : checkTreeNode 12 85 11 [3,8,1,0,6,0,10,4,0,5,2] [] [] t115781 = true := by
  decide +kernel
def t115780 : CertTree := (.advance 0 2 t155813)
theorem t115780_ok : checkTreeNode 12 85 11 [3,8,1,0,6,10,0,4,0,5,2] [] [] t115780 = true := by
  dsimp only [t115780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155813_ok]
  decide +kernel
def t115779 : CertTree := (.conflictDup 0 2 2 4)
theorem t115779_ok : checkTreeNode 12 85 11 [3,8,1,10,6,0,0,4,0,5,2] [] [] t115779 = true := by
  decide +kernel
def t115778 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t115778_ok : checkTreeNode 12 85 11 [3,8,1,0,6,0,0,4,0,5,2] [10] [] t115778 = true := by
  decide +kernel
def t76621 : CertTree := (.conflictDup 4 6 8 10)
theorem t76621_ok : checkTreeNode 12 85 10 [3,0,1,0,8,6,0,4,9,5,2] [] [] t76621 = true := by
  decide +kernel
def t76620 : CertTree := (.branch false t115798 [(1,t115799),(3,t115800),(8,t115801)])
theorem t76620_ok : checkTreeNode 12 85 10 [3,0,1,0,8,6,9,4,0,5,2] [] [] t76620 = true := by
  dsimp only [t76620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115798_ok,t115799_ok,t115800_ok,t115801_ok]
  decide +kernel
def t76619 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76619_ok : checkTreeNode 12 85 10 [3,0,1,9,8,6,0,4,0,5,2] [] [] t76619 = true := by
  decide +kernel
def t76618 : CertTree := (.advance 1 3 t115797)
theorem t76618_ok : checkTreeNode 12 85 10 [3,9,1,0,8,6,0,4,0,5,2] [] [] t76618 = true := by
  dsimp only [t76618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115797_ok]
  decide +kernel
def t76617 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76617_ok : checkTreeNode 12 85 10 [3,0,1,0,8,6,0,4,0,5,2] [9] [] t76617 = true := by
  decide +kernel
def t76616 : CertTree := (.branch false t115792 [(3,t115793),(4,t115794),(6,t115795),(8,t115796)])
theorem t76616_ok : checkTreeNode 12 85 10 [3,8,1,0,0,6,0,4,0,5,2] [] [] t76616 = true := by
  dsimp only [t76616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115792_ok,t115793_ok,t115794_ok,t115795_ok,t115796_ok]
  decide +kernel
def t76615 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76615_ok : checkTreeNode 12 85 10 [3,0,1,0,6,0,8,4,9,5,2] [] [] t76615 = true := by
  decide +kernel
def t76614 : CertTree := (.branch false t115788 [(1,t115789),(3,t115790),(8,t115791)])
theorem t76614_ok : checkTreeNode 12 85 10 [3,0,1,0,6,9,8,4,0,5,2] [] [] t76614 = true := by
  dsimp only [t76614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115788_ok,t115789_ok,t115790_ok,t115791_ok]
  decide +kernel
def t76613 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76613_ok : checkTreeNode 12 85 10 [3,0,1,9,6,0,8,4,0,5,2] [] [] t76613 = true := by
  decide +kernel
def t76612 : CertTree := (.conflictDup 0 2 6 8)
theorem t76612_ok : checkTreeNode 12 85 10 [3,9,1,0,6,0,8,4,0,5,2] [] [] t76612 = true := by
  decide +kernel
def t76611 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76611_ok : checkTreeNode 12 85 10 [3,0,1,0,6,0,8,4,0,5,2] [9] [] t76611 = true := by
  decide +kernel
def t76610 : CertTree := (.conflictDup 4 6 8 10)
theorem t76610_ok : checkTreeNode 12 85 10 [3,0,1,0,6,8,0,4,9,5,2] [] [] t76610 = true := by
  decide +kernel
def t76609 : CertTree := (.branch false t115784 [(1,t115785),(3,t115786),(8,t115787)])
theorem t76609_ok : checkTreeNode 12 85 10 [3,0,1,0,6,8,9,4,0,5,2] [] [] t76609 = true := by
  dsimp only [t76609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115784_ok,t115785_ok,t115786_ok,t115787_ok]
  decide +kernel
def t76608 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76608_ok : checkTreeNode 12 85 10 [3,0,1,9,6,8,0,4,0,5,2] [] [] t76608 = true := by
  decide +kernel
def t76607 : CertTree := (.advance 1 3 t115783)
theorem t76607_ok : checkTreeNode 12 85 10 [3,9,1,0,6,8,0,4,0,5,2] [] [] t76607 = true := by
  dsimp only [t76607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115783_ok]
  decide +kernel
def t76606 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76606_ok : checkTreeNode 12 85 10 [3,0,1,0,6,8,0,4,0,5,2] [9] [] t76606 = true := by
  decide +kernel
def t76605 : CertTree := (.branch false t115778 [(3,t115779),(5,t115780),(6,t115781),(8,t115782)])
theorem t76605_ok : checkTreeNode 12 85 10 [3,8,1,0,6,0,0,4,0,5,2] [] [] t76605 = true := by
  dsimp only [t76605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115778_ok,t115779_ok,t115780_ok,t115781_ok,t115782_ok]
  decide +kernel
def t41424 : CertTree := (.dual 10002 [(311,p 0x2e49cc44f1883162882),(75,p 0x2a41cc3cd1483122082),(634,p 0x2641cc3cd1483122082),(112,p 0x2639cc3cb1483122082),(74,p 0x2639cc3cb14830e1882),(249,p 0x1e39cc3c910830e1882),(75,p 0x1e39cc34910830e1882),(174,p 0x1e39cc18a50e1882),(75,p 0x39ce18a50e1882)] [])
theorem t41424_ok : checkTreeNode 12 85 9 [3,0,1,0,0,6,0,4,8,5,2] [] [] t41424 = true := by
  decide +kernel
def t41423 : CertTree := (.dual 10004 [(217,p 0xb96940b49c524c44f1c83162882),(653,p 0xb96940b49c4a4c44d1883122082),(1087,p 0x4a5234910830e1882)] [])
theorem t41423_ok : checkTreeNode 12 85 9 [3,0,1,0,0,6,8,4,0,5,2] [] [] t41423 = true := by
  decide +kernel
def t41422 : CertTree := (.branch false t76617 [(1,t76618),(3,t76619),(6,t76620),(8,t76621)])
theorem t41422_ok : checkTreeNode 12 85 9 [3,0,1,0,8,6,0,4,0,5,2] [] [] t41422 = true := by
  dsimp only [t41422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76617_ok,t76618_ok,t76619_ok,t76620_ok,t76621_ok]
  decide +kernel
def t41421 : CertTree := (.dual 10003 [(70,p 0xb9694172ce622414820a31e3082),(210,p 0xb96941320e61e314818a3122082),(979,p 0xb96941320e61e314814a3122082),(210,p 0xb92941120e61e314814a3122082),(209,p 0x2239cc14a50e1882)] [])
theorem t41421_ok : checkTreeNode 12 85 9 [3,0,1,8,0,6,0,4,0,5,2] [] [] t41421 = true := by
  decide +kernel
def t41420 : CertTree := (.advance 1 3 t76616)
theorem t41420_ok : checkTreeNode 12 85 9 [3,8,1,0,0,6,0,4,0,5,2] [] [] t41420 = true := by
  dsimp only [t41420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76616_ok]
  decide +kernel
def t41419 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41419_ok : checkTreeNode 12 85 9 [3,0,1,0,0,6,0,4,0,5,2] [8] [] t41419 = true := by
  decide +kernel
def t41418 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t41418_ok : checkTreeNode 12 85 9 [3,0,1,0,6,0,0,4,8,5,2] [] [] t41418 = true := by
  decide +kernel
def t41417 : CertTree := (.branch false t76611 [(1,t76612),(3,t76613),(5,t76614),(8,t76615)])
theorem t41417_ok : checkTreeNode 12 85 9 [3,0,1,0,6,0,8,4,0,5,2] [] [] t41417 = true := by
  dsimp only [t41417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76611_ok,t76612_ok,t76613_ok,t76614_ok,t76615_ok]
  decide +kernel
def t41416 : CertTree := (.branch false t76606 [(1,t76607),(3,t76608),(6,t76609),(8,t76610)])
theorem t41416_ok : checkTreeNode 12 85 9 [3,0,1,0,6,8,0,4,0,5,2] [] [] t41416 = true := by
  dsimp only [t41416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76606_ok,t76607_ok,t76608_ok,t76609_ok,t76610_ok]
  decide +kernel
def t41415 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41415_ok : checkTreeNode 12 85 9 [3,0,1,8,6,0,0,4,0,5,2] [] [] t41415 = true := by
  decide +kernel
def t41414 : CertTree := (.advance 1 3 t76605)
theorem t41414_ok : checkTreeNode 12 85 9 [3,8,1,0,6,0,0,4,0,5,2] [] [] t41414 = true := by
  dsimp only [t41414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76605_ok]
  decide +kernel
def t41413 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41413_ok : checkTreeNode 12 85 9 [3,0,1,0,6,0,0,4,0,5,2] [8] [] t41413 = true := by
  decide +kernel
def t20477 : CertTree := (.branch false t41419 [(1,t41420),(3,t41421),(4,t41422),(6,t41423),(8,t41424)])
theorem t20477_ok : checkTreeNode 12 85 8 [3,0,1,0,0,6,0,4,0,5,2] [] [] t20477 = true := by
  dsimp only [t20477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41419_ok,t41420_ok,t41421_ok,t41422_ok,t41423_ok,t41424_ok]
  decide +kernel
def t20476 : CertTree := (.branch false t41413 [(1,t41414),(3,t41415),(5,t41416),(6,t41417),(8,t41418)])
theorem t20476_ok : checkTreeNode 12 85 8 [3,0,1,0,6,0,0,4,0,5,2] [] [] t20476 = true := by
  dsimp only [t20476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41413_ok,t41414_ok,t41415_ok,t41416_ok,t41417_ok,t41418_ok]
  decide +kernel
def t20475 : CertTree := (.dual 10004 [(132,p 0x2e59cc54f1c831a3082),(131,p 0x2e59cc44d1883122082),(790,p 0x2641cc3cd1483122082),(789,p 0x1e39cc34910830e1882)] [])
theorem t20475_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,0,4,7,6,2] [] [] t20475 = true := by
  decide +kernel
def t20474 : CertTree := (.dual 10003 [(435,p 0xb96940b49c4a4c44d1883162882),(435,p 0x5cb4a05a4e44d1883162082),(869,p 0x525234910830e1882)] [])
theorem t20474_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,7,4,0,6,2] [] [] t20474 = true := by
  decide +kernel
def t20473 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20473_ok : checkTreeNode 12 85 8 [3,0,1,0,7,5,0,4,0,6,2] [] [] t20473 = true := by
  decide +kernel
def t20472 : CertTree := (.conflictDup 2 4 9 11)
theorem t20472_ok : checkTreeNode 12 85 8 [3,0,1,7,0,5,0,4,0,6,2] [] [] t20472 = true := by
  decide +kernel
def t20471 : CertTree := (.conflictDup 1 3 9 11)
theorem t20471_ok : checkTreeNode 12 85 8 [3,7,1,0,0,5,0,4,0,6,2] [] [] t20471 = true := by
  decide +kernel
def t20470 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20470_ok : checkTreeNode 12 85 8 [3,0,1,0,0,5,0,4,0,6,2] [7] [] t20470 = true := by
  decide +kernel
def t20469 : CertTree := (.dual 16 [(3,p 0x2278e628b14830e1882),(1,p 0x1e78e628b14830e1882)] [])
theorem t20469_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,0,4,7,6,2] [] [] t20469 = true := by
  decide +kernel
def t20468 : CertTree := (.dual 10000 [(217,p 0xb96940b49c990628f1883162882),(761,p 0xb96940b49c990628d1883162882),(218,p 0x12948f18c50e1882),(326,p 0x18c60e1882)] [])
theorem t20468_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,7,4,0,6,2] [] [] t20468 = true := by
  decide +kernel
def t20467 : CertTree := (.dual 10000 [(1154,p 0xb96941320e610728d1883122082),(192,p 0xb96941320e610728b14830e1882),(577,p 0x4a521ce70e1882)] [])
theorem t20467_ok : checkTreeNode 12 85 8 [3,0,1,0,5,7,0,4,0,6,2] [] [] t20467 = true := by
  decide +kernel
def t20466 : CertTree := (.conflictDup 2 4 9 11)
theorem t20466_ok : checkTreeNode 12 85 8 [3,0,1,7,5,0,0,4,0,6,2] [] [] t20466 = true := by
  decide +kernel
def t20465 : CertTree := (.conflictDup 1 3 9 11)
theorem t20465_ok : checkTreeNode 12 85 8 [3,7,1,0,5,0,0,4,0,6,2] [] [] t20465 = true := by
  decide +kernel
def t20464 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20464_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,0,4,0,6,2] [7] [] t20464 = true := by
  decide +kernel
def t9486 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t9486_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,0,4,6,5,2] [] [] t9486 = true := by
  decide +kernel
def t9485 : CertTree := (.dual 10002 [(417,p 0x172d2816939144d1883162882),(833,p 0x172d2812939144b1483122082),(417,p 0x12949134910830e1882)] [])
theorem t9485_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,6,4,0,5,2] [] [] t9485 = true := by
  decide +kernel
def t9484 : CertTree := (.advance 9 11 t20477)
theorem t9484_ok : checkTreeNode 12 85 7 [3,0,1,0,0,6,0,4,0,5,2] [] [] t9484 = true := by
  dsimp only [t9484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20477_ok]
  decide +kernel
def t9483 : CertTree := (.advance 9 11 t20476)
theorem t9483_ok : checkTreeNode 12 85 7 [3,0,1,0,6,0,0,4,0,5,2] [] [] t9483 = true := by
  dsimp only [t9483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20476_ok]
  decide +kernel
def t9482 : CertTree := (.conflictDup 2 4 9 11)
theorem t9482_ok : checkTreeNode 12 85 7 [3,0,1,6,0,0,0,4,0,5,2] [] [] t9482 = true := by
  decide +kernel
def t9481 : CertTree := (.conflictDup 1 3 9 11)
theorem t9481_ok : checkTreeNode 12 85 7 [3,6,1,0,0,0,0,4,0,5,2] [] [] t9481 = true := by
  decide +kernel
def t9480 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t9480_ok : checkTreeNode 12 85 7 [3,0,1,0,0,0,0,4,0,5,2] [6] [] t9480 = true := by
  decide +kernel
def t9479 : CertTree := (.branch false t20470 [(1,t20471),(3,t20472),(4,t20473),(6,t20474),(8,t20475)])
theorem t9479_ok : checkTreeNode 12 85 7 [3,0,1,0,0,5,0,4,0,6,2] [] [] t9479 = true := by
  dsimp only [t9479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20470_ok,t20471_ok,t20472_ok,t20473_ok,t20474_ok,t20475_ok]
  decide +kernel
def t9478 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t9478_ok : checkTreeNode 12 85 7 [3,0,1,0,0,5,0,4,6,0,2] [] [] t9478 = true := by
  decide +kernel
def t9477 : CertTree := (.dual 10000 [(714,p 0x2eb96940b49c4a4c44f1883162882),(953,p 0xbaa4a5034910830e1882),(238,p 0x16a50b10840a1082)] [])
theorem t9477_ok : checkTreeNode 12 85 7 [3,0,1,0,0,5,6,4,0,0,2] [] [] t9477 = true := by
  decide +kernel
def t9476 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9476_ok : checkTreeNode 12 85 7 [3,0,1,0,6,5,0,4,0,0,2] [] [] t9476 = true := by
  decide +kernel
def t9475 : CertTree := (.dual 10003 [(1429,p 0x2eb96941320e61e314818a3122082),(714,p 0x16a50f1ce60a1082)] [])
theorem t9475_ok : checkTreeNode 12 85 7 [3,0,1,6,0,5,0,4,0,0,2] [] [] t9475 = true := by
  decide +kernel
def t9474 : CertTree := (.dual 10000 [(370,p 0x2eb96941324e62268c41852082102),(741,p 0x2eb96941320e61e68a41842082102),(741,p 0xba64a504473986922106),(370,p 0xb92948739c314a),(556,p 0x5a94)] [])
theorem t9474_ok : checkTreeNode 12 85 7 [3,6,1,0,0,5,0,4,0,0,2] [] [] t9474 = true := by
  decide +kernel
def t9473 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t9473_ok : checkTreeNode 12 85 7 [3,0,1,0,0,5,0,4,0,0,2] [6] [] t9473 = true := by
  decide +kernel
def t9472 : CertTree := (.branch false t20464 [(1,t20465),(3,t20466),(5,t20467),(6,t20468),(8,t20469)])
theorem t9472_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,0,4,0,6,2] [] [] t9472 = true := by
  dsimp only [t9472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20464_ok,t20465_ok,t20466_ok,t20467_ok,t20468_ok,t20469_ok]
  decide +kernel
def t9471 : CertTree := (.dual 10002 [(556,p 0x2e5a922d482e992628d1883162882),(277,p 0x2e5a922d4826990628d1883162882),(278,p 0x2e5a922d482678c628b14830e1882),(556,p 0x5cb52479a318a10840e1882)] [])
theorem t9471_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,0,4,6,0,2] [] [] t9471 = true := by
  decide +kernel
def t9470 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9470_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,6,4,0,0,2] [] [] t9470 = true := by
  decide +kernel
def t9469 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9469_ok : checkTreeNode 12 85 7 [3,0,1,0,5,6,0,4,0,0,2] [] [] t9469 = true := by
  decide +kernel
def t9468 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t9468_ok : checkTreeNode 12 85 7 [3,0,1,6,5,0,0,4,0,0,2] [] [] t9468 = true := by
  decide +kernel
def t9467 : CertTree := (.dual 10000 [(556,p 0x2eb96941744831468c41852082902),(555,p 0x2eb96941344831458a41852082902),(1111,p 0x5c94a479a318a)] [])
theorem t9467_ok : checkTreeNode 12 85 7 [3,6,1,0,5,0,0,4,0,0,2] [] [] t9467 = true := by
  decide +kernel
def t9466 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t9466_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,0,4,0,0,2] [6] [] t9466 = true := by
  decide +kernel
def t3750 : CertTree := (.dual 10001 [(714,p 0x175513cd1883122082),(476,p 0x174cf3cb14830e1882),(239,p 0x1344f3cb14830e1882),(714,p 0x113cf34910830e1882)] [])
theorem t3750_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,0,4,5,2] [] [] t3750 = true := by
  decide +kernel
def t3749 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d34cd1883162882),(334,p 0x5cb5245a904d33cd1483122082),(500,p 0x5cb5245a904d13cd1483122082),(166,p 0x5cb5245a904cf34b10830e1882),(334,p 0xb96a48f34d10840e1882),(166,p 0xd14a50a1082)] [])
theorem t3749_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,5,4,0,2] [] [] t3749 = true := by
  decide +kernel
def t3748 : CertTree := (.dual 10000 [(476,p 0x5cb524b96839344f1c83162882),(476,p 0x5cb524a92838f3cb1483121882),(715,p 0x5cb524990838f34910830e1882),(238,p 0x172d4910840f34910830e1882)] [])
theorem t3748_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,5,0,4,0,2] [] [] t3748 = true := by
  decide +kernel
def t3747 : CertTree := (.dual 10 [(1,p 0x5cb524ba649cc3cd1883122082),(1,p 0x5cb52499e39cc3c910830e1882)] [])
theorem t3747_ok : checkTreeNode 12 85 6 [3,0,1,0,0,5,0,0,4,0,2] [] [] t3747 = true := by
  decide +kernel
def t3746 : CertTree := (.dual 16 [(1,p 0x5cb524bae990628d1883162882),(1,p 0x5cb5249a278e628b14830e1882),(1,p 0x5cb52499e78c628910830e1882)] [])
theorem t3746_ok : checkTreeNode 12 85 6 [3,0,1,0,5,0,0,0,4,0,2] [] [] t3746 = true := by
  decide +kernel
def t3745 : CertTree := (.dual 10002 [(294,p 0x5cb524bae99e39481ca3162882),(294,p 0x5cb524ba689e314818a3122082),(588,p 0x5cb524ba689e314814a3122082),(295,p 0x5cb5249a279a294814a3122082),(294,p 0xb96a48f1cc60a1082)] [])
theorem t3745_ok : checkTreeNode 12 85 6 [3,0,1,5,0,0,0,0,4,0,2] [] [] t3745 = true := by
  decide +kernel
def t3744 : CertTree := (.dual 10002 [(980,p 0x5cb524ba689e68a41842082102),(196,p 0x5cb524aa679e58a41842082102),(99,p 0x5cb5249a679e58a41842082102),(196,p 0x172d492699e6922106),(490,p 0x172d492679a6922106),(1274,p 0x79a294a),(98,p 0x1e318c)] [])
theorem t3744_ok : checkTreeNode 12 85 6 [3,5,1,0,0,0,0,0,4,0,2] [] [] t3744 = true := by
  decide +kernel
def t3743 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f1883162882),(1,p 0xb96a4974d13cd1483122082),(2,p 0xb96a4974513cd1083122082),(3,p 0x2e5a924513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t3743_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,0,4,0,2] [5] [] t3743 = true := by
  decide +kernel
def t3742 : CertTree := (.branch false t9480 [(1,t9481),(3,t9482),(4,t9483),(5,t9484),(6,t9485),(8,t9486)])
theorem t3742_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,4,0,5,2] [] [] t3742 = true := by
  dsimp only [t3742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9480_ok,t9481_ok,t9482_ok,t9483_ok,t9484_ok,t9485_ok,t9486_ok]
  decide +kernel
def t3741 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d34cd1883162882),(334,p 0x5cb5245a904d33cd1483122082),(500,p 0x5cb5245a904d13cd1483122082),(166,p 0x5cb5245a904cf34b10830e1882),(334,p 0xb96a48f34d10840e1882),(166,p 0xd14a50a1082)] [])
theorem t3741_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,4,5,0,2] [] [] t3741 = true := by
  decide +kernel
def t3740 : CertTree := (.dual 10000 [(638,p 0x5d72d2816939344f1883162882),(107,p 0x5d72d2816939344b1483162882),(106,p 0x5d72d2816939144b1483162882),(106,p 0x5d72d2816939144b1483122082),(320,p 0xb9294912c910830e1882),(319,p 0xb92948f14a50e1882)] [])
theorem t3740_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,5,4,0,0,2] [] [] t3740 = true := by
  decide +kernel
def t3739 : CertTree := (.branch false t9473 [(1,t9474),(3,t9475),(4,t9476),(6,t9477),(8,t9478),(9,t9479)])
theorem t3739_ok : checkTreeNode 12 85 6 [3,0,1,0,0,5,0,4,0,0,2] [] [] t3739 = true := by
  dsimp only [t3739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9473_ok,t9474_ok,t9475_ok,t9476_ok,t9477_ok,t9478_ok,t9479_ok]
  decide +kernel
def t3738 : CertTree := (.branch false t9466 [(1,t9467),(3,t9468),(5,t9469),(6,t9470),(8,t9471),(9,t9472)])
theorem t3738_ok : checkTreeNode 12 85 6 [3,0,1,0,5,0,0,4,0,0,2] [] [] t3738 = true := by
  dsimp only [t3738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9466_ok,t9467_ok,t9468_ok,t9469_ok,t9470_ok,t9471_ok,t9472_ok]
  decide +kernel
def t3737 : CertTree := (.dual 9999 [(274,p 0x5d72d282e9a241481ca3162882),(274,p 0x5d72d282689e314818a3122082),(411,p 0x5d72d282689a314814a3122082),(616,p 0x5d725282289a294814a3122082),(274,p 0x2d4a1e318c)] [])
theorem t3737_ok : checkTreeNode 12 85 6 [3,0,1,5,0,0,0,4,0,0,2] [] [] t3737 = true := by
  decide +kernel
def t3736 : CertTree := (.dual 2 [(1,p 0x174c94a089a6922106)] [])
theorem t3736_ok : checkTreeNode 12 85 6 [3,5,1,0,0,0,0,4,0,0,2] [] [] t3736 = true := by
  decide +kernel
def t3735 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f1883162882),(1,p 0xbae5a504d13cd1483122082),(2,p 0xbae5a504513cd1083122082),(3,p 0xb9694913cd14840e1882),(1,p 0x16a50f34b10840a1082)] [])
theorem t3735_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,4,0,0,2] [5] [] t3735 = true := by
  decide +kernel
def t1235 : CertTree := (.dual 400 [(22,p 0xbaebae89062883106962882),(2,p 0xbaebae88e62873105962882),(18,p 0xbaeba678e62873105962882),(13,p 0x2eba279a318a18c40a1082),(19,p 0x5d344f18c60a1082)] [])
theorem t1235_ok : checkTreeNode 12 85 5 [2,0,0,1,4,0,0,0,0,0,3] [] [] t1235 = true := by
  decide +kernel
def t1234 : CertTree := (.dual 10001 [(60,p 0xbaeba689e39481ca3162882),(181,p 0xbaeba689e39481ca3122082),(964,p 0xbaeba689e314814a3122082),(60,p 0xbaeaa689e314814a3122082),(181,p 0xbae9a289e314814a3122082),(120,p 0x5d74513cd14a4122082),(121,p 0x174d144f14a50e1882)] [])
theorem t1234_ok : checkTreeNode 12 85 5 [2,0,4,1,0,0,0,0,0,0,3] [] [] t1234 = true := by
  decide +kernel
def t1232 : CertTree := (.dual 48 [(2,p 0x175d75d34472906962882),(1,p 0x175d74d13c62905922082),(2,p 0x175d74513c62904922082),(3,p 0x175d144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t1232_ok : checkTreeNode 12 85 5 [2,0,0,1,0,0,0,0,0,0,3] [4] [] t1232 = true := by
  decide +kernel
def t1221 : CertTree := (.dual 10003 [(1429,p 0x172d6a2eba689e39482c418820c2),(1428,p 0x5ad6)] [])
theorem t1221_ok : checkTreeNode 12 85 5 [2,3,0,1,0,0,0,0,0,4,0] [] [] t1221 = true := by
  decide +kernel
def t1220 : CertTree := (.dual 10003 [(1429,p 0x175cb524ba689e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t1220_ok : checkTreeNode 12 85 5 [2,3,0,1,0,0,0,0,4,0,0] [] [] t1220 = true := by
  decide +kernel
def t1219 : CertTree := (.dual 10003 [(1429,p 0x175d72d282689e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t1219_ok : checkTreeNode 12 85 5 [2,3,0,1,0,0,0,4,0,0,0] [] [] t1219 = true := by
  decide +kernel
def t1218 : CertTree := (.dual 10003 [(1429,p 0x175d75c941c89e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t1218_ok : checkTreeNode 12 85 5 [2,3,0,1,0,0,4,0,0,0,0] [] [] t1218 = true := by
  decide +kernel
def t1217 : CertTree := (.dual 10003 [(233,p 0x175d75d72ce62641483c618830c2),(465,p 0x175d75d120e61e394824418820c2),(232,p 0x175d75d120e61e314824418820c2),(465,p 0x175d755120e61e314824418820c2),(465,p 0xbaa4a52),(3954,p 0x5ad6)] [])
theorem t1217_ok : checkTreeNode 12 85 5 [2,3,0,1,0,4,0,0,0,0,0] [] [] t1217 = true := by
  decide +kernel
def t1216 : CertTree := (.conflictDup 0 2 3 5)
theorem t1216_ok : checkTreeNode 12 85 5 [2,3,0,1,4,0,0,0,0,0,0] [] [] t1216 = true := by
  decide +kernel
def t1215 : CertTree := (.conflictDup 0 2 2 4)
theorem t1215_ok : checkTreeNode 12 85 5 [2,3,4,1,0,0,0,0,0,0,0] [] [] t1215 = true := by
  decide +kernel
def t1214 : CertTree := (.dual 48 [(2,p 0x2ebaebae9a2394834518828c2),(1,p 0x2ebaeba689e31482c418820c2),(2,p 0x2ebaeba289e314824418820c2),(3,p 0x2ebae8a279a29481c318818c2),(1,p 0x172d4a2279a294a),(15,p 0x5ad6)] [])
theorem t1214_ok : checkTreeNode 12 85 5 [2,3,0,1,0,0,0,0,0,0,0] [4] [] t1214 = true := by
  decide +kernel
def t1213 : CertTree := (.dual 10002 [(244,p 0x2eba689e31062cb),(61,p 0x2e9a279a29062cb),(549,p 0x2e9a279a2906249),(61,p 0x2e99e7962906249),(183,p 0x2e99e7962906247),(61,p 0x2699e7962906247),(670,p 0x2679e79221061c7)] [])
theorem t1213_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,0,0,4,3,2] [] [] t1213 = true := by
  decide +kernel
def t1212 : CertTree := (.dual 10000 [(444,p 0x5cb4a09a289a31062c9),(889,p 0x5cb4a09a28962906249),(111,p 0x5cb4a08a26962906249),(223,p 0x79a294a1c7),(444,p 0xc6303)] [])
theorem t1212_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,0,4,0,3,2] [] [] t1212 = true := by
  decide +kernel
def t1211 : CertTree := (.dual 10000 [(117,p 0x5d72d072689e39062cb),(430,p 0x5d72d072689e31062cb),(117,p 0x5d72d072289e31062cb),(78,p 0x5d72d07227962906249),(860,p 0x5d121071e69221061c7),(195,p 0x4d121071e59221061c7),(3203,p 0x3)] [])
theorem t1211_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,4,0,0,3,2] [] [] t1211 = true := by
  decide +kernel
def t1210 : CertTree := (.dual 10000 [(769,p 0x5d74c839889a3106249),(385,p 0x5d744839879a2106249),(384,p 0x5d144839879221061c7),(385,p 0x5d13c739869221061c7),(3077,p 0x3)] [])
theorem t1210_ok : checkTreeNode 12 85 5 [0,0,1,0,0,4,0,0,0,3,2] [] [] t1210 = true := by
  decide +kernel
def t1209 : CertTree := (.dual 10001 [(539,p 0x5d75d120c51a31062c9),(49,p 0x5d74d120c51a3106247),(294,p 0x5d744f1cc5162906247),(393,p 0x5d344f1cc5162906247),(294,p 0x5d344f1cc51629061c7),(98,p 0x5d144f1cc51221061c7),(490,p 0x2279a318a1c3),(3970,p 0x3)] [])
theorem t1209_ok : checkTreeNode 12 85 5 [0,0,1,0,4,0,0,0,0,3,2] [] [] t1209 = true := by
  decide +kernel
def t1208 : CertTree := (.conflictDup 2 4 9 11)
theorem t1208_ok : checkTreeNode 12 85 5 [0,0,1,4,0,0,0,0,0,3,2] [] [] t1208 = true := by
  decide +kernel
def t1207 : CertTree := (.conflictDup 1 3 9 11)
theorem t1207_ok : checkTreeNode 12 85 5 [0,4,1,0,0,0,0,0,0,3,2] [] [] t1207 = true := by
  decide +kernel
def t1205 : CertTree := (.dual 48 [(2,p 0xbaeba689e31062cb),(1,p 0xbae9a279a2906249),(2,p 0xbae8a279a2106249),(3,p 0x2e8a279a29081c7),(1,p 0x89e6962108145),(15,p 0x3)] [])
theorem t1205_ok : checkTreeNode 12 85 5 [0,0,1,0,0,0,0,0,0,3,2] [4] [] t1205 = true := by
  decide +kernel
def t1176 : CertTree := (.branch false t3743 [(1,t3744),(3,t3745),(4,t3746),(5,t3747),(6,t3748),(7,t3749),(9,t3750)])
theorem t1176_ok : checkTreeNode 12 85 5 [3,0,1,0,0,0,0,0,4,0,2] [] [] t1176 = true := by
  dsimp only [t1176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3743_ok,t3744_ok,t3745_ok,t3746_ok,t3747_ok,t3748_ok,t3749_ok,t3750_ok]
  decide +kernel
def t1175 : CertTree := (.branch false t3735 [(1,t3736),(3,t3737),(4,t3738),(5,t3739),(6,t3740),(8,t3741),(9,t3742)])
theorem t1175_ok : checkTreeNode 12 85 5 [3,0,1,0,0,0,0,4,0,0,2] [] [] t1175 = true := by
  dsimp only [t1175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3735_ok,t3736_ok,t3737_ok,t3738_ok,t3739_ok,t3740_ok,t3741_ok,t3742_ok]
  decide +kernel
end Pure12L85
