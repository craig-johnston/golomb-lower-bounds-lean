import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t219737 : CertTree := (.conflictDup 4 6 7 9)
theorem t219737_ok : checkTreeNode 11 72 14 [3,8,0,6,1,13,2,10,4,5] [] [] t219737 = true := by
  decide +kernel
def t219736 : CertTree := (.conflictDup 2 4 7 10)
theorem t219736_ok : checkTreeNode 11 72 14 [3,8,13,6,1,0,2,10,4,5] [] [] t219736 = true := by
  decide +kernel
def t219735 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219735_ok : checkTreeNode 11 72 14 [3,8,0,6,1,0,2,10,4,5] [13] [] t219735 = true := by
  decide +kernel
def t219734 : CertTree := (.conflictDup 4 7 7 9)
theorem t219734_ok : checkTreeNode 11 72 14 [3,4,0,8,1,13,2,10,6,5] [] [] t219734 = true := by
  decide +kernel
def t219733 : CertTree := (.conflictDup 2 4 7 10)
theorem t219733_ok : checkTreeNode 11 72 14 [3,4,13,8,1,0,2,10,6,5] [] [] t219733 = true := by
  decide +kernel
def t219732 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219732_ok : checkTreeNode 11 72 14 [3,4,0,8,1,0,2,10,6,5] [13] [] t219732 = true := by
  decide +kernel
def t206699 : CertTree := (.branch false t219735 [(2,t219736),(5,t219737)])
theorem t206699_ok : checkTreeNode 11 72 13 [3,8,0,6,1,0,2,10,4,5] [] [] t206699 = true := by
  dsimp only [t206699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219735_ok,t219736_ok,t219737_ok]
  decide +kernel
def t206698 : CertTree := (.branch false t219732 [(2,t219733),(5,t219734)])
theorem t206698_ok : checkTreeNode 11 72 13 [3,4,0,8,1,0,2,10,6,5] [] [] t206698 = true := by
  dsimp only [t206698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219732_ok,t219733_ok,t219734_ok]
  decide +kernel
def t182043 : CertTree := (.advance 6 8 t206699)
theorem t182043_ok : checkTreeNode 11 72 12 [3,8,0,6,1,0,2,10,4,5] [] [] t182043 = true := by
  dsimp only [t182043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206699_ok]
  decide +kernel
def t182042 : CertTree := (.advance 6 8 t206698)
theorem t182042_ok : checkTreeNode 11 72 12 [3,4,0,8,1,0,2,10,6,5] [] [] t182042 = true := by
  dsimp only [t182042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206698_ok]
  decide +kernel
def t148806 : CertTree := (.advance 0 2 t182043)
theorem t148806_ok : checkTreeNode 11 72 11 [3,8,0,6,1,0,2,10,4,5] [] [] t148806 = true := by
  dsimp only [t148806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182043_ok]
  decide +kernel
def t148805 : CertTree := (.conflictDup 0 2 4 6)
theorem t148805_ok : checkTreeNode 11 72 11 [3,8,0,6,1,10,2,0,4,5] [] [] t148805 = true := by
  decide +kernel
def t148804 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148804_ok : checkTreeNode 11 72 11 [3,8,10,6,1,0,2,0,4,5] [] [] t148804 = true := by
  decide +kernel
def t148803 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t148803_ok : checkTreeNode 11 72 11 [3,8,0,6,1,0,2,0,4,5] [10] [] t148803 = true := by
  decide +kernel
def t148802 : CertTree := (.conflictDup 0 3 6 8)
theorem t148802_ok : checkTreeNode 11 72 11 [3,5,4,0,1,0,2,10,7,6] [] [] t148802 = true := by
  decide +kernel
def t148801 : CertTree := (.conflictDup 4 7 8 10)
theorem t148801_ok : checkTreeNode 11 72 11 [3,5,4,0,1,10,2,0,7,6] [] [] t148801 = true := by
  decide +kernel
def t148800 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t148800_ok : checkTreeNode 11 72 11 [3,5,4,10,1,0,2,0,7,6] [] [] t148800 = true := by
  decide +kernel
def t148799 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148799_ok : checkTreeNode 11 72 11 [3,5,4,0,1,0,2,0,7,6] [10] [] t148799 = true := by
  decide +kernel
def t148798 : CertTree := (.advance 8 10 t182042)
theorem t148798_ok : checkTreeNode 11 72 11 [3,4,0,8,1,0,2,10,6,5] [] [] t148798 = true := by
  dsimp only [t148798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182042_ok]
  decide +kernel
def t148797 : CertTree := (.conflictDup 4 6 8 10)
theorem t148797_ok : checkTreeNode 11 72 11 [3,4,0,8,1,10,2,0,6,5] [] [] t148797 = true := by
  decide +kernel
def t148796 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148796_ok : checkTreeNode 11 72 11 [3,4,10,8,1,0,2,0,6,5] [] [] t148796 = true := by
  decide +kernel
def t148795 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t148795_ok : checkTreeNode 11 72 11 [3,4,0,8,1,0,2,0,6,5] [10] [] t148795 = true := by
  decide +kernel
def t148794 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t148794_ok : checkTreeNode 11 72 11 [3,4,0,0,1,10,2,6,9,5] [] [] t148794 = true := by
  decide +kernel
def t148793 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t148793_ok : checkTreeNode 11 72 11 [3,4,0,10,1,0,2,6,9,5] [] [] t148793 = true := by
  decide +kernel
def t148792 : CertTree := (.conflictDup 1 3 8 10)
theorem t148792_ok : checkTreeNode 11 72 11 [3,4,10,0,1,0,2,6,9,5] [] [] t148792 = true := by
  decide +kernel
def t148791 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148791_ok : checkTreeNode 11 72 11 [3,4,0,0,1,0,2,6,9,5] [10] [] t148791 = true := by
  decide +kernel
def t148790 : CertTree := (.conflictDup 0 3 6 8)
theorem t148790_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,2,10,8,6] [] [] t148790 = true := by
  decide +kernel
def t148789 : CertTree := (.conflictDup 0 3 5 7)
theorem t148789_ok : checkTreeNode 11 72 11 [3,4,5,0,1,10,2,0,8,6] [] [] t148789 = true := by
  decide +kernel
def t148788 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t148788_ok : checkTreeNode 11 72 11 [3,4,5,10,1,0,2,0,8,6] [] [] t148788 = true := by
  decide +kernel
def t148787 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148787_ok : checkTreeNode 11 72 11 [3,4,5,0,1,0,2,0,8,6] [10] [] t148787 = true := by
  decide +kernel
def t109496 : CertTree := (.branch false t148803 [(2,t148804),(5,t148805),(7,t148806)])
theorem t109496_ok : checkTreeNode 11 72 10 [3,8,0,6,1,0,2,0,4,5] [] [] t109496 = true := by
  dsimp only [t109496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148803_ok,t148804_ok,t148805_ok,t148806_ok]
  decide +kernel
def t109495 : CertTree := (.conflictDup 0 3 6 9)
theorem t109495_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,2,9,4,6] [] [] t109495 = true := by
  decide +kernel
def t109494 : CertTree := (.conflictDup 4 6 8 10)
theorem t109494_ok : checkTreeNode 11 72 10 [3,5,7,0,1,9,2,0,4,6] [] [] t109494 = true := by
  decide +kernel
def t109493 : CertTree := (.conflictDup 3 5 8 10)
theorem t109493_ok : checkTreeNode 11 72 10 [3,5,7,9,1,0,2,0,4,6] [] [] t109493 = true := by
  decide +kernel
def t109492 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109492_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,2,0,4,6] [9] [] t109492 = true := by
  decide +kernel
def t109491 : CertTree := (.branch false t148799 [(3,t148800),(5,t148801),(7,t148802)])
theorem t109491_ok : checkTreeNode 11 72 10 [3,5,4,0,1,0,2,0,7,6] [] [] t109491 = true := by
  dsimp only [t109491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148799_ok,t148800_ok,t148801_ok,t148802_ok]
  decide +kernel
def t109490 : CertTree := (.conflictDup 5 7 8 10)
theorem t109490_ok : checkTreeNode 11 72 10 [3,4,0,0,1,9,2,8,6,5] [] [] t109490 = true := by
  decide +kernel
def t109489 : CertTree := (.conflictDup 3 5 6 8)
theorem t109489_ok : checkTreeNode 11 72 10 [3,4,0,9,1,0,2,8,6,5] [] [] t109489 = true := by
  decide +kernel
def t109488 : CertTree := (.conflictDup 0 3 6 9)
theorem t109488_ok : checkTreeNode 11 72 10 [3,4,9,0,1,0,2,8,6,5] [] [] t109488 = true := by
  decide +kernel
def t109487 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109487_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,2,8,6,5] [9] [] t109487 = true := by
  decide +kernel
def t109486 : CertTree := (.branch false t148795 [(2,t148796),(5,t148797),(7,t148798)])
theorem t109486_ok : checkTreeNode 11 72 10 [3,4,0,8,1,0,2,0,6,5] [] [] t109486 = true := by
  dsimp only [t109486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148795_ok,t148796_ok,t148797_ok,t148798_ok]
  decide +kernel
def t109485 : CertTree := (.conflictDup 6 8 8 10)
theorem t109485_ok : checkTreeNode 11 72 10 [3,4,8,0,1,0,2,9,6,5] [] [] t109485 = true := by
  decide +kernel
def t109484 : CertTree := (.conflictDup 5 7 8 10)
theorem t109484_ok : checkTreeNode 11 72 10 [3,4,8,0,1,9,2,0,6,5] [] [] t109484 = true := by
  decide +kernel
def t109483 : CertTree := (.dual 10000 [(526,p 0x2a520e4483143988),(527,p 0x2a520e3c73143188),(526,p 0x1525071e398a)] [])
theorem t109483_ok : checkTreeNode 11 72 10 [3,4,8,9,1,0,2,0,6,5] [] [] t109483 = true := by
  decide +kernel
def t109482 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109482_ok : checkTreeNode 11 72 10 [3,4,8,0,1,0,2,0,6,5] [9] [] t109482 = true := by
  decide +kernel
def t109481 : CertTree := (.branch false t148791 [(2,t148792),(3,t148793),(5,t148794)])
theorem t109481_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,2,6,9,5] [] [] t109481 = true := by
  dsimp only [t109481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148791_ok,t148792_ok,t148793_ok,t148794_ok]
  decide +kernel
def t109480 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t109480_ok : checkTreeNode 11 72 10 [3,4,0,0,1,9,2,6,0,5] [] [] t109480 = true := by
  decide +kernel
def t109479 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t109479_ok : checkTreeNode 11 72 10 [3,4,0,9,1,0,2,6,0,5] [] [] t109479 = true := by
  decide +kernel
def t109478 : CertTree := (.dual 13 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x15292814939120c5162906)] [])
theorem t109478_ok : checkTreeNode 11 72 10 [3,4,9,0,1,0,2,6,0,5] [] [] t109478 = true := by
  decide +kernel
def t109477 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t109477_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,2,6,0,5] [9] [] t109477 = true := by
  decide +kernel
def t109476 : CertTree := (.conflictDup 5 7 8 10)
theorem t109476_ok : checkTreeNode 11 72 10 [3,4,0,0,1,9,2,8,5,6] [] [] t109476 = true := by
  decide +kernel
def t109475 : CertTree := (.conflictDup 3 5 6 8)
theorem t109475_ok : checkTreeNode 11 72 10 [3,4,0,9,1,0,2,8,5,6] [] [] t109475 = true := by
  decide +kernel
def t109474 : CertTree := (.conflictDup 1 3 7 9)
theorem t109474_ok : checkTreeNode 11 72 10 [3,4,9,0,1,0,2,8,5,6] [] [] t109474 = true := by
  decide +kernel
def t109473 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109473_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,2,8,5,6] [9] [] t109473 = true := by
  decide +kernel
def t109472 : CertTree := (.conflictDup 6 8 8 10)
theorem t109472_ok : checkTreeNode 11 72 10 [3,4,8,0,1,0,2,9,5,6] [] [] t109472 = true := by
  decide +kernel
def t109471 : CertTree := (.conflictDup 5 7 8 10)
theorem t109471_ok : checkTreeNode 11 72 10 [3,4,8,0,1,9,2,0,5,6] [] [] t109471 = true := by
  decide +kernel
def t109470 : CertTree := (.dual 10000 [(526,p 0x2a520e4483143988),(527,p 0x2a520e3c73143188),(526,p 0x1525071e398a)] [])
theorem t109470_ok : checkTreeNode 11 72 10 [3,4,8,9,1,0,2,0,5,6] [] [] t109470 = true := by
  decide +kernel
def t109469 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109469_ok : checkTreeNode 11 72 10 [3,4,8,0,1,0,2,0,5,6] [9] [] t109469 = true := by
  decide +kernel
def t109468 : CertTree := (.branch false t148787 [(3,t148788),(5,t148789),(7,t148790)])
theorem t109468_ok : checkTreeNode 11 72 10 [3,4,5,0,1,0,2,0,8,6] [] [] t109468 = true := by
  dsimp only [t109468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148787_ok,t148788_ok,t148789_ok,t148790_ok]
  decide +kernel
def t69889 : CertTree := (.dual 10 [(1,p 0x99262873105962882),(1,p 0x38a1082)] [])
theorem t69889_ok : checkTreeNode 11 72 9 [3,0,0,6,1,0,2,8,4,5] [] [] t69889 = true := by
  decide +kernel
def t69888 : CertTree := (.conflictDup 4 6 8 10)
theorem t69888_ok : checkTreeNode 11 72 9 [3,0,0,6,1,8,2,0,4,5] [] [] t69888 = true := by
  decide +kernel
def t69887 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69887_ok : checkTreeNode 11 72 9 [3,0,8,6,1,0,2,0,4,5] [] [] t69887 = true := by
  decide +kernel
def t69886 : CertTree := (.advance 8 10 t109496)
theorem t69886_ok : checkTreeNode 11 72 9 [3,8,0,6,1,0,2,0,4,5] [] [] t69886 = true := by
  dsimp only [t69886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109496_ok]
  decide +kernel
def t69885 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t69885_ok : checkTreeNode 11 72 9 [3,0,0,6,1,0,2,0,4,5] [8] [] t69885 = true := by
  decide +kernel
def t69884 : CertTree := (.conflictDup 0 2 6 8)
theorem t69884_ok : checkTreeNode 11 72 9 [3,7,6,0,1,0,2,8,4,5] [] [] t69884 = true := by
  decide +kernel
def t69883 : CertTree := (.conflictDup 4 6 8 10)
theorem t69883_ok : checkTreeNode 11 72 9 [3,7,6,0,1,8,2,0,4,5] [] [] t69883 = true := by
  decide +kernel
def t69882 : CertTree := (.conflictDup 3 5 8 10)
theorem t69882_ok : checkTreeNode 11 72 9 [3,7,6,8,1,0,2,0,4,5] [] [] t69882 = true := by
  decide +kernel
def t69881 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69881_ok : checkTreeNode 11 72 9 [3,7,6,0,1,0,2,0,4,5] [8] [] t69881 = true := by
  decide +kernel
def t69880 : CertTree := (.branch false t109492 [(3,t109493),(5,t109494),(7,t109495)])
theorem t69880_ok : checkTreeNode 11 72 9 [3,5,7,0,1,0,2,0,4,6] [] [] t69880 = true := by
  dsimp only [t69880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109492_ok,t109493_ok,t109494_ok,t109495_ok]
  decide +kernel
def t69879 : CertTree := (.conflictDup 1 3 6 8)
theorem t69879_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,2,8,7,5] [] [] t69879 = true := by
  decide +kernel
def t69878 : CertTree := (.conflictDup 1 3 5 7)
theorem t69878_ok : checkTreeNode 11 72 9 [3,6,4,0,1,8,2,0,7,5] [] [] t69878 = true := by
  decide +kernel
def t69877 : CertTree := (.conflictDup 2 4 8 10)
theorem t69877_ok : checkTreeNode 11 72 9 [3,6,4,8,1,0,2,0,7,5] [] [] t69877 = true := by
  decide +kernel
def t69876 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69876_ok : checkTreeNode 11 72 9 [3,6,4,0,1,0,2,0,7,5] [8] [] t69876 = true := by
  decide +kernel
def t69875 : CertTree := (.advance 1 3 t109491)
theorem t69875_ok : checkTreeNode 11 72 9 [3,5,4,0,1,0,2,0,7,6] [] [] t69875 = true := by
  dsimp only [t69875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109491_ok]
  decide +kernel
def t69874 : CertTree := (.branch false t109487 [(2,t109488),(3,t109489),(5,t109490)])
theorem t69874_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,2,8,6,5] [] [] t69874 = true := by
  dsimp only [t69874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109487_ok,t109488_ok,t109489_ok,t109490_ok]
  decide +kernel
def t69873 : CertTree := (.conflictDup 4 7 8 10)
theorem t69873_ok : checkTreeNode 11 72 9 [3,4,0,0,1,8,2,0,6,5] [] [] t69873 = true := by
  decide +kernel
def t69872 : CertTree := (.advance 3 5 t109486)
theorem t69872_ok : checkTreeNode 11 72 9 [3,4,0,8,1,0,2,0,6,5] [] [] t69872 = true := by
  dsimp only [t69872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109486_ok]
  decide +kernel
def t69871 : CertTree := (.branch false t109482 [(3,t109483),(5,t109484),(7,t109485)])
theorem t69871_ok : checkTreeNode 11 72 9 [3,4,8,0,1,0,2,0,6,5] [] [] t69871 = true := by
  dsimp only [t69871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109482_ok,t109483_ok,t109484_ok,t109485_ok]
  decide +kernel
def t69870 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69870_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,2,0,6,5] [8] [] t69870 = true := by
  decide +kernel
def t69869 : CertTree := (.branch false t109477 [(2,t109478),(3,t109479),(5,t109480),(8,t109481)])
theorem t69869_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,2,6,0,5] [] [] t69869 = true := by
  dsimp only [t69869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109477_ok,t109478_ok,t109479_ok,t109480_ok,t109481_ok]
  decide +kernel
def t69868 : CertTree := (.conflictDup 0 3 8 10)
theorem t69868_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,2,0,8,5] [] [] t69868 = true := by
  decide +kernel
def t69867 : CertTree := (.conflictDup 1 3 6 8)
theorem t69867_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,2,8,0,5] [] [] t69867 = true := by
  decide +kernel
def t69866 : CertTree := (.conflictDup 1 3 5 7)
theorem t69866_ok : checkTreeNode 11 72 9 [3,4,6,0,1,8,2,0,0,5] [] [] t69866 = true := by
  decide +kernel
def t69865 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t69865_ok : checkTreeNode 11 72 9 [3,4,6,8,1,0,2,0,0,5] [] [] t69865 = true := by
  decide +kernel
def t69864 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69864_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,2,0,0,5] [8] [] t69864 = true := by
  decide +kernel
def t69863 : CertTree := (.branch false t109473 [(2,t109474),(3,t109475),(5,t109476)])
theorem t69863_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,2,8,5,6] [] [] t69863 = true := by
  dsimp only [t69863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109473_ok,t109474_ok,t109475_ok,t109476_ok]
  decide +kernel
def t69862 : CertTree := (.conflictDup 4 7 8 10)
theorem t69862_ok : checkTreeNode 11 72 9 [3,4,0,0,1,8,2,0,5,6] [] [] t69862 = true := by
  decide +kernel
def t69861 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t69861_ok : checkTreeNode 11 72 9 [3,4,0,8,1,0,2,0,5,6] [] [] t69861 = true := by
  decide +kernel
def t69860 : CertTree := (.branch false t109469 [(3,t109470),(5,t109471),(7,t109472)])
theorem t69860_ok : checkTreeNode 11 72 9 [3,4,8,0,1,0,2,0,5,6] [] [] t69860 = true := by
  dsimp only [t69860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109469_ok,t109470_ok,t109471_ok,t109472_ok]
  decide +kernel
def t69859 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69859_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,2,0,5,6] [8] [] t69859 = true := by
  decide +kernel
def t69858 : CertTree := (.advance 1 3 t109468)
theorem t69858_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,2,0,8,6] [] [] t69858 = true := by
  dsimp only [t69858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109468_ok]
  decide +kernel
def t69857 : CertTree := (.dual 11 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x54a4a04a4e3c73142908)] [])
theorem t69857_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,2,8,0,6] [] [] t69857 = true := by
  decide +kernel
def t69856 : CertTree := (.conflictDup 1 3 4 6)
theorem t69856_ok : checkTreeNode 11 72 9 [3,4,5,0,1,8,2,0,0,6] [] [] t69856 = true := by
  decide +kernel
def t69855 : CertTree := (.conflictDup 1 3 3 5)
theorem t69855_ok : checkTreeNode 11 72 9 [3,4,5,8,1,0,2,0,0,6] [] [] t69855 = true := by
  decide +kernel
def t69854 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69854_ok : checkTreeNode 11 72 9 [3,4,5,0,1,0,2,0,0,6] [8] [] t69854 = true := by
  decide +kernel
def t38046 : CertTree := (.branch false t69885 [(1,t69886),(2,t69887),(5,t69888),(7,t69889)])
theorem t38046_ok : checkTreeNode 11 72 8 [3,0,0,6,1,0,2,0,4,5] [] [] t38046 = true := by
  dsimp only [t38046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69885_ok,t69886_ok,t69887_ok,t69888_ok,t69889_ok]
  decide +kernel
def t38045 : CertTree := (.conflictDup 6 8 8 10)
theorem t38045_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,2,7,4,5] [] [] t38045 = true := by
  decide +kernel
def t38044 : CertTree := (.conflictDup 5 7 8 10)
theorem t38044_ok : checkTreeNode 11 72 8 [3,0,6,0,1,7,2,0,4,5] [] [] t38044 = true := by
  decide +kernel
def t38043 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t38043_ok : checkTreeNode 11 72 8 [3,0,6,7,1,0,2,0,4,5] [] [] t38043 = true := by
  decide +kernel
def t38042 : CertTree := (.branch false t69881 [(3,t69882),(5,t69883),(7,t69884)])
theorem t38042_ok : checkTreeNode 11 72 8 [3,7,6,0,1,0,2,0,4,5] [] [] t38042 = true := by
  dsimp only [t38042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69881_ok,t69882_ok,t69883_ok,t69884_ok]
  decide +kernel
def t38041 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38041_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,2,0,4,5] [7] [] t38041 = true := by
  decide +kernel
def t38040 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38040_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,2,7,4,6] [] [] t38040 = true := by
  decide +kernel
def t38039 : CertTree := (.conflictDup 4 7 8 10)
theorem t38039_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,2,0,4,6] [] [] t38039 = true := by
  decide +kernel
def t38038 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t38038_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,2,0,4,6] [] [] t38038 = true := by
  decide +kernel
def t38037 : CertTree := (.conflictDup 0 2 8 10)
theorem t38037_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,2,0,4,6] [] [] t38037 = true := by
  decide +kernel
def t38036 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38036_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,2,0,4,6] [7] [] t38036 = true := by
  decide +kernel
def t38035 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t38035_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,2,7,4,6] [] [] t38035 = true := by
  decide +kernel
def t38034 : CertTree := (.conflictDup 4 7 8 10)
theorem t38034_ok : checkTreeNode 11 72 8 [3,5,0,0,1,7,2,0,4,6] [] [] t38034 = true := by
  decide +kernel
def t38033 : CertTree := (.conflictDup 0 2 3 5)
theorem t38033_ok : checkTreeNode 11 72 8 [3,5,0,7,1,0,2,0,4,6] [] [] t38033 = true := by
  decide +kernel
def t38032 : CertTree := (.advance 0 2 t69880)
theorem t38032_ok : checkTreeNode 11 72 8 [3,5,7,0,1,0,2,0,4,6] [] [] t38032 = true := by
  dsimp only [t38032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69880_ok]
  decide +kernel
def t38031 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38031_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,2,0,4,6] [7] [] t38031 = true := by
  decide +kernel
def t38030 : CertTree := (.conflictDup 1 3 8 10)
theorem t38030_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,2,0,4,7] [] [] t38030 = true := by
  decide +kernel
def t38029 : CertTree := (.conflictDup 1 3 7 9)
theorem t38029_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,2,7,4,0] [] [] t38029 = true := by
  decide +kernel
def t38028 : CertTree := (.conflictDup 0 2 4 6)
theorem t38028_ok : checkTreeNode 11 72 8 [3,5,6,0,1,7,2,0,4,0] [] [] t38028 = true := by
  decide +kernel
def t38027 : CertTree := (.conflictDup 0 2 3 5)
theorem t38027_ok : checkTreeNode 11 72 8 [3,5,6,7,1,0,2,0,4,0] [] [] t38027 = true := by
  decide +kernel
def t38026 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t38026_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,2,0,4,0] [7] [] t38026 = true := by
  decide +kernel
def t38025 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38025_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,2,7,6,5] [] [] t38025 = true := by
  decide +kernel
def t38024 : CertTree := (.dual 9998 [(625,p 0x2a520e290614828f1c831a3082),(208,p 0x2a520e290614828f14830e1882),(834,p 0xa1082)] [])
theorem t38024_ok : checkTreeNode 11 72 8 [3,0,4,0,1,7,2,0,6,5] [] [] t38024 = true := by
  decide +kernel
def t38023 : CertTree := (.conflictDup 2 4 8 10)
theorem t38023_ok : checkTreeNode 11 72 8 [3,0,4,7,1,0,2,0,6,5] [] [] t38023 = true := by
  decide +kernel
def t38022 : CertTree := (.conflictDup 1 3 8 10)
theorem t38022_ok : checkTreeNode 11 72 8 [3,7,4,0,1,0,2,0,6,5] [] [] t38022 = true := by
  decide +kernel
def t38021 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38021_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,2,0,6,5] [7] [] t38021 = true := by
  decide +kernel
def t38020 : CertTree := (.branch false t69876 [(3,t69877),(5,t69878),(7,t69879)])
theorem t38020_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,2,0,7,5] [] [] t38020 = true := by
  dsimp only [t38020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69876_ok,t69877_ok,t69878_ok,t69879_ok]
  decide +kernel
def t38019 : CertTree := (.conflictDup 0 2 6 8)
theorem t38019_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,2,7,0,5] [] [] t38019 = true := by
  decide +kernel
def t38018 : CertTree := (.conflictDup 0 2 5 7)
theorem t38018_ok : checkTreeNode 11 72 8 [3,6,4,0,1,7,2,0,0,5] [] [] t38018 = true := by
  decide +kernel
def t38017 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t38017_ok : checkTreeNode 11 72 8 [3,6,4,7,1,0,2,0,0,5] [] [] t38017 = true := by
  decide +kernel
def t38016 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38016_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,2,0,0,5] [7] [] t38016 = true := by
  decide +kernel
def t38015 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38015_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,2,7,5,6] [] [] t38015 = true := by
  decide +kernel
def t38014 : CertTree := (.dual 9998 [(625,p 0x2a520e290614828f1c831a3082),(208,p 0x2a520e290614828f14830e1882),(834,p 0xa1082)] [])
theorem t38014_ok : checkTreeNode 11 72 8 [3,0,4,0,1,7,2,0,5,6] [] [] t38014 = true := by
  decide +kernel
def t38013 : CertTree := (.conflictDup 2 4 8 10)
theorem t38013_ok : checkTreeNode 11 72 8 [3,0,4,7,1,0,2,0,5,6] [] [] t38013 = true := by
  decide +kernel
def t38012 : CertTree := (.conflictDup 1 3 8 10)
theorem t38012_ok : checkTreeNode 11 72 8 [3,7,4,0,1,0,2,0,5,6] [] [] t38012 = true := by
  decide +kernel
def t38011 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38011_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,2,0,5,6] [7] [] t38011 = true := by
  decide +kernel
def t38010 : CertTree := (.advance 0 2 t69875)
theorem t38010_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,2,0,7,6] [] [] t38010 = true := by
  dsimp only [t38010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69875_ok]
  decide +kernel
def t38009 : CertTree := (.conflictDup 1 3 6 8)
theorem t38009_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,2,7,0,6] [] [] t38009 = true := by
  decide +kernel
def t38008 : CertTree := (.conflictDup 1 3 5 7)
theorem t38008_ok : checkTreeNode 11 72 8 [3,5,4,0,1,7,2,0,0,6] [] [] t38008 = true := by
  decide +kernel
def t38007 : CertTree := (.conflictDup 0 2 3 5)
theorem t38007_ok : checkTreeNode 11 72 8 [3,5,4,7,1,0,2,0,0,6] [] [] t38007 = true := by
  decide +kernel
def t38006 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38006_ok : checkTreeNode 11 72 8 [3,5,4,0,1,0,2,0,0,6] [7] [] t38006 = true := by
  decide +kernel
def t38005 : CertTree := (.branch false t69870 [(2,t69871),(3,t69872),(5,t69873),(7,t69874)])
theorem t38005_ok : checkTreeNode 11 72 8 [3,4,0,0,1,0,2,0,6,5] [] [] t38005 = true := by
  dsimp only [t38005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69870_ok,t69871_ok,t69872_ok,t69873_ok,t69874_ok]
  decide +kernel
def t38004 : CertTree := (.advance 6 8 t69869)
theorem t38004_ok : checkTreeNode 11 72 8 [3,4,0,0,1,0,2,6,0,5] [] [] t38004 = true := by
  dsimp only [t38004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69869_ok]
  decide +kernel
def t38003 : CertTree := (.branch false t69864 [(3,t69865),(5,t69866),(7,t69867),(8,t69868)])
theorem t38003_ok : checkTreeNode 11 72 8 [3,4,6,0,1,0,2,0,0,5] [] [] t38003 = true := by
  dsimp only [t38003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69864_ok,t69865_ok,t69866_ok,t69867_ok,t69868_ok]
  decide +kernel
def t38002 : CertTree := (.branch false t69859 [(2,t69860),(3,t69861),(5,t69862),(7,t69863)])
theorem t38002_ok : checkTreeNode 11 72 8 [3,4,0,0,1,0,2,0,5,6] [] [] t38002 = true := by
  dsimp only [t38002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69859_ok,t69860_ok,t69861_ok,t69862_ok,t69863_ok]
  decide +kernel
def t38001 : CertTree := (.branch false t69854 [(3,t69855),(5,t69856),(7,t69857),(8,t69858)])
theorem t38001_ok : checkTreeNode 11 72 8 [3,4,5,0,1,0,2,0,0,6] [] [] t38001 = true := by
  dsimp only [t38001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69854_ok,t69855_ok,t69856_ok,t69857_ok,t69858_ok]
  decide +kernel
def t18027 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18027_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,2,6,4,5] [] [] t18027 = true := by
  decide +kernel
def t18026 : CertTree := (.conflictDup 4 7 8 10)
theorem t18026_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,2,0,4,5] [] [] t18026 = true := by
  decide +kernel
def t18025 : CertTree := (.advance 3 5 t38046)
theorem t18025_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,2,0,4,5] [] [] t18025 = true := by
  dsimp only [t18025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38046_ok]
  decide +kernel
def t18024 : CertTree := (.branch false t38041 [(1,t38042),(3,t38043),(5,t38044),(7,t38045)])
theorem t18024_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,2,0,4,5] [] [] t18024 = true := by
  dsimp only [t18024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38041_ok,t38042_ok,t38043_ok,t38044_ok,t38045_ok]
  decide +kernel
def t18023 : CertTree := (.conflictDup 0 2 8 10)
theorem t18023_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,2,0,4,5] [] [] t18023 = true := by
  decide +kernel
def t18022 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18022_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,2,0,4,5] [6] [] t18022 = true := by
  decide +kernel
def t18021 : CertTree := (.branch false t38036 [(1,t38037),(3,t38038),(5,t38039),(7,t38040)])
theorem t18021_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,2,0,4,6] [] [] t18021 = true := by
  dsimp only [t18021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38036_ok,t38037_ok,t38038_ok,t38039_ok,t38040_ok]
  decide +kernel
def t18020 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t18020_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,2,6,4,0] [] [] t18020 = true := by
  decide +kernel
def t18019 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t18019_ok : checkTreeNode 11 72 7 [3,0,5,0,1,6,2,0,4,0] [] [] t18019 = true := by
  decide +kernel
def t18018 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t18018_ok : checkTreeNode 11 72 7 [3,0,5,6,1,0,2,0,4,0] [] [] t18018 = true := by
  decide +kernel
def t18017 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906)] [])
theorem t18017_ok : checkTreeNode 11 72 7 [3,6,5,0,1,0,2,0,4,0] [] [] t18017 = true := by
  decide +kernel
def t18016 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t18016_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,2,0,4,0] [6] [] t18016 = true := by
  decide +kernel
def t18015 : CertTree := (.branch false t38031 [(2,t38032),(3,t38033),(5,t38034),(7,t38035)])
theorem t18015_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,2,0,4,6] [] [] t18015 = true := by
  dsimp only [t18015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38031_ok,t38032_ok,t38033_ok,t38034_ok,t38035_ok]
  decide +kernel
def t18014 : CertTree := (.conflictDup 0 2 6 8)
theorem t18014_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,2,6,4,0] [] [] t18014 = true := by
  decide +kernel
def t18013 : CertTree := (.conflictDup 0 2 5 7)
theorem t18013_ok : checkTreeNode 11 72 7 [3,5,0,0,1,6,2,0,4,0] [] [] t18013 = true := by
  decide +kernel
def t18012 : CertTree := (.dual 9999 [(833,p 0x1529492a520e44831439882c518828c2),(278,p 0x1529492a4a0e3c731439882c518828c2),(833,p 0x2a529225081a318a),(278,p 0xa5284210),(3889,p 0x5294)] [])
theorem t18012_ok : checkTreeNode 11 72 7 [3,5,0,6,1,0,2,0,4,0] [] [] t18012 = true := by
  decide +kernel
def t18011 : CertTree := (.branch false t38026 [(3,t38027),(5,t38028),(7,t38029),(9,t38030)])
theorem t18011_ok : checkTreeNode 11 72 7 [3,5,6,0,1,0,2,0,4,0] [] [] t18011 = true := by
  dsimp only [t18011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38026_ok,t38027_ok,t38028_ok,t38029_ok,t38030_ok]
  decide +kernel
def t18010 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18010_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,2,0,4,0] [6] [] t18010 = true := by
  decide +kernel
def t18009 : CertTree := (.branch false t38021 [(1,t38022),(3,t38023),(5,t38024),(7,t38025)])
theorem t18009_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,2,0,6,5] [] [] t18009 = true := by
  dsimp only [t18009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38021_ok,t38022_ok,t38023_ok,t38024_ok,t38025_ok]
  decide +kernel
def t18008 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18008_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,2,6,0,5] [] [] t18008 = true := by
  decide +kernel
def t18007 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18007_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,2,0,0,5] [] [] t18007 = true := by
  decide +kernel
def t18006 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t18006_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,2,0,0,5] [] [] t18006 = true := by
  decide +kernel
def t18005 : CertTree := (.branch false t38016 [(3,t38017),(5,t38018),(7,t38019),(8,t38020)])
theorem t18005_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,2,0,0,5] [] [] t18005 = true := by
  dsimp only [t18005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38016_ok,t38017_ok,t38018_ok,t38019_ok,t38020_ok]
  decide +kernel
def t18004 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18004_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,2,0,0,5] [6] [] t18004 = true := by
  decide +kernel
def t18003 : CertTree := (.branch false t38011 [(1,t38012),(3,t38013),(5,t38014),(7,t38015)])
theorem t18003_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,2,0,5,6] [] [] t18003 = true := by
  dsimp only [t18003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38011_ok,t38012_ok,t38013_ok,t38014_ok,t38015_ok]
  decide +kernel
def t18002 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t18002_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,2,6,5,0] [] [] t18002 = true := by
  decide +kernel
def t18001 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t18001_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,2,0,5,0] [] [] t18001 = true := by
  decide +kernel
def t18000 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t18000_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,2,0,5,0] [] [] t18000 = true := by
  decide +kernel
def t17999 : CertTree := (.dual 20 [(1,p 0x1529492a520e4c931478e41852082902),(2,p 0x54a524a92838f1cc5162906)] [])
theorem t17999_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,2,0,5,0] [] [] t17999 = true := by
  decide +kernel
def t17998 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17998_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,2,0,5,0] [6] [] t17998 = true := by
  decide +kernel
def t17997 : CertTree := (.branch false t38006 [(3,t38007),(5,t38008),(7,t38009),(8,t38010)])
theorem t17997_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,2,0,0,6] [] [] t17997 = true := by
  dsimp only [t17997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38006_ok,t38007_ok,t38008_ok,t38009_ok,t38010_ok]
  decide +kernel
def t17996 : CertTree := (.dual 20 [(1,p 0x1529492a520e4c931478e41852082902),(2,p 0x54a524a92838f1cc5162906)] [])
theorem t17996_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,2,0,6,0] [] [] t17996 = true := by
  decide +kernel
def t17995 : CertTree := (.conflictDup 0 2 6 8)
theorem t17995_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,2,6,0,0] [] [] t17995 = true := by
  decide +kernel
def t17994 : CertTree := (.conflictDup 0 2 5 7)
theorem t17994_ok : checkTreeNode 11 72 7 [3,5,4,0,1,6,2,0,0,0] [] [] t17994 = true := by
  decide +kernel
def t17993 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t17993_ok : checkTreeNode 11 72 7 [3,5,4,6,1,0,2,0,0,0] [] [] t17993 = true := by
  decide +kernel
def t17992 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t17992_ok : checkTreeNode 11 72 7 [3,5,4,0,1,0,2,0,0,0] [6] [] t17992 = true := by
  decide +kernel
def t17991 : CertTree := (.advance 0 2 t38005)
theorem t17991_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,2,0,6,5] [] [] t17991 = true := by
  dsimp only [t17991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38005_ok]
  decide +kernel
def t17990 : CertTree := (.advance 0 2 t38004)
theorem t17990_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,2,6,0,5] [] [] t17990 = true := by
  dsimp only [t17990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38004_ok]
  decide +kernel
def t17989 : CertTree := (.conflictDup 0 2 4 6)
theorem t17989_ok : checkTreeNode 11 72 7 [3,4,0,0,1,6,2,0,0,5] [] [] t17989 = true := by
  decide +kernel
def t17988 : CertTree := (.conflictDup 0 2 3 5)
theorem t17988_ok : checkTreeNode 11 72 7 [3,4,0,6,1,0,2,0,0,5] [] [] t17988 = true := by
  decide +kernel
def t17987 : CertTree := (.advance 0 2 t38003)
theorem t17987_ok : checkTreeNode 11 72 7 [3,4,6,0,1,0,2,0,0,5] [] [] t17987 = true := by
  dsimp only [t17987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38003_ok]
  decide +kernel
def t17986 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t17986_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,2,0,0,5] [6] [] t17986 = true := by
  decide +kernel
def t17985 : CertTree := (.advance 0 2 t38002)
theorem t17985_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,2,0,5,6] [] [] t17985 = true := by
  dsimp only [t17985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38002_ok]
  decide +kernel
def t17984 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t17984_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,2,6,5,0] [] [] t17984 = true := by
  decide +kernel
def t17983 : CertTree := (.conflictDup 0 2 4 6)
theorem t17983_ok : checkTreeNode 11 72 7 [3,4,0,0,1,6,2,0,5,0] [] [] t17983 = true := by
  decide +kernel
def t17982 : CertTree := (.conflictDup 0 2 3 5)
theorem t17982_ok : checkTreeNode 11 72 7 [3,4,0,6,1,0,2,0,5,0] [] [] t17982 = true := by
  decide +kernel
def t17981 : CertTree := (.dual 10 [(1,p 0x1529492a520e4c931478a41852082902),(6,p 0x5294)] [])
theorem t17981_ok : checkTreeNode 11 72 7 [3,4,6,0,1,0,2,0,5,0] [] [] t17981 = true := by
  decide +kernel
def t17980 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t17980_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,2,0,5,0] [6] [] t17980 = true := by
  decide +kernel
def t17979 : CertTree := (.advance 0 2 t38001)
theorem t17979_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,2,0,0,6] [] [] t17979 = true := by
  dsimp only [t17979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38001_ok]
  decide +kernel
def t17978 : CertTree := (.dual 11 [(1,p 0x1529492a520e44831468a41852082902),(1,p 0x15294926420e3c73142908),(2,p 0x5294)] [])
theorem t17978_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,2,0,6,0] [] [] t17978 = true := by
  decide +kernel
def t17977 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e54831478c41852082902),(2,p 0x1554a4a0524e44731468a41842082102),(2,p 0xaaa52503c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t17977_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,2,6,0,0] [] [] t17977 = true := by
  decide +kernel
def t17976 : CertTree := (.conflictDup 1 3 4 7)
theorem t17976_ok : checkTreeNode 11 72 7 [3,4,5,0,1,6,2,0,0,0] [] [] t17976 = true := by
  decide +kernel
def t17975 : CertTree := (.conflictDup 0 2 3 5)
theorem t17975_ok : checkTreeNode 11 72 7 [3,4,5,6,1,0,2,0,0,0] [] [] t17975 = true := by
  decide +kernel
def t17974 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t17974_ok : checkTreeNode 11 72 7 [3,4,5,0,1,0,2,0,0,0] [6] [] t17974 = true := by
  decide +kernel
def t6475 : CertTree := (.branch false t18022 [(1,t18023),(2,t18024),(3,t18025),(5,t18026),(7,t18027)])
theorem t6475_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,2,0,4,5] [] [] t6475 = true := by
  dsimp only [t6475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18022_ok,t18023_ok,t18024_ok,t18025_ok,t18026_ok,t18027_ok]
  decide +kernel
def t6474 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6474_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,2,5,4,0] [] [] t6474 = true := by
  decide +kernel
def t6473 : CertTree := (.dual 10003 [(448,p 0x2a529254a41c520c29051e79e3882),(385,p 0x2a529254a41c520c29051e58e1882),(525,p 0x1529491238e1082),(154,p 0x54a52438e1082),(525,p 0x1529490a1082),(2593,p 0x5294)] [])
theorem t6473_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,2,0,4,0] [] [] t6473 = true := by
  decide +kernel
def t6472 : CertTree := (.dual 10000 [(1111,p 0x2a529254a41c99062873105962882),(5556,p 0x5294)] [])
theorem t6472_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,2,0,4,0] [] [] t6472 = true := by
  decide +kernel
def t6471 : CertTree := (.branch false t18016 [(1,t18017),(3,t18018),(5,t18019),(7,t18020),(9,t18021)])
theorem t6471_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,2,0,4,0] [] [] t6471 = true := by
  dsimp only [t6471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18016_ok,t18017_ok,t18018_ok,t18019_ok,t18020_ok,t18021_ok]
  decide +kernel
def t6470 : CertTree := (.branch false t18010 [(2,t18011),(3,t18012),(5,t18013),(7,t18014),(9,t18015)])
theorem t6470_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,2,0,4,0] [] [] t6470 = true := by
  dsimp only [t6470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18010_ok,t18011_ok,t18012_ok,t18013_ok,t18014_ok,t18015_ok]
  decide +kernel
def t6469 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t6469_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,2,0,4,0] [5] [] t6469 = true := by
  decide +kernel
def t6468 : CertTree := (.branch false t18004 [(1,t18005),(3,t18006),(5,t18007),(7,t18008),(8,t18009)])
theorem t6468_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,2,0,0,5] [] [] t6468 = true := by
  dsimp only [t6468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18004_ok,t18005_ok,t18006_ok,t18007_ok,t18008_ok,t18009_ok]
  decide +kernel
def t6467 : CertTree := (.branch false t17998 [(1,t17999),(3,t18000),(5,t18001),(7,t18002),(9,t18003)])
theorem t6467_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,2,0,5,0] [] [] t6467 = true := by
  dsimp only [t6467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17998_ok,t17999_ok,t18000_ok,t18001_ok,t18002_ok,t18003_ok]
  decide +kernel
def t6466 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6466_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,2,5,0,0] [] [] t6466 = true := by
  decide +kernel
def t6465 : CertTree := (.dual 9998 [(714,p 0x2aaaa520e290614828f1c831a3082),(1429,p 0x55321080a1082)] [])
theorem t6465_ok : checkTreeNode 11 72 6 [3,0,4,0,1,5,2,0,0,0] [] [] t6465 = true := by
  decide +kernel
def t6464 : CertTree := (.dual 10000 [(263,p 0x2aaaa520e4c731439881cc3162882),(921,p 0x2aaaa520e446314318818c3122082),(132,p 0x2aaaa4a0e3c6314318818c3122082),(263,p 0x2aaa6420e1cc6122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t6464_ok : checkTreeNode 11 72 6 [3,0,4,5,1,0,2,0,0,0] [] [] t6464 = true := by
  decide +kernel
def t6463 : CertTree := (.branch false t17992 [(3,t17993),(5,t17994),(7,t17995),(8,t17996),(9,t17997)])
theorem t6463_ok : checkTreeNode 11 72 6 [3,5,4,0,1,0,2,0,0,0] [] [] t6463 = true := by
  dsimp only [t6463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17992_ok,t17993_ok,t17994_ok,t17995_ok,t17996_ok,t17997_ok]
  decide +kernel
def t6462 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t6462_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,2,0,0,0] [5] [] t6462 = true := by
  decide +kernel
def t6461 : CertTree := (.branch false t17986 [(2,t17987),(3,t17988),(5,t17989),(7,t17990),(8,t17991)])
theorem t6461_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,2,0,0,5] [] [] t6461 = true := by
  dsimp only [t6461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17986_ok,t17987_ok,t17988_ok,t17989_ok,t17990_ok,t17991_ok]
  decide +kernel
def t6460 : CertTree := (.branch false t17980 [(2,t17981),(3,t17982),(5,t17983),(7,t17984),(9,t17985)])
theorem t6460_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,2,0,5,0] [] [] t6460 = true := by
  dsimp only [t6460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17980_ok,t17981_ok,t17982_ok,t17983_ok,t17984_ok,t17985_ok]
  decide +kernel
def t6459 : CertTree := (.conflictDup 0 2 6 8)
theorem t6459_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,2,5,0,0] [] [] t6459 = true := by
  decide +kernel
def t6458 : CertTree := (.conflictDup 0 2 5 7)
theorem t6458_ok : checkTreeNode 11 72 6 [3,4,0,0,1,5,2,0,0,0] [] [] t6458 = true := by
  decide +kernel
def t6457 : CertTree := (.dual 9999 [(667,p 0x2aaaa520e4c731439882c518820c2),(666,p 0x2aaaa520e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t6457_ok : checkTreeNode 11 72 6 [3,4,0,5,1,0,2,0,0,0] [] [] t6457 = true := by
  decide +kernel
def t6456 : CertTree := (.branch false t17974 [(3,t17975),(5,t17976),(7,t17977),(8,t17978),(9,t17979)])
theorem t6456_ok : checkTreeNode 11 72 6 [3,4,5,0,1,0,2,0,0,0] [] [] t6456 = true := by
  dsimp only [t6456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17974_ok,t17975_ok,t17976_ok,t17977_ok,t17978_ok,t17979_ok]
  decide +kernel
def t6455 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t6455_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,2,0,0,0] [5] [] t6455 = true := by
  decide +kernel
def t1819 : CertTree := (.branch false t6469 [(1,t6470),(2,t6471),(3,t6472),(5,t6473),(7,t6474),(9,t6475)])
theorem t1819_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,2,0,4,0] [] [] t1819 = true := by
  dsimp only [t1819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6469_ok,t6470_ok,t6471_ok,t6472_ok,t6473_ok,t6474_ok,t6475_ok]
  decide +kernel
def t1818 : CertTree := (.dual 10003 [(268,p 0x555292814939524c5225962882),(982,p 0x555292814939120c5165922082),(179,p 0x55529281493911cc51648e1882),(625,p 0x2a4a5210840a1082),(3392,p 0x5294)] [])
theorem t1818_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,2,4,0,0] [] [] t1818 = true := by
  decide +kernel
def t1817 : CertTree := (.dual 9999 [(714,p 0x2aa94940a41c520c29052269a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t1817_ok : checkTreeNode 11 72 5 [3,0,0,0,1,4,2,0,0,0] [] [] t1817 = true := by
  decide +kernel
def t1816 : CertTree := (.dual 10003 [(526,p 0x55554a41c99062883106962882),(527,p 0x55554a41c89062873105962882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t1816_ok : checkTreeNode 11 72 5 [3,0,0,4,1,0,2,0,0,0] [] [] t1816 = true := by
  decide +kernel
def t1815 : CertTree := (.branch false t6462 [(1,t6463),(3,t6464),(5,t6465),(7,t6466),(8,t6467),(9,t6468)])
theorem t1815_ok : checkTreeNode 11 72 5 [3,0,4,0,1,0,2,0,0,0] [] [] t1815 = true := by
  dsimp only [t1815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6462_ok,t6463_ok,t6464_ok,t6465_ok,t6466_ok,t6467_ok,t6468_ok]
  decide +kernel
def t1814 : CertTree := (.branch false t6455 [(2,t6456),(3,t6457),(5,t6458),(7,t6459),(8,t6460),(9,t6461)])
theorem t1814_ok : checkTreeNode 11 72 5 [3,4,0,0,1,0,2,0,0,0] [] [] t1814 = true := by
  dsimp only [t1814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6455_ok,t6456_ok,t6457_ok,t6458_ok,t6459_ok,t6460_ok,t6461_ok]
  decide +kernel
end Pure11L72
