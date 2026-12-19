import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229619 : CertTree := (.conflictDup 2 4 7 10)
theorem t229619_ok : checkTreeNode 11 72 17 [5,8,1,16,3,7,12,11,4,2] [] [] t229619 = true := by
  decide +kernel
def t229618 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t229618_ok : checkTreeNode 11 72 17 [5,8,1,0,3,7,12,11,4,2] [16] [] t229618 = true := by
  decide +kernel
def t228051 : CertTree := (.branch false t229618 [(3,t229619)])
theorem t228051_ok : checkTreeNode 11 72 16 [5,8,1,0,3,7,12,11,4,2] [] [] t228051 = true := by
  dsimp only [t228051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229618_ok,t229619_ok]
  decide +kernel
def t224959 : CertTree := (.advance 7 9 t228051)
theorem t224959_ok : checkTreeNode 11 72 15 [5,8,1,0,3,7,12,11,4,2] [] [] t224959 = true := by
  dsimp only [t224959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228051_ok]
  decide +kernel
def t218108 : CertTree := (.advance 0 3 t224959)
theorem t218108_ok : checkTreeNode 11 72 14 [5,8,1,0,3,7,12,11,4,2] [] [] t218108 = true := by
  dsimp only [t218108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224959_ok]
  decide +kernel
def t203787 : CertTree := (.conflictDup 0 2 5 7)
theorem t203787_ok : checkTreeNode 11 72 13 [7,10,1,0,3,5,12,9,4,2] [] [] t203787 = true := by
  decide +kernel
def t203786 : CertTree := (.conflictDup 3 5 7 10)
theorem t203786_ok : checkTreeNode 11 72 13 [7,10,1,12,3,5,0,9,4,2] [] [] t203786 = true := by
  decide +kernel
def t203785 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203785_ok : checkTreeNode 11 72 13 [7,10,1,0,3,5,0,9,4,2] [12] [] t203785 = true := by
  decide +kernel
def t203784 : CertTree := (.advance 0 2 t218108)
theorem t203784_ok : checkTreeNode 11 72 13 [5,8,1,0,3,7,12,11,4,2] [] [] t203784 = true := by
  dsimp only [t203784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218108_ok]
  decide +kernel
def t203783 : CertTree := (.conflictDup 3 5 7 9)
theorem t203783_ok : checkTreeNode 11 72 13 [5,8,1,12,3,7,0,11,4,2] [] [] t203783 = true := by
  decide +kernel
def t203782 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203782_ok : checkTreeNode 11 72 13 [5,8,1,0,3,7,0,11,4,2] [12] [] t203782 = true := by
  decide +kernel
def t203781 : CertTree := (.conflictDup 5 7 7 10)
theorem t203781_ok : checkTreeNode 11 72 13 [5,8,1,0,3,7,11,12,4,2] [] [] t203781 = true := by
  decide +kernel
def t203780 : CertTree := (.conflictDup 1 4 4 7)
theorem t203780_ok : checkTreeNode 11 72 13 [5,8,1,12,3,7,11,0,4,2] [] [] t203780 = true := by
  decide +kernel
def t203779 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t203779_ok : checkTreeNode 11 72 13 [5,8,1,0,3,7,11,0,4,2] [12] [] t203779 = true := by
  decide +kernel
def t177896 : CertTree := (.branch false t203785 [(3,t203786),(6,t203787)])
theorem t177896_ok : checkTreeNode 11 72 12 [7,10,1,0,3,5,0,9,4,2] [] [] t177896 = true := by
  dsimp only [t177896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203785_ok,t203786_ok,t203787_ok]
  decide +kernel
def t177895 : CertTree := (.conflictDup 0 3 7 10)
theorem t177895_ok : checkTreeNode 11 72 12 [7,9,1,0,3,5,0,11,4,2] [] [] t177895 = true := by
  decide +kernel
def t177894 : CertTree := (.conflictDup 0 2 5 7)
theorem t177894_ok : checkTreeNode 11 72 12 [7,9,1,0,3,5,11,0,4,2] [] [] t177894 = true := by
  decide +kernel
def t177893 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t177893_ok : checkTreeNode 11 72 12 [7,9,1,11,3,5,0,0,4,2] [] [] t177893 = true := by
  decide +kernel
def t177892 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177892_ok : checkTreeNode 11 72 12 [7,9,1,0,3,5,0,0,4,2] [11] [] t177892 = true := by
  decide +kernel
def t177891 : CertTree := (.branch false t203782 [(3,t203783),(6,t203784)])
theorem t177891_ok : checkTreeNode 11 72 12 [5,8,1,0,3,7,0,11,4,2] [] [] t177891 = true := by
  dsimp only [t177891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203782_ok,t203783_ok,t203784_ok]
  decide +kernel
def t177890 : CertTree := (.branch false t203779 [(3,t203780),(7,t203781)])
theorem t177890_ok : checkTreeNode 11 72 12 [5,8,1,0,3,7,11,0,4,2] [] [] t177890 = true := by
  dsimp only [t177890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203779_ok,t203780_ok,t203781_ok]
  decide +kernel
def t177889 : CertTree := (.conflictDup 0 3 3 5)
theorem t177889_ok : checkTreeNode 11 72 12 [5,8,1,11,3,7,0,0,4,2] [] [] t177889 = true := by
  decide +kernel
def t177888 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t177888_ok : checkTreeNode 11 72 12 [5,8,1,0,3,7,0,0,4,2] [11] [] t177888 = true := by
  decide +kernel
def t177887 : CertTree := (.conflictDup 4 6 7 9)
theorem t177887_ok : checkTreeNode 11 72 12 [5,7,1,0,3,11,9,10,4,2] [] [] t177887 = true := by
  decide +kernel
def t177886 : CertTree := (.conflictDup 3 5 7 9)
theorem t177886_ok : checkTreeNode 11 72 12 [5,7,1,11,3,0,9,10,4,2] [] [] t177886 = true := by
  decide +kernel
def t177885 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t177885_ok : checkTreeNode 11 72 12 [5,7,1,0,3,0,9,10,4,2] [11] [] t177885 = true := by
  decide +kernel
def t143814 : CertTree := (.conflictDup 0 3 7 10)
theorem t143814_ok : checkTreeNode 11 72 11 [7,8,1,0,3,0,5,10,4,2] [] [] t143814 = true := by
  decide +kernel
def t143813 : CertTree := (.conflictDup 0 2 5 7)
theorem t143813_ok : checkTreeNode 11 72 11 [7,8,1,0,3,10,5,0,4,2] [] [] t143813 = true := by
  decide +kernel
def t143812 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t143812_ok : checkTreeNode 11 72 11 [7,8,1,10,3,0,5,0,4,2] [] [] t143812 = true := by
  decide +kernel
def t143811 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143811_ok : checkTreeNode 11 72 11 [7,8,1,0,3,0,5,0,4,2] [10] [] t143811 = true := by
  decide +kernel
def t143810 : CertTree := (.conflictDup 5 7 7 10)
theorem t143810_ok : checkTreeNode 11 72 11 [7,0,1,0,3,5,10,9,4,2] [] [] t143810 = true := by
  decide +kernel
def t143809 : CertTree := (.conflictDup 3 5 7 9)
theorem t143809_ok : checkTreeNode 11 72 11 [7,0,1,10,3,5,0,9,4,2] [] [] t143809 = true := by
  decide +kernel
def t143808 : CertTree := (.advance 1 3 t177896)
theorem t143808_ok : checkTreeNode 11 72 11 [7,10,1,0,3,5,0,9,4,2] [] [] t143808 = true := by
  dsimp only [t143808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177896_ok]
  decide +kernel
def t143807 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143807_ok : checkTreeNode 11 72 11 [7,0,1,0,3,5,0,9,4,2] [10] [] t143807 = true := by
  decide +kernel
def t143806 : CertTree := (.branch false t177892 [(3,t177893),(6,t177894),(7,t177895)])
theorem t143806_ok : checkTreeNode 11 72 11 [7,9,1,0,3,5,0,0,4,2] [] [] t143806 = true := by
  dsimp only [t143806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177892_ok,t177893_ok,t177894_ok,t177895_ok]
  decide +kernel
def t143805 : CertTree := (.conflictDup 0 3 7 9)
theorem t143805_ok : checkTreeNode 11 72 11 [5,8,1,0,3,0,7,10,4,2] [] [] t143805 = true := by
  decide +kernel
def t143804 : CertTree := (.conflictDup 0 2 4 6)
theorem t143804_ok : checkTreeNode 11 72 11 [5,8,1,0,3,10,7,0,4,2] [] [] t143804 = true := by
  decide +kernel
def t143803 : CertTree := (.conflictDup 0 2 3 5)
theorem t143803_ok : checkTreeNode 11 72 11 [5,8,1,10,3,0,7,0,4,2] [] [] t143803 = true := by
  decide +kernel
def t143802 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143802_ok : checkTreeNode 11 72 11 [5,8,1,0,3,0,7,0,4,2] [10] [] t143802 = true := by
  decide +kernel
def t143801 : CertTree := (.branch false t177888 [(3,t177889),(6,t177890),(7,t177891)])
theorem t143801_ok : checkTreeNode 11 72 11 [5,8,1,0,3,7,0,0,4,2] [] [] t143801 = true := by
  dsimp only [t143801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177888_ok,t177889_ok,t177890_ok,t177891_ok]
  decide +kernel
def t143800 : CertTree := (.branch false t177885 [(3,t177886),(5,t177887)])
theorem t143800_ok : checkTreeNode 11 72 11 [5,7,1,0,3,0,9,10,4,2] [] [] t143800 = true := by
  dsimp only [t143800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177885_ok,t177886_ok,t177887_ok]
  decide +kernel
def t143799 : CertTree := (.conflictDup 0 3 4 6)
theorem t143799_ok : checkTreeNode 11 72 11 [5,7,1,0,3,10,9,0,4,2] [] [] t143799 = true := by
  decide +kernel
def t143798 : CertTree := (.conflictDup 0 3 3 5)
theorem t143798_ok : checkTreeNode 11 72 11 [5,7,1,10,3,0,9,0,4,2] [] [] t143798 = true := by
  decide +kernel
def t143797 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143797_ok : checkTreeNode 11 72 11 [5,7,1,0,3,0,9,0,4,2] [10] [] t143797 = true := by
  decide +kernel
def t143796 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143796_ok : checkTreeNode 11 72 11 [6,0,1,0,3,5,10,4,7,2] [] [] t143796 = true := by
  decide +kernel
def t143795 : CertTree := (.conflictDup 3 5 7 10)
theorem t143795_ok : checkTreeNode 11 72 11 [6,0,1,10,3,5,0,4,7,2] [] [] t143795 = true := by
  decide +kernel
def t143794 : CertTree := (.conflictDup 1 3 7 9)
theorem t143794_ok : checkTreeNode 11 72 11 [6,10,1,0,3,5,0,4,7,2] [] [] t143794 = true := by
  decide +kernel
def t143793 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143793_ok : checkTreeNode 11 72 11 [6,0,1,0,3,5,0,4,7,2] [10] [] t143793 = true := by
  decide +kernel
def t143792 : CertTree := (.conflictDup 0 2 8 10)
theorem t143792_ok : checkTreeNode 11 72 11 [5,7,1,0,3,6,0,4,10,2] [] [] t143792 = true := by
  decide +kernel
def t143791 : CertTree := (.dual 4 [(1,p 0x152928162906)] [])
theorem t143791_ok : checkTreeNode 11 72 11 [5,7,1,0,3,6,10,4,0,2] [] [] t143791 = true := by
  decide +kernel
def t143790 : CertTree := (.conflictDup 0 3 3 5)
theorem t143790_ok : checkTreeNode 11 72 11 [5,7,1,10,3,6,0,4,0,2] [] [] t143790 = true := by
  decide +kernel
def t143789 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143789_ok : checkTreeNode 11 72 11 [5,7,1,0,3,6,0,4,0,2] [10] [] t143789 = true := by
  decide +kernel
def t104426 : CertTree := (.branch false t143811 [(3,t143812),(5,t143813),(7,t143814)])
theorem t104426_ok : checkTreeNode 11 72 10 [7,8,1,0,3,0,5,0,4,2] [] [] t104426 = true := by
  dsimp only [t104426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143811_ok,t143812_ok,t143813_ok,t143814_ok]
  decide +kernel
def t104425 : CertTree := (.branch false t143807 [(1,t143808),(3,t143809),(6,t143810)])
theorem t104425_ok : checkTreeNode 11 72 10 [7,0,1,0,3,5,0,9,4,2] [] [] t104425 = true := by
  dsimp only [t104425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143807_ok,t143808_ok,t143809_ok,t143810_ok]
  decide +kernel
def t104424 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t104424_ok : checkTreeNode 11 72 10 [7,0,1,0,3,5,9,0,4,2] [] [] t104424 = true := by
  decide +kernel
def t104423 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t104423_ok : checkTreeNode 11 72 10 [7,0,1,9,3,5,0,0,4,2] [] [] t104423 = true := by
  decide +kernel
def t104422 : CertTree := (.advance 1 3 t143806)
theorem t104422_ok : checkTreeNode 11 72 10 [7,9,1,0,3,5,0,0,4,2] [] [] t104422 = true := by
  dsimp only [t104422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143806_ok]
  decide +kernel
def t104421 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104421_ok : checkTreeNode 11 72 10 [7,0,1,0,3,5,0,0,4,2] [9] [] t104421 = true := by
  decide +kernel
def t104420 : CertTree := (.conflictDup 5 7 7 10)
theorem t104420_ok : checkTreeNode 11 72 10 [5,0,1,0,3,8,7,9,4,2] [] [] t104420 = true := by
  decide +kernel
def t104419 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104419_ok : checkTreeNode 11 72 10 [5,0,1,9,3,8,7,0,4,2] [] [] t104419 = true := by
  decide +kernel
def t104418 : CertTree := (.conflictDup 0 3 5 7)
theorem t104418_ok : checkTreeNode 11 72 10 [5,9,1,0,3,8,7,0,4,2] [] [] t104418 = true := by
  decide +kernel
def t104417 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104417_ok : checkTreeNode 11 72 10 [5,0,1,0,3,8,7,0,4,2] [9] [] t104417 = true := by
  decide +kernel
def t104416 : CertTree := (.branch false t143802 [(3,t143803),(5,t143804),(7,t143805)])
theorem t104416_ok : checkTreeNode 11 72 10 [5,8,1,0,3,0,7,0,4,2] [] [] t104416 = true := by
  dsimp only [t104416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143802_ok,t143803_ok,t143804_ok,t143805_ok]
  decide +kernel
def t104415 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t104415_ok : checkTreeNode 11 72 10 [5,0,1,0,3,7,9,8,4,2] [] [] t104415 = true := by
  decide +kernel
def t104414 : CertTree := (.conflictDup 3 5 7 9)
theorem t104414_ok : checkTreeNode 11 72 10 [5,0,1,9,3,7,0,8,4,2] [] [] t104414 = true := by
  decide +kernel
def t104413 : CertTree := (.conflictDup 0 2 7 10)
theorem t104413_ok : checkTreeNode 11 72 10 [5,9,1,0,3,7,0,8,4,2] [] [] t104413 = true := by
  decide +kernel
def t104412 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104412_ok : checkTreeNode 11 72 10 [5,0,1,0,3,7,0,8,4,2] [9] [] t104412 = true := by
  decide +kernel
def t104411 : CertTree := (.conflictDup 5 7 7 10)
theorem t104411_ok : checkTreeNode 11 72 10 [5,0,1,0,3,7,8,9,4,2] [] [] t104411 = true := by
  decide +kernel
def t104410 : CertTree := (.conflictDup 2 4 4 6)
theorem t104410_ok : checkTreeNode 11 72 10 [5,0,1,9,3,7,8,0,4,2] [] [] t104410 = true := by
  decide +kernel
def t104409 : CertTree := (.conflictDup 0 3 5 7)
theorem t104409_ok : checkTreeNode 11 72 10 [5,9,1,0,3,7,8,0,4,2] [] [] t104409 = true := by
  decide +kernel
def t104408 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104408_ok : checkTreeNode 11 72 10 [5,0,1,0,3,7,8,0,4,2] [9] [] t104408 = true := by
  decide +kernel
def t104407 : CertTree := (.advance 4 6 t143801)
theorem t104407_ok : checkTreeNode 11 72 10 [5,8,1,0,3,7,0,0,4,2] [] [] t104407 = true := by
  dsimp only [t104407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143801_ok]
  decide +kernel
def t104406 : CertTree := (.conflictDup 0 3 7 9)
theorem t104406_ok : checkTreeNode 11 72 10 [5,7,1,0,3,0,0,9,4,2] [] [] t104406 = true := by
  decide +kernel
def t104405 : CertTree := (.branch false t143797 [(3,t143798),(5,t143799),(7,t143800)])
theorem t104405_ok : checkTreeNode 11 72 10 [5,7,1,0,3,0,9,0,4,2] [] [] t104405 = true := by
  dsimp only [t104405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143797_ok,t143798_ok,t143799_ok,t143800_ok]
  decide +kernel
def t104404 : CertTree := (.conflictDup 0 2 4 6)
theorem t104404_ok : checkTreeNode 11 72 10 [5,7,1,0,3,9,0,0,4,2] [] [] t104404 = true := by
  decide +kernel
def t104403 : CertTree := (.conflictDup 0 2 3 5)
theorem t104403_ok : checkTreeNode 11 72 10 [5,7,1,9,3,0,0,0,4,2] [] [] t104403 = true := by
  decide +kernel
def t104402 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t104402_ok : checkTreeNode 11 72 10 [5,7,1,0,3,0,0,0,4,2] [9] [] t104402 = true := by
  decide +kernel
def t104401 : CertTree := (.branch false t143793 [(1,t143794),(3,t143795),(6,t143796)])
theorem t104401_ok : checkTreeNode 11 72 10 [6,0,1,0,3,5,0,4,7,2] [] [] t104401 = true := by
  dsimp only [t104401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143793_ok,t143794_ok,t143795_ok,t143796_ok]
  decide +kernel
def t104400 : CertTree := (.conflictDup 4 6 8 10)
theorem t104400_ok : checkTreeNode 11 72 10 [7,5,1,0,3,8,0,4,9,2] [] [] t104400 = true := by
  decide +kernel
def t104399 : CertTree := (.conflictDup 0 3 6 8)
theorem t104399_ok : checkTreeNode 11 72 10 [7,5,1,0,3,8,9,4,0,2] [] [] t104399 = true := by
  decide +kernel
def t104398 : CertTree := (.conflictDup 0 2 3 5)
theorem t104398_ok : checkTreeNode 11 72 10 [7,5,1,9,3,8,0,4,0,2] [] [] t104398 = true := by
  decide +kernel
def t104397 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t104397_ok : checkTreeNode 11 72 10 [7,5,1,0,3,8,0,4,0,2] [9] [] t104397 = true := by
  decide +kernel
def t104396 : CertTree := (.branch false t143789 [(3,t143790),(6,t143791),(8,t143792)])
theorem t104396_ok : checkTreeNode 11 72 10 [5,7,1,0,3,6,0,4,0,2] [] [] t104396 = true := by
  dsimp only [t104396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143789_ok,t143790_ok,t143791_ok,t143792_ok]
  decide +kernel
def t65498 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65498_ok : checkTreeNode 11 72 9 [7,0,1,0,3,0,8,5,4,2] [] [] t65498 = true := by
  decide +kernel
def t65497 : CertTree := (.conflictDup 4 6 7 10)
theorem t65497_ok : checkTreeNode 11 72 9 [7,0,1,0,3,8,0,5,4,2] [] [] t65497 = true := by
  decide +kernel
def t65496 : CertTree := (.conflictDup 3 5 7 10)
theorem t65496_ok : checkTreeNode 11 72 9 [7,0,1,8,3,0,0,5,4,2] [] [] t65496 = true := by
  decide +kernel
def t65495 : CertTree := (.conflictDup 1 3 7 9)
theorem t65495_ok : checkTreeNode 11 72 9 [7,8,1,0,3,0,0,5,4,2] [] [] t65495 = true := by
  decide +kernel
def t65494 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65494_ok : checkTreeNode 11 72 9 [7,0,1,0,3,0,0,5,4,2] [8] [] t65494 = true := by
  decide +kernel
def t65493 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65493_ok : checkTreeNode 11 72 9 [7,0,1,0,3,0,5,8,4,2] [] [] t65493 = true := by
  decide +kernel
def t65492 : CertTree := (.dual 10003 [(667,p 0x2a520e290614828f1c831a2882),(333,p 0xa94838b14830e1882)] [])
theorem t65492_ok : checkTreeNode 11 72 9 [7,0,1,0,3,8,5,0,4,2] [] [] t65492 = true := by
  decide +kernel
def t65491 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65491_ok : checkTreeNode 11 72 9 [7,0,1,8,3,0,5,0,4,2] [] [] t65491 = true := by
  decide +kernel
def t65490 : CertTree := (.advance 1 3 t104426)
theorem t65490_ok : checkTreeNode 11 72 9 [7,8,1,0,3,0,5,0,4,2] [] [] t65490 = true := by
  dsimp only [t65490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104426_ok]
  decide +kernel
def t65489 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65489_ok : checkTreeNode 11 72 9 [7,0,1,0,3,0,5,0,4,2] [8] [] t65489 = true := by
  decide +kernel
def t65488 : CertTree := (.branch false t104421 [(1,t104422),(3,t104423),(6,t104424),(7,t104425)])
theorem t65488_ok : checkTreeNode 11 72 9 [7,0,1,0,3,5,0,0,4,2] [] [] t65488 = true := by
  dsimp only [t65488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104421_ok,t104422_ok,t104423_ok,t104424_ok,t104425_ok]
  decide +kernel
def t65487 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65487_ok : checkTreeNode 11 72 9 [5,0,1,0,3,0,8,7,4,2] [] [] t65487 = true := by
  decide +kernel
def t65486 : CertTree := (.conflictDup 4 6 7 9)
theorem t65486_ok : checkTreeNode 11 72 9 [5,0,1,0,3,8,0,7,4,2] [] [] t65486 = true := by
  decide +kernel
def t65485 : CertTree := (.conflictDup 3 5 7 9)
theorem t65485_ok : checkTreeNode 11 72 9 [5,0,1,8,3,0,0,7,4,2] [] [] t65485 = true := by
  decide +kernel
def t65484 : CertTree := (.conflictDup 0 2 7 10)
theorem t65484_ok : checkTreeNode 11 72 9 [5,8,1,0,3,0,0,7,4,2] [] [] t65484 = true := by
  decide +kernel
def t65483 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65483_ok : checkTreeNode 11 72 9 [5,0,1,0,3,0,0,7,4,2] [8] [] t65483 = true := by
  decide +kernel
def t65482 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t65482_ok : checkTreeNode 11 72 9 [5,0,1,0,3,0,7,8,4,2] [] [] t65482 = true := by
  decide +kernel
def t65481 : CertTree := (.branch false t104417 [(1,t104418),(3,t104419),(7,t104420)])
theorem t65481_ok : checkTreeNode 11 72 9 [5,0,1,0,3,8,7,0,4,2] [] [] t65481 = true := by
  dsimp only [t65481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104417_ok,t104418_ok,t104419_ok,t104420_ok]
  decide +kernel
def t65480 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65480_ok : checkTreeNode 11 72 9 [5,0,1,8,3,0,7,0,4,2] [] [] t65480 = true := by
  decide +kernel
def t65479 : CertTree := (.advance 1 3 t104416)
theorem t65479_ok : checkTreeNode 11 72 9 [5,8,1,0,3,0,7,0,4,2] [] [] t65479 = true := by
  dsimp only [t65479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104416_ok]
  decide +kernel
def t65478 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65478_ok : checkTreeNode 11 72 9 [5,0,1,0,3,0,7,0,4,2] [8] [] t65478 = true := by
  decide +kernel
def t65477 : CertTree := (.branch false t104412 [(1,t104413),(3,t104414),(6,t104415)])
theorem t65477_ok : checkTreeNode 11 72 9 [5,0,1,0,3,7,0,8,4,2] [] [] t65477 = true := by
  dsimp only [t65477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104412_ok,t104413_ok,t104414_ok,t104415_ok]
  decide +kernel
def t65476 : CertTree := (.branch false t104408 [(1,t104409),(3,t104410),(7,t104411)])
theorem t65476_ok : checkTreeNode 11 72 9 [5,0,1,0,3,7,8,0,4,2] [] [] t65476 = true := by
  dsimp only [t65476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104408_ok,t104409_ok,t104410_ok,t104411_ok]
  decide +kernel
def t65475 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t65475_ok : checkTreeNode 11 72 9 [5,0,1,8,3,7,0,0,4,2] [] [] t65475 = true := by
  decide +kernel
def t65474 : CertTree := (.advance 1 3 t104407)
theorem t65474_ok : checkTreeNode 11 72 9 [5,8,1,0,3,7,0,0,4,2] [] [] t65474 = true := by
  dsimp only [t65474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104407_ok]
  decide +kernel
def t65473 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65473_ok : checkTreeNode 11 72 9 [5,0,1,0,3,7,0,0,4,2] [8] [] t65473 = true := by
  decide +kernel
def t65472 : CertTree := (.branch false t104402 [(3,t104403),(5,t104404),(6,t104405),(7,t104406)])
theorem t65472_ok : checkTreeNode 11 72 9 [5,7,1,0,3,0,0,0,4,2] [] [] t65472 = true := by
  dsimp only [t65472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104402_ok,t104403_ok,t104404_ok,t104405_ok,t104406_ok]
  decide +kernel
def t65471 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65471_ok : checkTreeNode 11 72 9 [6,0,1,0,3,0,8,4,5,2] [] [] t65471 = true := by
  decide +kernel
def t65470 : CertTree := (.conflictDup 4 6 7 10)
theorem t65470_ok : checkTreeNode 11 72 9 [6,0,1,0,3,8,0,4,5,2] [] [] t65470 = true := by
  decide +kernel
def t65469 : CertTree := (.conflictDup 3 5 7 10)
theorem t65469_ok : checkTreeNode 11 72 9 [6,0,1,8,3,0,0,4,5,2] [] [] t65469 = true := by
  decide +kernel
def t65468 : CertTree := (.conflictDup 1 3 7 9)
theorem t65468_ok : checkTreeNode 11 72 9 [6,8,1,0,3,0,0,4,5,2] [] [] t65468 = true := by
  decide +kernel
def t65467 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65467_ok : checkTreeNode 11 72 9 [6,0,1,0,3,0,0,4,5,2] [8] [] t65467 = true := by
  decide +kernel
def t65466 : CertTree := (.advance 8 10 t104401)
theorem t65466_ok : checkTreeNode 11 72 9 [6,0,1,0,3,5,0,4,7,2] [] [] t65466 = true := by
  dsimp only [t65466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104401_ok]
  decide +kernel
def t65465 : CertTree := (.conflictDup 0 2 7 9)
theorem t65465_ok : checkTreeNode 11 72 9 [7,5,1,0,3,0,0,4,8,2] [] [] t65465 = true := by
  decide +kernel
def t65464 : CertTree := (.conflictDup 0 2 6 8)
theorem t65464_ok : checkTreeNode 11 72 9 [7,5,1,0,3,0,8,4,0,2] [] [] t65464 = true := by
  decide +kernel
def t65463 : CertTree := (.branch false t104397 [(3,t104398),(6,t104399),(8,t104400)])
theorem t65463_ok : checkTreeNode 11 72 9 [7,5,1,0,3,8,0,4,0,2] [] [] t65463 = true := by
  dsimp only [t65463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104397_ok,t104398_ok,t104399_ok,t104400_ok]
  decide +kernel
def t65462 : CertTree := (.conflictDup 0 2 2 5)
theorem t65462_ok : checkTreeNode 11 72 9 [7,5,1,8,3,0,0,4,0,2] [] [] t65462 = true := by
  decide +kernel
def t65461 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65461_ok : checkTreeNode 11 72 9 [7,5,1,0,3,0,0,4,0,2] [8] [] t65461 = true := by
  decide +kernel
def t65460 : CertTree := (.advance 4 6 t104396)
theorem t65460_ok : checkTreeNode 11 72 9 [5,7,1,0,3,6,0,4,0,2] [] [] t65460 = true := by
  dsimp only [t65460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104396_ok]
  decide +kernel
def t65459 : CertTree := (.conflictDup 0 3 7 9)
theorem t65459_ok : checkTreeNode 11 72 9 [5,6,1,0,3,0,0,4,8,2] [] [] t65459 = true := by
  decide +kernel
def t65458 : CertTree := (.conflictDup 0 3 6 8)
theorem t65458_ok : checkTreeNode 11 72 9 [5,6,1,0,3,0,8,4,0,2] [] [] t65458 = true := by
  decide +kernel
def t65457 : CertTree := (.conflictDup 0 2 4 6)
theorem t65457_ok : checkTreeNode 11 72 9 [5,6,1,0,3,8,0,4,0,2] [] [] t65457 = true := by
  decide +kernel
def t65456 : CertTree := (.conflictDup 0 2 3 5)
theorem t65456_ok : checkTreeNode 11 72 9 [5,6,1,8,3,0,0,4,0,2] [] [] t65456 = true := by
  decide +kernel
def t65455 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65455_ok : checkTreeNode 11 72 9 [5,6,1,0,3,0,0,4,0,2] [8] [] t65455 = true := by
  decide +kernel
def t34526 : CertTree := (.dual 11 [(1,p 0x111cc51a2906249),(1,p 0x111cc51629061c7)] [])
theorem t34526_ok : checkTreeNode 11 72 8 [0,0,1,0,3,0,7,5,4,2] [] [] t34526 = true := by
  decide +kernel
def t34525 : CertTree := (.dual 11 [(1,p 0x2a51cc24e51a31062c9),(1,p 0x1221061c3),(1,p 0x1c3)] [])
theorem t34525_ok : checkTreeNode 11 72 8 [0,0,1,0,3,7,0,5,4,2] [] [] t34525 = true := by
  decide +kernel
def t34524 : CertTree := (.conflictDup 2 5 7 10)
theorem t34524_ok : checkTreeNode 11 72 8 [0,0,1,7,3,0,0,5,4,2] [] [] t34524 = true := by
  decide +kernel
def t34523 : CertTree := (.dual 10001 [(741,p 0x2a88e628b14830a4107),(1111,p 0x2278c628b1483084107),(1481,p 0x1e68c6287)] [])
theorem t34523_ok : checkTreeNode 11 72 8 [0,7,1,0,3,0,0,5,4,2] [] [] t34523 = true := by
  decide +kernel
def t34522 : CertTree := (.branch false t65494 [(1,t65495),(3,t65496),(5,t65497),(6,t65498)])
theorem t34522_ok : checkTreeNode 11 72 8 [7,0,1,0,3,0,0,5,4,2] [] [] t34522 = true := by
  dsimp only [t34522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65494_ok,t65495_ok,t65496_ok,t65497_ok,t65498_ok]
  decide +kernel
def t34521 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t34521_ok : checkTreeNode 11 72 8 [0,0,1,0,3,0,0,5,4,2] [7] [] t34521 = true := by
  decide +kernel
def t34520 : CertTree := (.dual 11 [(1,p 0x111cc51a2906249),(1,p 0x111cc51629061c7)] [])
theorem t34520_ok : checkTreeNode 11 72 8 [0,0,1,0,3,0,5,7,4,2] [] [] t34520 = true := by
  decide +kernel
def t34519 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34519_ok : checkTreeNode 11 72 8 [0,0,1,0,3,7,5,0,4,2] [] [] t34519 = true := by
  decide +kernel
def t34518 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731031862cb),(2,p 0x2a520e4473143188249),(2,p 0x29081e318a1c7),(1,p 0x318c145),(9,p 0x3)] [])
theorem t34518_ok : checkTreeNode 11 72 8 [0,0,1,7,3,0,5,0,4,2] [] [] t34518 = true := by
  decide +kernel
def t34517 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34517_ok : checkTreeNode 11 72 8 [0,7,1,0,3,0,5,0,4,2] [] [] t34517 = true := by
  decide +kernel
def t34516 : CertTree := (.branch false t65489 [(1,t65490),(3,t65491),(5,t65492),(7,t65493)])
theorem t34516_ok : checkTreeNode 11 72 8 [7,0,1,0,3,0,5,0,4,2] [] [] t34516 = true := by
  dsimp only [t34516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65489_ok,t65490_ok,t65491_ok,t65492_ok,t65493_ok]
  decide +kernel
def t34515 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t34515_ok : checkTreeNode 11 72 8 [0,0,1,0,3,0,5,0,4,2] [7] [] t34515 = true := by
  decide +kernel
def t34514 : CertTree := (.dual 11 [(1,p 0x2a51cc24e51a31062c9),(1,p 0x1221061c3),(1,p 0x1c3)] [])
theorem t34514_ok : checkTreeNode 11 72 8 [0,0,1,0,3,5,0,7,4,2] [] [] t34514 = true := by
  decide +kernel
def t34513 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34513_ok : checkTreeNode 11 72 8 [0,0,1,0,3,5,7,0,4,2] [] [] t34513 = true := by
  decide +kernel
def t34512 : CertTree := (.conflictDup 2 4 4 6)
theorem t34512_ok : checkTreeNode 11 72 8 [0,0,1,7,3,5,0,0,4,2] [] [] t34512 = true := by
  decide +kernel
def t34511 : CertTree := (.conflictDup 1 3 4 6)
theorem t34511_ok : checkTreeNode 11 72 8 [0,7,1,0,3,5,0,0,4,2] [] [] t34511 = true := by
  decide +kernel
def t34510 : CertTree := (.advance 4 6 t65488)
theorem t34510_ok : checkTreeNode 11 72 8 [7,0,1,0,3,5,0,0,4,2] [] [] t34510 = true := by
  dsimp only [t34510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65488_ok]
  decide +kernel
def t34509 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e31062cb),(2,p 0xaaa41cc1ce51a2906249),(2,p 0x153c739829081c7),(1,p 0x739c2108145),(9,p 0x3)] [])
theorem t34509_ok : checkTreeNode 11 72 8 [0,0,1,0,3,5,0,0,4,2] [7] [] t34509 = true := by
  decide +kernel
def t34508 : CertTree := (.branch false t65483 [(1,t65484),(3,t65485),(5,t65486),(6,t65487)])
theorem t34508_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,0,7,4,2] [] [] t34508 = true := by
  dsimp only [t34508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65483_ok,t65484_ok,t65485_ok,t65486_ok,t65487_ok]
  decide +kernel
def t34507 : CertTree := (.branch false t65478 [(1,t65479),(3,t65480),(5,t65481),(7,t65482)])
theorem t34507_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,7,0,4,2] [] [] t34507 = true := by
  dsimp only [t34507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65478_ok,t65479_ok,t65480_ok,t65481_ok,t65482_ok]
  decide +kernel
def t34506 : CertTree := (.branch false t65473 [(1,t65474),(3,t65475),(6,t65476),(7,t65477)])
theorem t34506_ok : checkTreeNode 11 72 8 [5,0,1,0,3,7,0,0,4,2] [] [] t34506 = true := by
  dsimp only [t34506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65473_ok,t65474_ok,t65475_ok,t65476_ok,t65477_ok]
  decide +kernel
def t34505 : CertTree := (.dual 6 [(1,p 0x5553c7314318818c3122082)] [])
theorem t34505_ok : checkTreeNode 11 72 8 [5,0,1,7,3,0,0,0,4,2] [] [] t34505 = true := by
  decide +kernel
def t34504 : CertTree := (.advance 1 3 t65472)
theorem t34504_ok : checkTreeNode 11 72 8 [5,7,1,0,3,0,0,0,4,2] [] [] t34504 = true := by
  dsimp only [t34504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65472_ok]
  decide +kernel
def t34503 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34503_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,0,0,4,2] [7] [] t34503 = true := by
  decide +kernel
def t34502 : CertTree := (.branch false t65467 [(1,t65468),(3,t65469),(5,t65470),(6,t65471)])
theorem t34502_ok : checkTreeNode 11 72 8 [6,0,1,0,3,0,0,4,5,2] [] [] t34502 = true := by
  dsimp only [t34502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65467_ok,t65468_ok,t65469_ok,t65470_ok,t65471_ok]
  decide +kernel
def t34501 : CertTree := (.advance 4 6 t65466)
theorem t34501_ok : checkTreeNode 11 72 8 [6,0,1,0,3,5,0,4,7,2] [] [] t34501 = true := by
  dsimp only [t34501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65466_ok]
  decide +kernel
def t34500 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t34500_ok : checkTreeNode 11 72 8 [6,0,1,0,3,5,7,4,0,2] [] [] t34500 = true := by
  decide +kernel
def t34499 : CertTree := (.conflictDup 2 4 4 6)
theorem t34499_ok : checkTreeNode 11 72 8 [6,0,1,7,3,5,0,4,0,2] [] [] t34499 = true := by
  decide +kernel
def t34498 : CertTree := (.conflictDup 1 3 4 6)
theorem t34498_ok : checkTreeNode 11 72 8 [6,7,1,0,3,5,0,4,0,2] [] [] t34498 = true := by
  decide +kernel
def t34497 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34497_ok : checkTreeNode 11 72 8 [6,0,1,0,3,5,0,4,0,2] [7] [] t34497 = true := by
  decide +kernel
def t34496 : CertTree := (.dual 10001 [(741,p 0x2a88e628b14830a4107),(1111,p 0x2278c628b1483084107),(1481,p 0x1e68c6287)] [])
theorem t34496_ok : checkTreeNode 11 72 8 [0,5,1,0,3,0,0,4,7,2] [] [] t34496 = true := by
  decide +kernel
def t34495 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628d1483084109),(834,p 0xa94940a49c88e628b1483084107)] [])
theorem t34495_ok : checkTreeNode 11 72 8 [0,5,1,0,3,0,7,4,0,2] [] [] t34495 = true := by
  decide +kernel
def t34494 : CertTree := (.dual 9999 [(1111,p 0xa94941520e610728d18830a4109),(278,p 0x152928107387),(555,p 0x1529280e7387)] [])
theorem t34494_ok : checkTreeNode 11 72 8 [0,5,1,0,3,7,0,4,0,2] [] [] t34494 = true := by
  decide +kernel
def t34493 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t34493_ok : checkTreeNode 11 72 8 [0,5,1,7,3,0,0,4,0,2] [] [] t34493 = true := by
  decide +kernel
def t34492 : CertTree := (.branch false t65461 [(3,t65462),(5,t65463),(6,t65464),(8,t65465)])
theorem t34492_ok : checkTreeNode 11 72 8 [7,5,1,0,3,0,0,4,0,2] [] [] t34492 = true := by
  dsimp only [t34492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65461_ok,t65462_ok,t65463_ok,t65464_ok,t65465_ok]
  decide +kernel
def t34491 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t34491_ok : checkTreeNode 11 72 8 [0,5,1,0,3,0,0,4,0,2] [7] [] t34491 = true := by
  decide +kernel
def t34490 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34490_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,7,4,6,2] [] [] t34490 = true := by
  decide +kernel
def t34489 : CertTree := (.conflictDup 4 6 7 9)
theorem t34489_ok : checkTreeNode 11 72 8 [5,0,1,0,3,7,0,4,6,2] [] [] t34489 = true := by
  decide +kernel
def t34488 : CertTree := (.conflictDup 2 4 8 10)
theorem t34488_ok : checkTreeNode 11 72 8 [5,0,1,7,3,0,0,4,6,2] [] [] t34488 = true := by
  decide +kernel
def t34487 : CertTree := (.conflictDup 1 3 8 10)
theorem t34487_ok : checkTreeNode 11 72 8 [5,7,1,0,3,0,0,4,6,2] [] [] t34487 = true := by
  decide +kernel
def t34486 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34486_ok : checkTreeNode 11 72 8 [5,0,1,0,3,0,0,4,6,2] [7] [] t34486 = true := by
  decide +kernel
def t34485 : CertTree := (.conflictDup 4 6 8 10)
theorem t34485_ok : checkTreeNode 11 72 8 [5,0,1,0,3,6,0,4,7,2] [] [] t34485 = true := by
  decide +kernel
def t34484 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34484_ok : checkTreeNode 11 72 8 [5,0,1,0,3,6,7,4,0,2] [] [] t34484 = true := by
  decide +kernel
def t34483 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34483_ok : checkTreeNode 11 72 8 [5,0,1,7,3,6,0,4,0,2] [] [] t34483 = true := by
  decide +kernel
def t34482 : CertTree := (.advance 1 3 t65460)
theorem t34482_ok : checkTreeNode 11 72 8 [5,7,1,0,3,6,0,4,0,2] [] [] t34482 = true := by
  dsimp only [t34482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65460_ok]
  decide +kernel
def t34481 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34481_ok : checkTreeNode 11 72 8 [5,0,1,0,3,6,0,4,0,2] [7] [] t34481 = true := by
  decide +kernel
def t34480 : CertTree := (.branch false t65455 [(3,t65456),(5,t65457),(6,t65458),(8,t65459)])
theorem t34480_ok : checkTreeNode 11 72 8 [5,6,1,0,3,0,0,4,0,2] [] [] t34480 = true := by
  dsimp only [t34480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65455_ok,t65456_ok,t65457_ok,t65458_ok,t65459_ok]
  decide +kernel
def t15314 : CertTree := (.branch false t34521 [(0,t34522),(1,t34523),(3,t34524),(5,t34525),(6,t34526)])
theorem t15314_ok : checkTreeNode 11 72 7 [0,0,1,0,3,0,0,5,4,2] [] [] t15314 = true := by
  dsimp only [t15314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34521_ok,t34522_ok,t34523_ok,t34524_ok,t34525_ok,t34526_ok]
  decide +kernel
def t15313 : CertTree := (.branch false t34515 [(0,t34516),(1,t34517),(3,t34518),(5,t34519),(7,t34520)])
theorem t15313_ok : checkTreeNode 11 72 7 [0,0,1,0,3,0,5,0,4,2] [] [] t15313 = true := by
  dsimp only [t15313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34515_ok,t34516_ok,t34517_ok,t34518_ok,t34519_ok,t34520_ok]
  decide +kernel
def t15312 : CertTree := (.branch false t34509 [(0,t34510),(1,t34511),(3,t34512),(6,t34513),(7,t34514)])
theorem t15312_ok : checkTreeNode 11 72 7 [0,0,1,0,3,5,0,0,4,2] [] [] t15312 = true := by
  dsimp only [t15312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34509_ok,t34510_ok,t34511_ok,t34512_ok,t34513_ok,t34514_ok]
  decide +kernel
def t15311 : CertTree := (.branch false t34503 [(1,t34504),(3,t34505),(5,t34506),(6,t34507),(7,t34508)])
theorem t15311_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,0,0,4,2] [] [] t15311 = true := by
  dsimp only [t15311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34503_ok,t34504_ok,t34505_ok,t34506_ok,t34507_ok,t34508_ok]
  decide +kernel
def t15310 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t15310_ok : checkTreeNode 11 72 7 [0,0,1,0,3,0,6,4,5,2] [] [] t15310 = true := by
  decide +kernel
def t15309 : CertTree := (.conflictDup 4 6 7 9)
theorem t15309_ok : checkTreeNode 11 72 7 [0,0,1,0,3,6,0,4,5,2] [] [] t15309 = true := by
  decide +kernel
def t15308 : CertTree := (.conflictDup 2 4 8 10)
theorem t15308_ok : checkTreeNode 11 72 7 [0,0,1,6,3,0,0,4,5,2] [] [] t15308 = true := by
  decide +kernel
def t15307 : CertTree := (.conflictDup 1 3 8 10)
theorem t15307_ok : checkTreeNode 11 72 7 [0,6,1,0,3,0,0,4,5,2] [] [] t15307 = true := by
  decide +kernel
def t15306 : CertTree := (.advance 8 10 t34502)
theorem t15306_ok : checkTreeNode 11 72 7 [6,0,1,0,3,0,0,4,5,2] [] [] t15306 = true := by
  dsimp only [t15306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34502_ok]
  decide +kernel
def t15305 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t15305_ok : checkTreeNode 11 72 7 [0,0,1,0,3,0,0,4,5,2] [6] [] t15305 = true := by
  decide +kernel
def t15304 : CertTree := (.conflictDup 4 6 8 10)
theorem t15304_ok : checkTreeNode 11 72 7 [0,0,1,0,3,5,0,4,6,2] [] [] t15304 = true := by
  decide +kernel
def t15303 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e31062cb),(2,p 0x2a525029271a2906249),(2,p 0x54a4a029081c7),(1,p 0xa4a42108145),(9,p 0x3)] [])
theorem t15303_ok : checkTreeNode 11 72 7 [0,0,1,0,3,5,6,4,0,2] [] [] t15303 = true := by
  decide +kernel
def t15302 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c82cb),(2,p 0x2a525054839839ca249),(2,p 0x1529281e39cc1c7),(1,p 0xa4a439ce145),(9,p 0x3)] [])
theorem t15302_ok : checkTreeNode 11 72 7 [0,0,1,6,3,5,0,4,0,2] [] [] t15302 = true := by
  decide +kernel
def t15301 : CertTree := (.dual 10000 [(638,p 0xa94941528e614728f18830c410b),(213,p 0xa94941520e610728d18830c410b),(1170,p 0x149485),(3405,p 0x3)] [])
theorem t15301_ok : checkTreeNode 11 72 7 [0,6,1,0,3,5,0,4,0,2] [] [] t15301 = true := by
  decide +kernel
def t15300 : CertTree := (.branch false t34497 [(1,t34498),(3,t34499),(6,t34500),(8,t34501)])
theorem t15300_ok : checkTreeNode 11 72 7 [6,0,1,0,3,5,0,4,0,2] [] [] t15300 = true := by
  dsimp only [t15300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34497_ok,t34498_ok,t34499_ok,t34500_ok,t34501_ok]
  decide +kernel
def t15299 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e31062cb),(2,p 0x1529282a41cc1ce51a2906249),(2,p 0x2a52503c739829081c7),(1,p 0x14948739c2108145),(9,p 0x3)] [])
theorem t15299_ok : checkTreeNode 11 72 7 [0,0,1,0,3,5,0,4,0,2] [6] [] t15299 = true := by
  decide +kernel
def t15298 : CertTree := (.branch false t34491 [(0,t34492),(3,t34493),(5,t34494),(6,t34495),(8,t34496)])
theorem t15298_ok : checkTreeNode 11 72 7 [0,5,1,0,3,0,0,4,0,2] [] [] t15298 = true := by
  dsimp only [t15298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34491_ok,t34492_ok,t34493_ok,t34494_ok,t34495_ok,t34496_ok]
  decide +kernel
def t15297 : CertTree := (.branch false t34486 [(1,t34487),(3,t34488),(5,t34489),(6,t34490)])
theorem t15297_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,0,4,6,2] [] [] t15297 = true := by
  dsimp only [t15297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34486_ok,t34487_ok,t34488_ok,t34489_ok,t34490_ok]
  decide +kernel
def t15296 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t15296_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,6,4,0,2] [] [] t15296 = true := by
  decide +kernel
def t15295 : CertTree := (.branch false t34481 [(1,t34482),(3,t34483),(6,t34484),(8,t34485)])
theorem t15295_ok : checkTreeNode 11 72 7 [5,0,1,0,3,6,0,4,0,2] [] [] t15295 = true := by
  dsimp only [t15295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34481_ok,t34482_ok,t34483_ok,t34484_ok,t34485_ok]
  decide +kernel
def t15294 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t15294_ok : checkTreeNode 11 72 7 [5,0,1,6,3,0,0,4,0,2] [] [] t15294 = true := by
  decide +kernel
def t15293 : CertTree := (.advance 1 3 t34480)
theorem t15293_ok : checkTreeNode 11 72 7 [5,6,1,0,3,0,0,4,0,2] [] [] t15293 = true := by
  dsimp only [t15293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34480_ok]
  decide +kernel
def t15292 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t15292_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,0,4,0,2] [6] [] t15292 = true := by
  decide +kernel
def t5215 : CertTree := (.advance 8 10 t15314)
theorem t5215_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,0,5,4,2] [] [] t5215 = true := by
  dsimp only [t5215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15314_ok]
  decide +kernel
def t5214 : CertTree := (.advance 8 10 t15313)
theorem t5214_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,5,0,4,2] [] [] t5214 = true := by
  dsimp only [t5214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15313_ok]
  decide +kernel
def t5213 : CertTree := (.advance 8 10 t15312)
theorem t5213_ok : checkTreeNode 11 72 6 [0,0,1,0,3,5,0,0,4,2] [] [] t5213 = true := by
  dsimp only [t5213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15312_ok]
  decide +kernel
def t5212 : CertTree := (.conflictDup 2 4 8 10)
theorem t5212_ok : checkTreeNode 11 72 6 [0,0,1,5,3,0,0,0,4,2] [] [] t5212 = true := by
  decide +kernel
def t5211 : CertTree := (.conflictDup 1 3 8 10)
theorem t5211_ok : checkTreeNode 11 72 6 [0,5,1,0,3,0,0,0,4,2] [] [] t5211 = true := by
  decide +kernel
def t5210 : CertTree := (.advance 8 10 t15311)
theorem t5210_ok : checkTreeNode 11 72 6 [5,0,1,0,3,0,0,0,4,2] [] [] t5210 = true := by
  dsimp only [t5210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15311_ok]
  decide +kernel
def t5209 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t5209_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,0,0,4,2] [5] [] t5209 = true := by
  decide +kernel
def t5208 : CertTree := (.branch false t15305 [(0,t15306),(1,t15307),(3,t15308),(5,t15309),(6,t15310)])
theorem t5208_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,0,4,5,2] [] [] t5208 = true := by
  dsimp only [t5208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15305_ok,t15306_ok,t15307_ok,t15308_ok,t15309_ok,t15310_ok]
  decide +kernel
def t5207 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t5207_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,5,4,0,2] [] [] t5207 = true := by
  decide +kernel
def t5206 : CertTree := (.branch false t15299 [(0,t15300),(1,t15301),(3,t15302),(6,t15303),(8,t15304)])
theorem t5206_ok : checkTreeNode 11 72 6 [0,0,1,0,3,5,0,4,0,2] [] [] t5206 = true := by
  dsimp only [t5206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15299_ok,t15300_ok,t15301_ok,t15302_ok,t15303_ok,t15304_ok]
  decide +kernel
def t5205 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t5205_ok : checkTreeNode 11 72 6 [0,0,1,5,3,0,0,4,0,2] [] [] t5205 = true := by
  decide +kernel
def t5204 : CertTree := (.advance 1 3 t15298)
theorem t5204_ok : checkTreeNode 11 72 6 [0,5,1,0,3,0,0,4,0,2] [] [] t5204 = true := by
  dsimp only [t5204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15298_ok]
  decide +kernel
def t5203 : CertTree := (.branch false t15292 [(1,t15293),(3,t15294),(5,t15295),(6,t15296),(8,t15297)])
theorem t5203_ok : checkTreeNode 11 72 6 [5,0,1,0,3,0,0,4,0,2] [] [] t5203 = true := by
  dsimp only [t5203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15292_ok,t15293_ok,t15294_ok,t15295_ok,t15296_ok,t15297_ok]
  decide +kernel
def t5202 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t5202_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,0,4,0,2] [5] [] t5202 = true := by
  decide +kernel
def t1377 : CertTree := (.dual 30 [(1,p 0x55554a39889e31062cb),(2,p 0x55554839879a2906249),(2,p 0x1554f1ce61a29081c7),(1,p 0x52521ce7162108145),(9,p 0x3)] [])
theorem t1377_ok : checkTreeNode 11 72 5 [0,0,1,0,0,3,0,0,0,2] [4] [] t1377 = true := by
  decide +kernel
def t1376 : CertTree := (.branch false t5209 [(0,t5210),(1,t5211),(3,t5212),(5,t5213),(6,t5214),(7,t5215)])
theorem t1376_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,0,0,4,2] [] [] t1376 = true := by
  dsimp only [t1376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5209_ok,t5210_ok,t5211_ok,t5212_ok,t5213_ok,t5214_ok,t5215_ok]
  decide +kernel
def t1375 : CertTree := (.branch false t5202 [(0,t5203),(1,t5204),(3,t5205),(5,t5206),(6,t5207),(8,t5208)])
theorem t1375_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,0,4,0,2] [] [] t1375 = true := by
  dsimp only [t1375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5202_ok,t5203_ok,t5204_ok,t5205_ok,t5206_ok,t5207_ok,t5208_ok]
  decide +kernel
end Pure11L72
