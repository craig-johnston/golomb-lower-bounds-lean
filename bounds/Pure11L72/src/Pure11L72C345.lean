import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206697 : CertTree := (.conflictDup 0 3 4 6)
theorem t206697_ok : checkTreeNode 11 72 13 [5,6,2,0,1,12,9,10,4,3] [] [] t206697 = true := by
  decide +kernel
def t206696 : CertTree := (.conflictDup 2 4 7 9)
theorem t206696_ok : checkTreeNode 11 72 13 [5,6,2,12,1,0,9,10,4,3] [] [] t206696 = true := by
  decide +kernel
def t206695 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206695_ok : checkTreeNode 11 72 13 [5,6,2,0,1,0,9,10,4,3] [12] [] t206695 = true := by
  decide +kernel
def t182041 : CertTree := (.dual 7 [(1,p 0xd1883121882)] [])
theorem t182041_ok : checkTreeNode 11 72 12 [5,0,2,0,1,8,11,6,4,3] [] [] t182041 = true := by
  decide +kernel
def t182040 : CertTree := (.conflictDup 2 4 7 10)
theorem t182040_ok : checkTreeNode 11 72 12 [5,0,2,11,1,8,0,6,4,3] [] [] t182040 = true := by
  decide +kernel
def t182039 : CertTree := (.conflictDup 1 3 7 10)
theorem t182039_ok : checkTreeNode 11 72 12 [5,11,2,0,1,8,0,6,4,3] [] [] t182039 = true := by
  decide +kernel
def t182038 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t182038_ok : checkTreeNode 11 72 12 [5,0,2,0,1,8,0,6,4,3] [11] [] t182038 = true := by
  decide +kernel
def t182037 : CertTree := (.branch false t206695 [(3,t206696),(5,t206697)])
theorem t182037_ok : checkTreeNode 11 72 12 [5,6,2,0,1,0,9,10,4,3] [] [] t182037 = true := by
  dsimp only [t182037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206695_ok,t206696_ok,t206697_ok]
  decide +kernel
def t182036 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t182036_ok : checkTreeNode 11 72 12 [5,0,2,0,1,7,11,4,6,3] [] [] t182036 = true := by
  decide +kernel
def t182035 : CertTree := (.conflictDup 2 4 7 10)
theorem t182035_ok : checkTreeNode 11 72 12 [5,0,2,11,1,7,0,4,6,3] [] [] t182035 = true := by
  decide +kernel
def t182034 : CertTree := (.conflictDup 1 3 7 10)
theorem t182034_ok : checkTreeNode 11 72 12 [5,11,2,0,1,7,0,4,6,3] [] [] t182034 = true := by
  decide +kernel
def t182033 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t182033_ok : checkTreeNode 11 72 12 [5,0,2,0,1,7,0,4,6,3] [11] [] t182033 = true := by
  decide +kernel
def t148786 : CertTree := (.branch false t182038 [(1,t182039),(3,t182040),(6,t182041)])
theorem t148786_ok : checkTreeNode 11 72 11 [5,0,2,0,1,8,0,6,4,3] [] [] t148786 = true := by
  dsimp only [t148786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182038_ok,t182039_ok,t182040_ok,t182041_ok]
  decide +kernel
def t148785 : CertTree := (.advance 0 2 t182037)
theorem t148785_ok : checkTreeNode 11 72 11 [5,6,2,0,1,0,9,10,4,3] [] [] t148785 = true := by
  dsimp only [t148785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182037_ok]
  decide +kernel
def t148784 : CertTree := (.conflictDup 0 2 4 6)
theorem t148784_ok : checkTreeNode 11 72 11 [5,6,2,0,1,10,9,0,4,3] [] [] t148784 = true := by
  decide +kernel
def t148783 : CertTree := (.conflictDup 0 2 3 5)
theorem t148783_ok : checkTreeNode 11 72 11 [5,6,2,10,1,0,9,0,4,3] [] [] t148783 = true := by
  decide +kernel
def t148782 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148782_ok : checkTreeNode 11 72 11 [5,6,2,0,1,0,9,0,4,3] [10] [] t148782 = true := by
  decide +kernel
def t148781 : CertTree := (.conflictDup 0 3 8 10)
theorem t148781_ok : checkTreeNode 11 72 11 [6,5,2,0,1,8,0,4,10,3] [] [] t148781 = true := by
  decide +kernel
def t148780 : CertTree := (.dual 4 [(1,p 0x152928162906)] [])
theorem t148780_ok : checkTreeNode 11 72 11 [6,5,2,0,1,8,10,4,0,3] [] [] t148780 = true := by
  decide +kernel
def t148779 : CertTree := (.conflictDup 0 2 3 5)
theorem t148779_ok : checkTreeNode 11 72 11 [6,5,2,10,1,8,0,4,0,3] [] [] t148779 = true := by
  decide +kernel
def t148778 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148778_ok : checkTreeNode 11 72 11 [6,5,2,0,1,8,0,4,0,3] [10] [] t148778 = true := by
  decide +kernel
def t148777 : CertTree := (.branch false t182033 [(1,t182034),(3,t182035),(6,t182036)])
theorem t148777_ok : checkTreeNode 11 72 11 [5,0,2,0,1,7,0,4,6,3] [] [] t148777 = true := by
  dsimp only [t148777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182033_ok,t182034_ok,t182035_ok,t182036_ok]
  decide +kernel
def t148776 : CertTree := (.conflictDup 0 3 7 9)
theorem t148776_ok : checkTreeNode 11 72 11 [6,7,2,0,1,0,4,10,5,3] [] [] t148776 = true := by
  decide +kernel
def t148775 : CertTree := (.conflictDup 0 3 4 7)
theorem t148775_ok : checkTreeNode 11 72 11 [6,7,2,0,1,10,4,0,5,3] [] [] t148775 = true := by
  decide +kernel
def t148774 : CertTree := (.conflictDup 0 2 2 5)
theorem t148774_ok : checkTreeNode 11 72 11 [6,7,2,10,1,0,4,0,5,3] [] [] t148774 = true := by
  decide +kernel
def t148773 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148773_ok : checkTreeNode 11 72 11 [6,7,2,0,1,0,4,0,5,3] [10] [] t148773 = true := by
  decide +kernel
def t109467 : CertTree := (.conflictDup 0 3 7 10)
theorem t109467_ok : checkTreeNode 11 72 10 [6,8,2,0,1,0,5,9,4,3] [] [] t109467 = true := by
  decide +kernel
def t109466 : CertTree := (.conflictDup 0 2 5 7)
theorem t109466_ok : checkTreeNode 11 72 10 [6,8,2,0,1,9,5,0,4,3] [] [] t109466 = true := by
  decide +kernel
def t109465 : CertTree := (.conflictDup 1 3 3 5)
theorem t109465_ok : checkTreeNode 11 72 10 [6,8,2,9,1,0,5,0,4,3] [] [] t109465 = true := by
  decide +kernel
def t109464 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109464_ok : checkTreeNode 11 72 10 [6,8,2,0,1,0,5,0,4,3] [9] [] t109464 = true := by
  decide +kernel
def t109463 : CertTree := (.advance 7 9 t148786)
theorem t109463_ok : checkTreeNode 11 72 10 [5,0,2,0,1,8,0,6,4,3] [] [] t109463 = true := by
  dsimp only [t109463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148786_ok]
  decide +kernel
def t109462 : CertTree := (.conflictDup 0 2 7 9)
theorem t109462_ok : checkTreeNode 11 72 10 [5,8,2,0,1,0,6,9,4,3] [] [] t109462 = true := by
  decide +kernel
def t109461 : CertTree := (.conflictDup 0 3 5 7)
theorem t109461_ok : checkTreeNode 11 72 10 [5,8,2,0,1,9,6,0,4,3] [] [] t109461 = true := by
  decide +kernel
def t109460 : CertTree := (.conflictDup 1 3 3 5)
theorem t109460_ok : checkTreeNode 11 72 10 [5,8,2,9,1,0,6,0,4,3] [] [] t109460 = true := by
  decide +kernel
def t109459 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109459_ok : checkTreeNode 11 72 10 [5,8,2,0,1,0,6,0,4,3] [9] [] t109459 = true := by
  decide +kernel
def t109458 : CertTree := (.conflictDup 0 3 7 9)
theorem t109458_ok : checkTreeNode 11 72 10 [5,6,2,0,1,0,0,9,4,3] [] [] t109458 = true := by
  decide +kernel
def t109457 : CertTree := (.branch false t148782 [(3,t148783),(5,t148784),(7,t148785)])
theorem t109457_ok : checkTreeNode 11 72 10 [5,6,2,0,1,0,9,0,4,3] [] [] t109457 = true := by
  dsimp only [t109457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148782_ok,t148783_ok,t148784_ok,t148785_ok]
  decide +kernel
def t109456 : CertTree := (.dual 4 [(1,p 0x131ce7162906),(2,p 0x2239ce),(1,p 0x39ce)] [])
theorem t109456_ok : checkTreeNode 11 72 10 [5,6,2,0,1,9,0,0,4,3] [] [] t109456 = true := by
  decide +kernel
def t109455 : CertTree := (.conflictDup 0 2 2 4)
theorem t109455_ok : checkTreeNode 11 72 10 [5,6,2,9,1,0,0,0,4,3] [] [] t109455 = true := by
  decide +kernel
def t109454 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t109454_ok : checkTreeNode 11 72 10 [5,6,2,0,1,0,0,0,4,3] [9] [] t109454 = true := by
  decide +kernel
def t109453 : CertTree := (.branch false t148778 [(3,t148779),(6,t148780),(8,t148781)])
theorem t109453_ok : checkTreeNode 11 72 10 [6,5,2,0,1,8,0,4,0,3] [] [] t109453 = true := by
  dsimp only [t109453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148778_ok,t148779_ok,t148780_ok,t148781_ok]
  decide +kernel
def t109452 : CertTree := (.advance 7 9 t148777)
theorem t109452_ok : checkTreeNode 11 72 10 [5,0,2,0,1,7,0,4,6,3] [] [] t109452 = true := by
  dsimp only [t109452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148777_ok]
  decide +kernel
def t109451 : CertTree := (.conflictDup 5 7 7 10)
theorem t109451_ok : checkTreeNode 11 72 10 [5,0,2,0,1,6,9,4,8,3] [] [] t109451 = true := by
  decide +kernel
def t109450 : CertTree := (.conflictDup 2 4 8 10)
theorem t109450_ok : checkTreeNode 11 72 10 [5,0,2,9,1,6,0,4,8,3] [] [] t109450 = true := by
  decide +kernel
def t109449 : CertTree := (.conflictDup 1 3 8 10)
theorem t109449_ok : checkTreeNode 11 72 10 [5,9,2,0,1,6,0,4,8,3] [] [] t109449 = true := by
  decide +kernel
def t109448 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109448_ok : checkTreeNode 11 72 10 [5,0,2,0,1,6,0,4,8,3] [9] [] t109448 = true := by
  decide +kernel
def t109447 : CertTree := (.conflictDup 0 2 7 9)
theorem t109447_ok : checkTreeNode 11 72 10 [5,8,2,0,1,6,0,4,9,3] [] [] t109447 = true := by
  decide +kernel
def t109446 : CertTree := (.conflictDup 0 2 6 8)
theorem t109446_ok : checkTreeNode 11 72 10 [5,8,2,0,1,6,9,4,0,3] [] [] t109446 = true := by
  decide +kernel
def t109445 : CertTree := (.conflictDup 1 3 3 5)
theorem t109445_ok : checkTreeNode 11 72 10 [5,8,2,9,1,6,0,4,0,3] [] [] t109445 = true := by
  decide +kernel
def t109444 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109444_ok : checkTreeNode 11 72 10 [5,8,2,0,1,6,0,4,0,3] [9] [] t109444 = true := by
  decide +kernel
def t109443 : CertTree := (.branch false t148773 [(3,t148774),(5,t148775),(7,t148776)])
theorem t109443_ok : checkTreeNode 11 72 10 [6,7,2,0,1,0,4,0,5,3] [] [] t109443 = true := by
  dsimp only [t109443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148773_ok,t148774_ok,t148775_ok,t148776_ok]
  decide +kernel
def t109442 : CertTree := (.conflictDup 0 3 6 8)
theorem t109442_ok : checkTreeNode 11 72 10 [5,6,2,0,1,0,4,9,7,3] [] [] t109442 = true := by
  decide +kernel
def t109441 : CertTree := (.conflictDup 4 6 8 10)
theorem t109441_ok : checkTreeNode 11 72 10 [5,6,2,0,1,9,4,0,7,3] [] [] t109441 = true := by
  decide +kernel
def t109440 : CertTree := (.conflictDup 3 5 8 10)
theorem t109440_ok : checkTreeNode 11 72 10 [5,6,2,9,1,0,4,0,7,3] [] [] t109440 = true := by
  decide +kernel
def t109439 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109439_ok : checkTreeNode 11 72 10 [5,6,2,0,1,0,4,0,7,3] [9] [] t109439 = true := by
  decide +kernel
def t69853 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69853_ok : checkTreeNode 11 72 9 [6,0,2,0,1,0,8,5,4,3] [] [] t69853 = true := by
  decide +kernel
def t69852 : CertTree := (.conflictDup 4 6 7 9)
theorem t69852_ok : checkTreeNode 11 72 9 [6,0,2,0,1,8,0,5,4,3] [] [] t69852 = true := by
  decide +kernel
def t69851 : CertTree := (.conflictDup 3 5 7 9)
theorem t69851_ok : checkTreeNode 11 72 9 [6,0,2,8,1,0,0,5,4,3] [] [] t69851 = true := by
  decide +kernel
def t69850 : CertTree := (.dual 4 [(1,p 0x133463142908),(1,p 0xf3463142908)] [])
theorem t69850_ok : checkTreeNode 11 72 9 [6,8,2,0,1,0,0,5,4,3] [] [] t69850 = true := by
  decide +kernel
def t69849 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t69849_ok : checkTreeNode 11 72 9 [6,0,2,0,1,0,0,5,4,3] [8] [] t69849 = true := by
  decide +kernel
def t69848 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69848_ok : checkTreeNode 11 72 9 [6,0,2,0,1,0,5,8,4,3] [] [] t69848 = true := by
  decide +kernel
def t69847 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t69847_ok : checkTreeNode 11 72 9 [6,0,2,0,1,8,5,0,4,3] [] [] t69847 = true := by
  decide +kernel
def t69846 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69846_ok : checkTreeNode 11 72 9 [6,0,2,8,1,0,5,0,4,3] [] [] t69846 = true := by
  decide +kernel
def t69845 : CertTree := (.branch false t109464 [(3,t109465),(5,t109466),(7,t109467)])
theorem t69845_ok : checkTreeNode 11 72 9 [6,8,2,0,1,0,5,0,4,3] [] [] t69845 = true := by
  dsimp only [t69845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109464_ok,t109465_ok,t109466_ok,t109467_ok]
  decide +kernel
def t69844 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69844_ok : checkTreeNode 11 72 9 [6,0,2,0,1,0,5,0,4,3] [8] [] t69844 = true := by
  decide +kernel
def t69843 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69843_ok : checkTreeNode 11 72 9 [5,0,2,0,1,0,8,6,4,3] [] [] t69843 = true := by
  decide +kernel
def t69842 : CertTree := (.advance 4 6 t109463)
theorem t69842_ok : checkTreeNode 11 72 9 [5,0,2,0,1,8,0,6,4,3] [] [] t69842 = true := by
  dsimp only [t69842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109463_ok]
  decide +kernel
def t69841 : CertTree := (.conflictDup 2 4 7 9)
theorem t69841_ok : checkTreeNode 11 72 9 [5,0,2,8,1,0,0,6,4,3] [] [] t69841 = true := by
  decide +kernel
def t69840 : CertTree := (.conflictDup 0 2 7 10)
theorem t69840_ok : checkTreeNode 11 72 9 [5,8,2,0,1,0,0,6,4,3] [] [] t69840 = true := by
  decide +kernel
def t69839 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t69839_ok : checkTreeNode 11 72 9 [5,0,2,0,1,0,0,6,4,3] [8] [] t69839 = true := by
  decide +kernel
def t69838 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69838_ok : checkTreeNode 11 72 9 [5,0,2,0,1,0,6,8,4,3] [] [] t69838 = true := by
  decide +kernel
def t69837 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t69837_ok : checkTreeNode 11 72 9 [5,0,2,0,1,8,6,0,4,3] [] [] t69837 = true := by
  decide +kernel
def t69836 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69836_ok : checkTreeNode 11 72 9 [5,0,2,8,1,0,6,0,4,3] [] [] t69836 = true := by
  decide +kernel
def t69835 : CertTree := (.branch false t109459 [(3,t109460),(5,t109461),(7,t109462)])
theorem t69835_ok : checkTreeNode 11 72 9 [5,8,2,0,1,0,6,0,4,3] [] [] t69835 = true := by
  dsimp only [t69835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109459_ok,t109460_ok,t109461_ok,t109462_ok]
  decide +kernel
def t69834 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69834_ok : checkTreeNode 11 72 9 [5,0,2,0,1,0,6,0,4,3] [8] [] t69834 = true := by
  decide +kernel
def t69833 : CertTree := (.branch false t109454 [(3,t109455),(5,t109456),(6,t109457),(7,t109458)])
theorem t69833_ok : checkTreeNode 11 72 9 [5,6,2,0,1,0,0,0,4,3] [] [] t69833 = true := by
  dsimp only [t69833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109454_ok,t109455_ok,t109456_ok,t109457_ok,t109458_ok]
  decide +kernel
def t69832 : CertTree := (.conflictDup 0 2 8 10)
theorem t69832_ok : checkTreeNode 11 72 9 [6,5,2,0,1,0,0,4,8,3] [] [] t69832 = true := by
  decide +kernel
def t69831 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t69831_ok : checkTreeNode 11 72 9 [6,5,2,0,1,0,8,4,0,3] [] [] t69831 = true := by
  decide +kernel
def t69830 : CertTree := (.advance 4 6 t109453)
theorem t69830_ok : checkTreeNode 11 72 9 [6,5,2,0,1,8,0,4,0,3] [] [] t69830 = true := by
  dsimp only [t69830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109453_ok]
  decide +kernel
def t69829 : CertTree := (.conflictDup 0 2 2 5)
theorem t69829_ok : checkTreeNode 11 72 9 [6,5,2,8,1,0,0,4,0,3] [] [] t69829 = true := by
  decide +kernel
def t69828 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69828_ok : checkTreeNode 11 72 9 [6,5,2,0,1,0,0,4,0,3] [8] [] t69828 = true := by
  decide +kernel
def t69827 : CertTree := (.advance 8 10 t109452)
theorem t69827_ok : checkTreeNode 11 72 9 [5,0,2,0,1,7,0,4,6,3] [] [] t69827 = true := by
  dsimp only [t69827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109452_ok]
  decide +kernel
def t69826 : CertTree := (.branch false t109448 [(1,t109449),(3,t109450),(6,t109451)])
theorem t69826_ok : checkTreeNode 11 72 9 [5,0,2,0,1,6,0,4,8,3] [] [] t69826 = true := by
  dsimp only [t69826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109448_ok,t109449_ok,t109450_ok,t109451_ok]
  decide +kernel
def t69825 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t69825_ok : checkTreeNode 11 72 9 [5,0,2,0,1,6,8,4,0,3] [] [] t69825 = true := by
  decide +kernel
def t69824 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t69824_ok : checkTreeNode 11 72 9 [5,0,2,8,1,6,0,4,0,3] [] [] t69824 = true := by
  decide +kernel
def t69823 : CertTree := (.branch false t109444 [(3,t109445),(6,t109446),(8,t109447)])
theorem t69823_ok : checkTreeNode 11 72 9 [5,8,2,0,1,6,0,4,0,3] [] [] t69823 = true := by
  dsimp only [t69823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109444_ok,t109445_ok,t109446_ok,t109447_ok]
  decide +kernel
def t69822 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69822_ok : checkTreeNode 11 72 9 [5,0,2,0,1,6,0,4,0,3] [8] [] t69822 = true := by
  decide +kernel
def t69821 : CertTree := (.advance 1 3 t109443)
theorem t69821_ok : checkTreeNode 11 72 9 [6,7,2,0,1,0,4,0,5,3] [] [] t69821 = true := by
  dsimp only [t69821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109443_ok]
  decide +kernel
def t69820 : CertTree := (.conflictDup 0 2 8 10)
theorem t69820_ok : checkTreeNode 11 72 9 [6,5,2,0,1,0,4,0,8,3] [] [] t69820 = true := by
  decide +kernel
def t69819 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t69819_ok : checkTreeNode 11 72 9 [6,5,2,0,1,0,4,8,0,3] [] [] t69819 = true := by
  decide +kernel
def t69818 : CertTree := (.conflictDup 0 3 4 7)
theorem t69818_ok : checkTreeNode 11 72 9 [6,5,2,0,1,8,4,0,0,3] [] [] t69818 = true := by
  decide +kernel
def t69817 : CertTree := (.conflictDup 0 2 2 5)
theorem t69817_ok : checkTreeNode 11 72 9 [6,5,2,8,1,0,4,0,0,3] [] [] t69817 = true := by
  decide +kernel
def t69816 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69816_ok : checkTreeNode 11 72 9 [6,5,2,0,1,0,4,0,0,3] [8] [] t69816 = true := by
  decide +kernel
def t69815 : CertTree := (.branch false t109439 [(3,t109440),(5,t109441),(7,t109442)])
theorem t69815_ok : checkTreeNode 11 72 9 [5,6,2,0,1,0,4,0,7,3] [] [] t69815 = true := by
  dsimp only [t69815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109439_ok,t109440_ok,t109441_ok,t109442_ok]
  decide +kernel
def t38000 : CertTree := (.branch false t69849 [(1,t69850),(3,t69851),(5,t69852),(6,t69853)])
theorem t38000_ok : checkTreeNode 11 72 8 [6,0,2,0,1,0,0,5,4,3] [] [] t38000 = true := by
  dsimp only [t38000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69849_ok,t69850_ok,t69851_ok,t69852_ok,t69853_ok]
  decide +kernel
def t37999 : CertTree := (.branch false t69844 [(1,t69845),(3,t69846),(5,t69847),(7,t69848)])
theorem t37999_ok : checkTreeNode 11 72 8 [6,0,2,0,1,0,5,0,4,3] [] [] t37999 = true := by
  dsimp only [t37999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69844_ok,t69845_ok,t69846_ok,t69847_ok,t69848_ok]
  decide +kernel
def t37998 : CertTree := (.branch false t69839 [(1,t69840),(3,t69841),(5,t69842),(6,t69843)])
theorem t37998_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,0,6,4,3] [] [] t37998 = true := by
  dsimp only [t37998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69839_ok,t69840_ok,t69841_ok,t69842_ok,t69843_ok]
  decide +kernel
def t37997 : CertTree := (.branch false t69834 [(1,t69835),(3,t69836),(5,t69837),(7,t69838)])
theorem t37997_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,6,0,4,3] [] [] t37997 = true := by
  dsimp only [t37997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69834_ok,t69835_ok,t69836_ok,t69837_ok,t69838_ok]
  decide +kernel
def t37996 : CertTree := (.advance 1 3 t69833)
theorem t37996_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,0,0,4,3] [] [] t37996 = true := by
  dsimp only [t37996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69833_ok]
  decide +kernel
def t37995 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37995_ok : checkTreeNode 11 72 8 [6,0,2,0,1,0,7,4,5,3] [] [] t37995 = true := by
  decide +kernel
def t37994 : CertTree := (.conflictDup 4 6 8 10)
theorem t37994_ok : checkTreeNode 11 72 8 [6,0,2,0,1,7,0,4,5,3] [] [] t37994 = true := by
  decide +kernel
def t37993 : CertTree := (.conflictDup 3 5 8 10)
theorem t37993_ok : checkTreeNode 11 72 8 [6,0,2,7,1,0,0,4,5,3] [] [] t37993 = true := by
  decide +kernel
def t37992 : CertTree := (.conflictDup 1 3 7 9)
theorem t37992_ok : checkTreeNode 11 72 8 [6,7,2,0,1,0,0,4,5,3] [] [] t37992 = true := by
  decide +kernel
def t37991 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37991_ok : checkTreeNode 11 72 8 [6,0,2,0,1,0,0,4,5,3] [7] [] t37991 = true := by
  decide +kernel
def t37990 : CertTree := (.branch false t69828 [(3,t69829),(5,t69830),(6,t69831),(8,t69832)])
theorem t37990_ok : checkTreeNode 11 72 8 [6,5,2,0,1,0,0,4,0,3] [] [] t37990 = true := by
  dsimp only [t37990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69828_ok,t69829_ok,t69830_ok,t69831_ok,t69832_ok]
  decide +kernel
def t37989 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37989_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,7,4,6,3] [] [] t37989 = true := by
  decide +kernel
def t37988 : CertTree := (.advance 4 6 t69827)
theorem t37988_ok : checkTreeNode 11 72 8 [5,0,2,0,1,7,0,4,6,3] [] [] t37988 = true := by
  dsimp only [t37988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69827_ok]
  decide +kernel
def t37987 : CertTree := (.conflictDup 2 4 8 10)
theorem t37987_ok : checkTreeNode 11 72 8 [5,0,2,7,1,0,0,4,6,3] [] [] t37987 = true := by
  decide +kernel
def t37986 : CertTree := (.conflictDup 1 3 8 10)
theorem t37986_ok : checkTreeNode 11 72 8 [5,7,2,0,1,0,0,4,6,3] [] [] t37986 = true := by
  decide +kernel
def t37985 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37985_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,0,4,6,3] [7] [] t37985 = true := by
  decide +kernel
def t37984 : CertTree := (.branch false t69822 [(1,t69823),(3,t69824),(6,t69825),(8,t69826)])
theorem t37984_ok : checkTreeNode 11 72 8 [5,0,2,0,1,6,0,4,0,3] [] [] t37984 = true := by
  dsimp only [t37984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69822_ok,t69823_ok,t69824_ok,t69825_ok,t69826_ok]
  decide +kernel
def t37983 : CertTree := (.conflictDup 0 2 7 9)
theorem t37983_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,0,4,7,3] [] [] t37983 = true := by
  decide +kernel
def t37982 : CertTree := (.conflictDup 0 2 6 8)
theorem t37982_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,7,4,0,3] [] [] t37982 = true := by
  decide +kernel
def t37981 : CertTree := (.conflictDup 1 3 4 6)
theorem t37981_ok : checkTreeNode 11 72 8 [5,6,2,0,1,7,0,4,0,3] [] [] t37981 = true := by
  decide +kernel
def t37980 : CertTree := (.conflictDup 1 3 3 5)
theorem t37980_ok : checkTreeNode 11 72 8 [5,6,2,7,1,0,0,4,0,3] [] [] t37980 = true := by
  decide +kernel
def t37979 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37979_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,0,4,0,3] [7] [] t37979 = true := by
  decide +kernel
def t37978 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37978_ok : checkTreeNode 11 72 8 [6,0,2,0,1,0,4,7,5,3] [] [] t37978 = true := by
  decide +kernel
def t37977 : CertTree := (.conflictDup 4 6 8 10)
theorem t37977_ok : checkTreeNode 11 72 8 [6,0,2,0,1,7,4,0,5,3] [] [] t37977 = true := by
  decide +kernel
def t37976 : CertTree := (.conflictDup 3 5 8 10)
theorem t37976_ok : checkTreeNode 11 72 8 [6,0,2,7,1,0,4,0,5,3] [] [] t37976 = true := by
  decide +kernel
def t37975 : CertTree := (.advance 8 10 t69821)
theorem t37975_ok : checkTreeNode 11 72 8 [6,7,2,0,1,0,4,0,5,3] [] [] t37975 = true := by
  dsimp only [t37975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69821_ok]
  decide +kernel
def t37974 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37974_ok : checkTreeNode 11 72 8 [6,0,2,0,1,0,4,0,5,3] [7] [] t37974 = true := by
  decide +kernel
def t37973 : CertTree := (.branch false t69816 [(3,t69817),(5,t69818),(7,t69819),(8,t69820)])
theorem t37973_ok : checkTreeNode 11 72 8 [6,5,2,0,1,0,4,0,0,3] [] [] t37973 = true := by
  dsimp only [t37973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69816_ok,t69817_ok,t69818_ok,t69819_ok,t69820_ok]
  decide +kernel
def t37972 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37972_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,4,7,6,3] [] [] t37972 = true := by
  decide +kernel
def t37971 : CertTree := (.dual 9998 [(385,p 0x2a520e290614828f1c831a3082),(384,p 0x2a520e290614828f1c83162882),(769,p 0x21080e1882)] [])
theorem t37971_ok : checkTreeNode 11 72 8 [5,0,2,0,1,7,4,0,6,3] [] [] t37971 = true := by
  decide +kernel
def t37970 : CertTree := (.conflictDup 2 4 8 10)
theorem t37970_ok : checkTreeNode 11 72 8 [5,0,2,7,1,0,4,0,6,3] [] [] t37970 = true := by
  decide +kernel
def t37969 : CertTree := (.conflictDup 1 3 8 10)
theorem t37969_ok : checkTreeNode 11 72 8 [5,7,2,0,1,0,4,0,6,3] [] [] t37969 = true := by
  decide +kernel
def t37968 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37968_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,4,0,6,3] [7] [] t37968 = true := by
  decide +kernel
def t37967 : CertTree := (.advance 1 3 t69815)
theorem t37967_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,4,0,7,3] [] [] t37967 = true := by
  dsimp only [t37967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69815_ok]
  decide +kernel
def t37966 : CertTree := (.conflictDup 0 2 6 8)
theorem t37966_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,4,7,0,3] [] [] t37966 = true := by
  decide +kernel
def t37965 : CertTree := (.conflictDup 0 2 5 7)
theorem t37965_ok : checkTreeNode 11 72 8 [5,6,2,0,1,7,4,0,0,3] [] [] t37965 = true := by
  decide +kernel
def t37964 : CertTree := (.conflictDup 1 3 3 5)
theorem t37964_ok : checkTreeNode 11 72 8 [5,6,2,7,1,0,4,0,0,3] [] [] t37964 = true := by
  decide +kernel
def t37963 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37963_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,4,0,0,3] [7] [] t37963 = true := by
  decide +kernel
def t17973 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t17973_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,6,5,4,3] [] [] t17973 = true := by
  decide +kernel
def t17972 : CertTree := (.conflictDup 4 6 8 10)
theorem t17972_ok : checkTreeNode 11 72 7 [0,0,2,0,1,6,0,5,4,3] [] [] t17972 = true := by
  decide +kernel
def t17971 : CertTree := (.conflictDup 3 5 8 10)
theorem t17971_ok : checkTreeNode 11 72 7 [0,0,2,6,1,0,0,5,4,3] [] [] t17971 = true := by
  decide +kernel
def t17970 : CertTree := (.dual 4 [(1,p 0x133c631458a4187),(1,p 0xc6303)] [])
theorem t17970_ok : checkTreeNode 11 72 7 [0,6,2,0,1,0,0,5,4,3] [] [] t17970 = true := by
  decide +kernel
def t17969 : CertTree := (.advance 8 10 t38000)
theorem t17969_ok : checkTreeNode 11 72 7 [6,0,2,0,1,0,0,5,4,3] [] [] t17969 = true := by
  dsimp only [t17969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38000_ok]
  decide +kernel
def t17968 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t17968_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,0,5,4,3] [6] [] t17968 = true := by
  decide +kernel
def t17967 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t17967_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,5,6,4,3] [] [] t17967 = true := by
  decide +kernel
def t17966 : CertTree := (.conflictDup 4 6 8 10)
theorem t17966_ok : checkTreeNode 11 72 7 [0,0,2,0,1,6,5,0,4,3] [] [] t17966 = true := by
  decide +kernel
def t17965 : CertTree := (.conflictDup 3 5 8 10)
theorem t17965_ok : checkTreeNode 11 72 7 [0,0,2,6,1,0,5,0,4,3] [] [] t17965 = true := by
  decide +kernel
def t17964 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f18830c410b),(555,p 0x54a41c78e628b14830a4107),(5556,p 0x3)] [])
theorem t17964_ok : checkTreeNode 11 72 7 [0,6,2,0,1,0,5,0,4,3] [] [] t17964 = true := by
  decide +kernel
def t17963 : CertTree := (.advance 8 10 t37999)
theorem t17963_ok : checkTreeNode 11 72 7 [6,0,2,0,1,0,5,0,4,3] [] [] t17963 = true := by
  dsimp only [t17963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37999_ok]
  decide +kernel
def t17962 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t17962_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,5,0,4,3] [6] [] t17962 = true := by
  decide +kernel
def t17961 : CertTree := (.advance 8 10 t37998)
theorem t17961_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,0,6,4,3] [] [] t17961 = true := by
  dsimp only [t17961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37998_ok]
  decide +kernel
def t17960 : CertTree := (.advance 8 10 t37997)
theorem t17960_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,6,0,4,3] [] [] t17960 = true := by
  dsimp only [t17960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37997_ok]
  decide +kernel
def t17959 : CertTree := (.conflictDup 4 6 8 10)
theorem t17959_ok : checkTreeNode 11 72 7 [5,0,2,0,1,6,0,0,4,3] [] [] t17959 = true := by
  decide +kernel
def t17958 : CertTree := (.conflictDup 3 5 8 10)
theorem t17958_ok : checkTreeNode 11 72 7 [5,0,2,6,1,0,0,0,4,3] [] [] t17958 = true := by
  decide +kernel
def t17957 : CertTree := (.advance 8 10 t37996)
theorem t17957_ok : checkTreeNode 11 72 7 [5,6,2,0,1,0,0,0,4,3] [] [] t17957 = true := by
  dsimp only [t17957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37996_ok]
  decide +kernel
def t17956 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17956_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,0,0,4,3] [6] [] t17956 = true := by
  decide +kernel
def t17955 : CertTree := (.dual 4 [(1,p 0xf18c51629061c7),(1,p 0xc6303)] [])
theorem t17955_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,6,4,5,3] [] [] t17955 = true := by
  decide +kernel
def t17954 : CertTree := (.dual 10000 [(714,p 0x2a51cc28e51e390634d),(715,p 0x1c7),(3571,p 0x3)] [])
theorem t17954_ok : checkTreeNode 11 72 7 [0,0,2,0,1,6,0,4,5,3] [] [] t17954 = true := by
  decide +kernel
def t17953 : CertTree := (.conflictDup 2 4 8 10)
theorem t17953_ok : checkTreeNode 11 72 7 [0,0,2,6,1,0,0,4,5,3] [] [] t17953 = true := by
  decide +kernel
def t17952 : CertTree := (.conflictDup 1 3 8 10)
theorem t17952_ok : checkTreeNode 11 72 7 [0,6,2,0,1,0,0,4,5,3] [] [] t17952 = true := by
  decide +kernel
def t17951 : CertTree := (.branch false t37991 [(1,t37992),(3,t37993),(5,t37994),(6,t37995)])
theorem t17951_ok : checkTreeNode 11 72 7 [6,0,2,0,1,0,0,4,5,3] [] [] t17951 = true := by
  dsimp only [t17951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37991_ok,t37992_ok,t37993_ok,t37994_ok,t37995_ok]
  decide +kernel
def t17950 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t17950_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,0,4,5,3] [6] [] t17950 = true := by
  decide +kernel
def t17949 : CertTree := (.dual 4 [(1,p 0x133c631458a4187),(1,p 0xc6303)] [])
theorem t17949_ok : checkTreeNode 11 72 7 [0,5,2,0,1,0,0,4,6,3] [] [] t17949 = true := by
  decide +kernel
def t17948 : CertTree := (.dual 10001 [(667,p 0xa94940a49c890628d14830a410b),(666,p 0xa94940949c78e628b14830a4107),(1334,p 0xa4a468c6287),(666,p 0x3)] [])
theorem t17948_ok : checkTreeNode 11 72 7 [0,5,2,0,1,0,6,4,0,3] [] [] t17948 = true := by
  decide +kernel
def t17947 : CertTree := (.conflictDup 1 3 4 6)
theorem t17947_ok : checkTreeNode 11 72 7 [0,5,2,0,1,6,0,4,0,3] [] [] t17947 = true := by
  decide +kernel
def t17946 : CertTree := (.conflictDup 1 3 3 5)
theorem t17946_ok : checkTreeNode 11 72 7 [0,5,2,6,1,0,0,4,0,3] [] [] t17946 = true := by
  decide +kernel
def t17945 : CertTree := (.advance 1 3 t37990)
theorem t17945_ok : checkTreeNode 11 72 7 [6,5,2,0,1,0,0,4,0,3] [] [] t17945 = true := by
  dsimp only [t17945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37990_ok]
  decide +kernel
def t17944 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t17944_ok : checkTreeNode 11 72 7 [0,5,2,0,1,0,0,4,0,3] [6] [] t17944 = true := by
  decide +kernel
def t17943 : CertTree := (.branch false t37985 [(1,t37986),(3,t37987),(5,t37988),(6,t37989)])
theorem t17943_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,0,4,6,3] [] [] t17943 = true := by
  dsimp only [t17943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37985_ok,t37986_ok,t37987_ok,t37988_ok,t37989_ok]
  decide +kernel
def t17942 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17942_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,6,4,0,3] [] [] t17942 = true := by
  decide +kernel
def t17941 : CertTree := (.advance 4 6 t37984)
theorem t17941_ok : checkTreeNode 11 72 7 [5,0,2,0,1,6,0,4,0,3] [] [] t17941 = true := by
  dsimp only [t17941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37984_ok]
  decide +kernel
def t17940 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t17940_ok : checkTreeNode 11 72 7 [5,0,2,6,1,0,0,4,0,3] [] [] t17940 = true := by
  decide +kernel
def t17939 : CertTree := (.branch false t37979 [(3,t37980),(5,t37981),(6,t37982),(8,t37983)])
theorem t17939_ok : checkTreeNode 11 72 7 [5,6,2,0,1,0,0,4,0,3] [] [] t17939 = true := by
  dsimp only [t17939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37979_ok,t37980_ok,t37981_ok,t37982_ok,t37983_ok]
  decide +kernel
def t17938 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17938_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,0,4,0,3] [6] [] t17938 = true := by
  decide +kernel
def t17937 : CertTree := (.dual 4 [(1,p 0xf18c51629061c7),(1,p 0xc6303)] [])
theorem t17937_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,4,6,5,3] [] [] t17937 = true := by
  decide +kernel
def t17936 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t17936_ok : checkTreeNode 11 72 7 [0,0,2,0,1,6,4,0,5,3] [] [] t17936 = true := by
  decide +kernel
def t17935 : CertTree := (.conflictDup 2 4 8 10)
theorem t17935_ok : checkTreeNode 11 72 7 [0,0,2,6,1,0,4,0,5,3] [] [] t17935 = true := by
  decide +kernel
def t17934 : CertTree := (.conflictDup 1 3 8 10)
theorem t17934_ok : checkTreeNode 11 72 7 [0,6,2,0,1,0,4,0,5,3] [] [] t17934 = true := by
  decide +kernel
def t17933 : CertTree := (.branch false t37974 [(1,t37975),(3,t37976),(5,t37977),(7,t37978)])
theorem t17933_ok : checkTreeNode 11 72 7 [6,0,2,0,1,0,4,0,5,3] [] [] t17933 = true := by
  dsimp only [t17933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37974_ok,t37975_ok,t37976_ok,t37977_ok,t37978_ok]
  decide +kernel
def t17932 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t17932_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,4,0,5,3] [6] [] t17932 = true := by
  decide +kernel
def t17931 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f18830c410b),(555,p 0x54a41c78e628b14830a4107),(5556,p 0x3)] [])
theorem t17931_ok : checkTreeNode 11 72 7 [0,5,2,0,1,0,4,0,6,3] [] [] t17931 = true := by
  decide +kernel
def t17930 : CertTree := (.dual 10001 [(667,p 0xa94940a49c890628d14830a410b),(666,p 0xa94940949c78e628b14830a4107),(1334,p 0xa4a468c6287),(666,p 0x3)] [])
theorem t17930_ok : checkTreeNode 11 72 7 [0,5,2,0,1,0,4,6,0,3] [] [] t17930 = true := by
  decide +kernel
def t17929 : CertTree := (.conflictDup 1 3 4 6)
theorem t17929_ok : checkTreeNode 11 72 7 [0,5,2,0,1,6,4,0,0,3] [] [] t17929 = true := by
  decide +kernel
def t17928 : CertTree := (.conflictDup 1 3 3 5)
theorem t17928_ok : checkTreeNode 11 72 7 [0,5,2,6,1,0,4,0,0,3] [] [] t17928 = true := by
  decide +kernel
def t17927 : CertTree := (.advance 1 3 t37973)
theorem t17927_ok : checkTreeNode 11 72 7 [6,5,2,0,1,0,4,0,0,3] [] [] t17927 = true := by
  dsimp only [t17927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37973_ok]
  decide +kernel
def t17926 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t17926_ok : checkTreeNode 11 72 7 [0,5,2,0,1,0,4,0,0,3] [6] [] t17926 = true := by
  decide +kernel
def t17925 : CertTree := (.branch false t37968 [(1,t37969),(3,t37970),(5,t37971),(7,t37972)])
theorem t17925_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,4,0,6,3] [] [] t17925 = true := by
  dsimp only [t17925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37968_ok,t37969_ok,t37970_ok,t37971_ok,t37972_ok]
  decide +kernel
def t17924 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17924_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,4,6,0,3] [] [] t17924 = true := by
  decide +kernel
def t17923 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t17923_ok : checkTreeNode 11 72 7 [5,0,2,0,1,6,4,0,0,3] [] [] t17923 = true := by
  decide +kernel
def t17922 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t17922_ok : checkTreeNode 11 72 7 [5,0,2,6,1,0,4,0,0,3] [] [] t17922 = true := by
  decide +kernel
def t17921 : CertTree := (.branch false t37963 [(3,t37964),(5,t37965),(7,t37966),(8,t37967)])
theorem t17921_ok : checkTreeNode 11 72 7 [5,6,2,0,1,0,4,0,0,3] [] [] t17921 = true := by
  dsimp only [t17921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37963_ok,t37964_ok,t37965_ok,t37966_ok,t37967_ok]
  decide +kernel
def t17920 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17920_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,4,0,0,3] [6] [] t17920 = true := by
  decide +kernel
def t6454 : CertTree := (.branch false t17968 [(0,t17969),(1,t17970),(3,t17971),(5,t17972),(6,t17973)])
theorem t6454_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,0,5,4,3] [] [] t6454 = true := by
  dsimp only [t6454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17968_ok,t17969_ok,t17970_ok,t17971_ok,t17972_ok,t17973_ok]
  decide +kernel
def t6453 : CertTree := (.branch false t17962 [(0,t17963),(1,t17964),(3,t17965),(5,t17966),(7,t17967)])
theorem t6453_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,5,0,4,3] [] [] t6453 = true := by
  dsimp only [t6453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17962_ok,t17963_ok,t17964_ok,t17965_ok,t17966_ok,t17967_ok]
  decide +kernel
def t6452 : CertTree := (.dual 10000 [(278,p 0xaaa51cc24e51e390634d),(555,p 0xaaa51cc24e51a3106349),(278,p 0x151ce71221061c7),(833,p 0x1c3),(4445,p 0x3)] [])
theorem t6452_ok : checkTreeNode 11 72 6 [0,0,2,0,1,5,0,0,4,3] [] [] t6452 = true := by
  decide +kernel
def t6451 : CertTree := (.conflictDup 2 4 8 10)
theorem t6451_ok : checkTreeNode 11 72 6 [0,0,2,5,1,0,0,0,4,3] [] [] t6451 = true := by
  decide +kernel
def t6450 : CertTree := (.conflictDup 1 3 8 10)
theorem t6450_ok : checkTreeNode 11 72 6 [0,5,2,0,1,0,0,0,4,3] [] [] t6450 = true := by
  decide +kernel
def t6449 : CertTree := (.branch false t17956 [(1,t17957),(3,t17958),(5,t17959),(6,t17960),(7,t17961)])
theorem t6449_ok : checkTreeNode 11 72 6 [5,0,2,0,1,0,0,0,4,3] [] [] t6449 = true := by
  dsimp only [t6449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17956_ok,t17957_ok,t17958_ok,t17959_ok,t17960_ok,t17961_ok]
  decide +kernel
def t6448 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t6448_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,0,0,4,3] [5] [] t6448 = true := by
  decide +kernel
def t6447 : CertTree := (.branch false t17950 [(0,t17951),(1,t17952),(3,t17953),(5,t17954),(6,t17955)])
theorem t6447_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,0,4,5,3] [] [] t6447 = true := by
  dsimp only [t6447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17950_ok,t17951_ok,t17952_ok,t17953_ok,t17954_ok,t17955_ok]
  decide +kernel
def t6446 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6446_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,5,4,0,3] [] [] t6446 = true := by
  decide +kernel
def t6445 : CertTree := (.dual 16 [(2,p 0x1529282a41cc20e51a31062c7),(1,p 0x2a4a501c3),(1,p 0x4a521c3)] [])
theorem t6445_ok : checkTreeNode 11 72 6 [0,0,2,0,1,5,0,4,0,3] [] [] t6445 = true := by
  decide +kernel
def t6444 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t6444_ok : checkTreeNode 11 72 6 [0,0,2,5,1,0,0,4,0,3] [] [] t6444 = true := by
  decide +kernel
def t6443 : CertTree := (.branch false t17944 [(0,t17945),(3,t17946),(5,t17947),(6,t17948),(8,t17949)])
theorem t6443_ok : checkTreeNode 11 72 6 [0,5,2,0,1,0,0,4,0,3] [] [] t6443 = true := by
  dsimp only [t6443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17944_ok,t17945_ok,t17946_ok,t17947_ok,t17948_ok,t17949_ok]
  decide +kernel
def t6442 : CertTree := (.branch false t17938 [(1,t17939),(3,t17940),(5,t17941),(6,t17942),(8,t17943)])
theorem t6442_ok : checkTreeNode 11 72 6 [5,0,2,0,1,0,0,4,0,3] [] [] t6442 = true := by
  dsimp only [t6442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17938_ok,t17939_ok,t17940_ok,t17941_ok,t17942_ok,t17943_ok]
  decide +kernel
def t6441 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t6441_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,0,4,0,3] [5] [] t6441 = true := by
  decide +kernel
def t6440 : CertTree := (.branch false t17932 [(0,t17933),(1,t17934),(3,t17935),(5,t17936),(7,t17937)])
theorem t6440_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,4,0,5,3] [] [] t6440 = true := by
  dsimp only [t6440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17932_ok,t17933_ok,t17934_ok,t17935_ok,t17936_ok,t17937_ok]
  decide +kernel
def t6439 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6439_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,4,5,0,3] [] [] t6439 = true := by
  decide +kernel
def t6438 : CertTree := (.dual 10000 [(714,p 0x1554a41c520c29051e390634d),(715,p 0x2a4a101c7),(3571,p 0x3)] [])
theorem t6438_ok : checkTreeNode 11 72 6 [0,0,2,0,1,5,4,0,0,3] [] [] t6438 = true := by
  decide +kernel
def t6437 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731031862cb),(2,p 0xaaa520e4473143188249),(2,p 0x1529081e318a1c7),(1,p 0xa4a4318c145),(9,p 0x3)] [])
theorem t6437_ok : checkTreeNode 11 72 6 [0,0,2,5,1,0,4,0,0,3] [] [] t6437 = true := by
  decide +kernel
def t6436 : CertTree := (.branch false t17926 [(0,t17927),(3,t17928),(5,t17929),(7,t17930),(8,t17931)])
theorem t6436_ok : checkTreeNode 11 72 6 [0,5,2,0,1,0,4,0,0,3] [] [] t6436 = true := by
  dsimp only [t6436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17926_ok,t17927_ok,t17928_ok,t17929_ok,t17930_ok,t17931_ok]
  decide +kernel
def t6435 : CertTree := (.branch false t17920 [(1,t17921),(3,t17922),(5,t17923),(7,t17924),(8,t17925)])
theorem t6435_ok : checkTreeNode 11 72 6 [5,0,2,0,1,0,4,0,0,3] [] [] t6435 = true := by
  dsimp only [t6435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17920_ok,t17921_ok,t17922_ok,t17923_ok,t17924_ok,t17925_ok]
  decide +kernel
def t6434 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t6434_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,4,0,0,3] [5] [] t6434 = true := by
  decide +kernel
def t1813 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e6962882),(2,p 0xaaaa9483911cc51a5922082),(2,p 0x2aa94840f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t1813_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,2,0,0,0] [4] [] t1813 = true := by
  decide +kernel
def t1812 : CertTree := (.branch false t6448 [(0,t6449),(1,t6450),(3,t6451),(5,t6452),(6,t6453),(7,t6454)])
theorem t1812_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,0,0,4,3] [] [] t1812 = true := by
  dsimp only [t1812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6448_ok,t6449_ok,t6450_ok,t6451_ok,t6452_ok,t6453_ok,t6454_ok]
  decide +kernel
def t1811 : CertTree := (.branch false t6441 [(0,t6442),(1,t6443),(3,t6444),(5,t6445),(6,t6446),(8,t6447)])
theorem t1811_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,0,4,0,3] [] [] t1811 = true := by
  dsimp only [t1811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6441_ok,t6442_ok,t6443_ok,t6444_ok,t6445_ok,t6446_ok,t6447_ok]
  decide +kernel
def t1810 : CertTree := (.branch false t6434 [(0,t6435),(1,t6436),(3,t6437),(5,t6438),(7,t6439),(8,t6440)])
theorem t1810_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,4,0,0,3] [] [] t1810 = true := by
  dsimp only [t1810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6434_ok,t6435_ok,t6436_ok,t6437_ok,t6438_ok,t6439_ok,t6440_ok]
  decide +kernel
end Pure11L72
