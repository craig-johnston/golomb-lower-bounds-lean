import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211014 : CertTree := (.conflictDup 2 5 8 11)
theorem t211014_ok : checkTreeNode 12 85 18 [1,8,3,13,7,14,5,10,17,4,2] [] [] t211014 = true := by
  decide +kernel
def t211013 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211013_ok : checkTreeNode 12 85 18 [1,8,3,13,7,14,5,10,0,4,2] [17] [] t211013 = true := by
  decide +kernel
def t210544 : CertTree := (.branch false t211013 [(8,t211014)])
theorem t210544_ok : checkTreeNode 12 85 17 [1,8,3,13,7,14,5,10,0,4,2] [] [] t210544 = true := by
  dsimp only [t210544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211013_ok,t211014_ok]
  decide +kernel
def t209178 : CertTree := (.advance 2 4 t210544)
theorem t209178_ok : checkTreeNode 12 85 16 [1,8,3,13,7,14,5,10,0,4,2] [] [] t209178 = true := by
  dsimp only [t209178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210544_ok]
  decide +kernel
def t204850 : CertTree := (.conflictDup 5 7 8 11)
theorem t204850_ok : checkTreeNode 12 85 15 [1,8,3,0,7,14,5,10,13,4,2] [] [] t204850 = true := by
  decide +kernel
def t204849 : CertTree := (.conflictDup 2 4 8 10)
theorem t204849_ok : checkTreeNode 12 85 15 [1,8,3,14,7,0,5,10,13,4,2] [] [] t204849 = true := by
  decide +kernel
def t204848 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204848_ok : checkTreeNode 12 85 15 [1,8,3,0,7,0,5,10,13,4,2] [14] [] t204848 = true := by
  decide +kernel
def t204847 : CertTree := (.conflictDup 4 6 8 11)
theorem t204847_ok : checkTreeNode 12 85 15 [1,8,3,0,7,13,5,10,14,4,2] [] [] t204847 = true := by
  decide +kernel
def t204846 : CertTree := (.conflictDup 1 4 4 7)
theorem t204846_ok : checkTreeNode 12 85 15 [1,8,3,14,7,13,5,10,0,4,2] [] [] t204846 = true := by
  decide +kernel
def t204845 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204845_ok : checkTreeNode 12 85 15 [1,8,3,0,7,13,5,10,0,4,2] [14] [] t204845 = true := by
  decide +kernel
def t204844 : CertTree := (.conflictDup 3 5 8 11)
theorem t204844_ok : checkTreeNode 12 85 15 [1,8,3,13,7,0,5,10,14,4,2] [] [] t204844 = true := by
  decide +kernel
def t204843 : CertTree := (.advance 6 8 t209178)
theorem t204843_ok : checkTreeNode 12 85 15 [1,8,3,13,7,14,5,10,0,4,2] [] [] t204843 = true := by
  dsimp only [t204843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209178_ok]
  decide +kernel
def t204842 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204842_ok : checkTreeNode 12 85 15 [1,8,3,13,7,0,5,10,0,4,2] [14] [] t204842 = true := by
  decide +kernel
def t204841 : CertTree := (.conflictDup 6 8 8 10)
theorem t204841_ok : checkTreeNode 12 85 15 [1,8,3,0,7,10,5,13,14,4,2] [] [] t204841 = true := by
  decide +kernel
def t204840 : CertTree := (.conflictDup 2 4 4 6)
theorem t204840_ok : checkTreeNode 12 85 15 [1,8,3,14,7,10,5,13,0,4,2] [] [] t204840 = true := by
  decide +kernel
def t204839 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204839_ok : checkTreeNode 12 85 15 [1,8,3,0,7,10,5,13,0,4,2] [14] [] t204839 = true := by
  decide +kernel
def t193766 : CertTree := (.branch false t204848 [(3,t204849),(5,t204850)])
theorem t193766_ok : checkTreeNode 12 85 14 [1,8,3,0,7,0,5,10,13,4,2] [] [] t193766 = true := by
  dsimp only [t193766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204848_ok,t204849_ok,t204850_ok]
  decide +kernel
def t193765 : CertTree := (.branch false t204845 [(3,t204846),(8,t204847)])
theorem t193765_ok : checkTreeNode 12 85 14 [1,8,3,0,7,13,5,10,0,4,2] [] [] t193765 = true := by
  dsimp only [t193765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204845_ok,t204846_ok,t204847_ok]
  decide +kernel
def t193764 : CertTree := (.branch false t204842 [(5,t204843),(8,t204844)])
theorem t193764_ok : checkTreeNode 12 85 14 [1,8,3,13,7,0,5,10,0,4,2] [] [] t193764 = true := by
  dsimp only [t193764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204842_ok,t204843_ok,t204844_ok]
  decide +kernel
def t193763 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t193763_ok : checkTreeNode 12 85 14 [1,8,3,0,7,0,5,10,0,4,2] [13] [] t193763 = true := by
  decide +kernel
def t193762 : CertTree := (.conflictDup 4 6 8 10)
theorem t193762_ok : checkTreeNode 12 85 14 [1,8,3,0,7,10,5,0,13,4,2] [] [] t193762 = true := by
  decide +kernel
def t193761 : CertTree := (.branch false t204839 [(3,t204840),(8,t204841)])
theorem t193761_ok : checkTreeNode 12 85 14 [1,8,3,0,7,10,5,13,0,4,2] [] [] t193761 = true := by
  dsimp only [t193761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204839_ok,t204840_ok,t204841_ok]
  decide +kernel
def t193760 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t193760_ok : checkTreeNode 12 85 14 [1,8,3,13,7,10,5,0,0,4,2] [] [] t193760 = true := by
  decide +kernel
def t193759 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t193759_ok : checkTreeNode 12 85 14 [1,8,3,0,7,10,5,0,0,4,2] [13] [] t193759 = true := by
  decide +kernel
def t171680 : CertTree := (.branch false t193763 [(3,t193764),(5,t193765),(8,t193766)])
theorem t171680_ok : checkTreeNode 12 85 13 [1,8,3,0,7,0,5,10,0,4,2] [] [] t171680 = true := by
  dsimp only [t171680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193763_ok,t193764_ok,t193765_ok,t193766_ok]
  decide +kernel
def t171679 : CertTree := (.branch false t193759 [(3,t193760),(7,t193761),(8,t193762)])
theorem t171679_ok : checkTreeNode 12 85 13 [1,8,3,0,7,10,5,0,0,4,2] [] [] t171679 = true := by
  dsimp only [t171679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193759_ok,t193760_ok,t193761_ok,t193762_ok]
  decide +kernel
def t136945 : CertTree := (.advance 0 3 t171680)
theorem t136945_ok : checkTreeNode 12 85 12 [1,8,3,0,7,0,5,10,0,4,2] [] [] t136945 = true := by
  dsimp only [t136945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171680_ok]
  decide +kernel
def t136944 : CertTree := (.advance 0 3 t171679)
theorem t136944_ok : checkTreeNode 12 85 12 [1,8,3,0,7,10,5,0,0,4,2] [] [] t136944 = true := by
  dsimp only [t136944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171679_ok]
  decide +kernel
def t136943 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136943_ok : checkTreeNode 12 85 12 [1,0,3,7,0,9,5,8,11,4,2] [] [] t136943 = true := by
  decide +kernel
def t136942 : CertTree := (.dual 10003 [(608,p 0x5cb4a05a4e2526162882),(406,p 0x2e5a502927122082),(675,p 0x25290e1882)] [])
theorem t136942_ok : checkTreeNode 12 85 12 [1,0,3,7,11,9,5,8,0,4,2] [] [] t136942 = true := by
  decide +kernel
def t136941 : CertTree := (.conflictDup 0 4 5 8)
theorem t136941_ok : checkTreeNode 12 85 12 [1,11,3,7,0,9,5,8,0,4,2] [] [] t136941 = true := by
  decide +kernel
def t136940 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136940_ok : checkTreeNode 12 85 12 [1,0,3,7,0,9,5,8,0,4,2] [11] [] t136940 = true := by
  decide +kernel
def t136939 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t136939_ok : checkTreeNode 12 85 12 [1,0,3,7,0,8,5,9,11,4,2] [] [] t136939 = true := by
  decide +kernel
def t136938 : CertTree := (.dual 10003 [(608,p 0x5cb4a05a4e2526162882),(406,p 0x2e5a502927122082),(675,p 0x25290e1882)] [])
theorem t136938_ok : checkTreeNode 12 85 12 [1,0,3,7,11,8,5,9,0,4,2] [] [] t136938 = true := by
  decide +kernel
def t136937 : CertTree := (.conflictDup 1 3 6 8)
theorem t136937_ok : checkTreeNode 12 85 12 [1,11,3,7,0,8,5,9,0,4,2] [] [] t136937 = true := by
  decide +kernel
def t136936 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136936_ok : checkTreeNode 12 85 12 [1,0,3,7,0,8,5,9,0,4,2] [11] [] t136936 = true := by
  decide +kernel
def t98440 : CertTree := (.conflictDup 4 6 7 9)
theorem t98440_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,5,10,7,4,2] [] [] t98440 = true := by
  decide +kernel
def t98439 : CertTree := (.conflictDup 2 4 8 11)
theorem t98439_ok : checkTreeNode 12 85 11 [1,0,3,10,8,9,5,0,7,4,2] [] [] t98439 = true := by
  decide +kernel
def t98438 : CertTree := (.conflictDup 1 3 8 11)
theorem t98438_ok : checkTreeNode 12 85 11 [1,10,3,0,8,9,5,0,7,4,2] [] [] t98438 = true := by
  decide +kernel
def t98437 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t98437_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,5,0,7,4,2] [10] [] t98437 = true := by
  decide +kernel
def t98436 : CertTree := (.conflictDup 3 5 7 9)
theorem t98436_ok : checkTreeNode 12 85 11 [1,0,3,9,8,0,5,10,7,4,2] [] [] t98436 = true := by
  decide +kernel
def t98435 : CertTree := (.dual 20 [(2,p 0x2e5a0e2106162882),(1,p 0x25080e1882)] [])
theorem t98435_ok : checkTreeNode 12 85 11 [1,0,3,9,8,10,5,0,7,4,2] [] [] t98435 = true := by
  decide +kernel
def t98434 : CertTree := (.conflictDup 1 3 8 11)
theorem t98434_ok : checkTreeNode 12 85 11 [1,10,3,9,8,0,5,0,7,4,2] [] [] t98434 = true := by
  decide +kernel
def t98433 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t98433_ok : checkTreeNode 12 85 11 [1,0,3,9,8,0,5,0,7,4,2] [10] [] t98433 = true := by
  decide +kernel
def t98432 : CertTree := (.conflictDup 4 6 7 9)
theorem t98432_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,5,7,10,4,2] [] [] t98432 = true := by
  decide +kernel
def t98431 : CertTree := (.conflictDup 2 4 5 7)
theorem t98431_ok : checkTreeNode 12 85 11 [1,0,3,10,9,8,5,7,0,4,2] [] [] t98431 = true := by
  decide +kernel
def t98430 : CertTree := (.conflictDup 1 3 5 7)
theorem t98430_ok : checkTreeNode 12 85 11 [1,10,3,0,9,8,5,7,0,4,2] [] [] t98430 = true := by
  decide +kernel
def t98429 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98429_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,5,7,0,4,2] [10] [] t98429 = true := by
  decide +kernel
def t98428 : CertTree := (.conflictDup 5 7 8 10)
theorem t98428_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,5,7,10,4,2] [] [] t98428 = true := by
  decide +kernel
def t98427 : CertTree := (.conflictDup 2 5 5 8)
theorem t98427_ok : checkTreeNode 12 85 11 [1,0,3,10,8,9,5,7,0,4,2] [] [] t98427 = true := by
  decide +kernel
def t98426 : CertTree := (.conflictDup 0 3 5 7)
theorem t98426_ok : checkTreeNode 12 85 11 [1,10,3,0,8,9,5,7,0,4,2] [] [] t98426 = true := by
  decide +kernel
def t98425 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98425_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,5,7,0,4,2] [10] [] t98425 = true := by
  decide +kernel
def t98424 : CertTree := (.conflictDup 5 7 8 10)
theorem t98424_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,5,7,10,4,2] [] [] t98424 = true := by
  decide +kernel
def t98423 : CertTree := (.conflictDup 2 5 5 8)
theorem t98423_ok : checkTreeNode 12 85 11 [1,0,3,8,10,9,5,7,0,4,2] [] [] t98423 = true := by
  decide +kernel
def t98422 : CertTree := (.conflictDup 1 4 5 8)
theorem t98422_ok : checkTreeNode 12 85 11 [1,10,3,8,0,9,5,7,0,4,2] [] [] t98422 = true := by
  decide +kernel
def t98421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98421_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,5,7,0,4,2] [10] [] t98421 = true := by
  decide +kernel
def t98420 : CertTree := (.conflictDup 4 6 8 11)
theorem t98420_ok : checkTreeNode 12 85 11 [1,0,3,0,9,7,5,8,10,4,2] [] [] t98420 = true := by
  decide +kernel
def t98419 : CertTree := (.conflictDup 2 4 6 8)
theorem t98419_ok : checkTreeNode 12 85 11 [1,0,3,10,9,7,5,8,0,4,2] [] [] t98419 = true := by
  decide +kernel
def t98418 : CertTree := (.conflictDup 1 3 6 8)
theorem t98418_ok : checkTreeNode 12 85 11 [1,10,3,0,9,7,5,8,0,4,2] [] [] t98418 = true := by
  decide +kernel
def t98417 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98417_ok : checkTreeNode 12 85 11 [1,0,3,0,9,7,5,8,0,4,2] [10] [] t98417 = true := by
  decide +kernel
def t98416 : CertTree := (.conflictDup 6 8 8 10)
theorem t98416_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,5,9,10,4,2] [] [] t98416 = true := by
  decide +kernel
def t98415 : CertTree := (.conflictDup 2 5 5 8)
theorem t98415_ok : checkTreeNode 12 85 11 [1,0,3,10,8,7,5,9,0,4,2] [] [] t98415 = true := by
  decide +kernel
def t98414 : CertTree := (.conflictDup 0 3 6 8)
theorem t98414_ok : checkTreeNode 12 85 11 [1,10,3,0,8,7,5,9,0,4,2] [] [] t98414 = true := by
  decide +kernel
def t98413 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98413_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,5,9,0,4,2] [10] [] t98413 = true := by
  decide +kernel
def t98412 : CertTree := (.conflictDup 6 8 8 11)
theorem t98412_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,5,10,9,4,2] [] [] t98412 = true := by
  decide +kernel
def t98411 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t98411_ok : checkTreeNode 12 85 11 [1,0,3,8,10,7,5,0,9,4,2] [] [] t98411 = true := by
  decide +kernel
def t98410 : CertTree := (.conflictDup 1 3 8 10)
theorem t98410_ok : checkTreeNode 12 85 11 [1,10,3,8,0,7,5,0,9,4,2] [] [] t98410 = true := by
  decide +kernel
def t98409 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t98409_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,5,0,9,4,2] [10] [] t98409 = true := by
  decide +kernel
def t98408 : CertTree := (.conflictDup 6 8 8 10)
theorem t98408_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,5,9,10,4,2] [] [] t98408 = true := by
  decide +kernel
def t98407 : CertTree := (.conflictDup 2 5 5 8)
theorem t98407_ok : checkTreeNode 12 85 11 [1,0,3,8,10,7,5,9,0,4,2] [] [] t98407 = true := by
  decide +kernel
def t98406 : CertTree := (.conflictDup 0 3 6 8)
theorem t98406_ok : checkTreeNode 12 85 11 [1,10,3,8,0,7,5,9,0,4,2] [] [] t98406 = true := by
  decide +kernel
def t98405 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t98405_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,5,9,0,4,2] [10] [] t98405 = true := by
  decide +kernel
def t98404 : CertTree := (.conflictDup 4 6 8 11)
theorem t98404_ok : checkTreeNode 12 85 11 [1,0,3,0,7,9,5,8,10,4,2] [] [] t98404 = true := by
  decide +kernel
def t98403 : CertTree := (.conflictDup 2 4 6 8)
theorem t98403_ok : checkTreeNode 12 85 11 [1,0,3,10,7,9,5,8,0,4,2] [] [] t98403 = true := by
  decide +kernel
def t98402 : CertTree := (.conflictDup 1 3 6 8)
theorem t98402_ok : checkTreeNode 12 85 11 [1,10,3,0,7,9,5,8,0,4,2] [] [] t98402 = true := by
  decide +kernel
def t98401 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98401_ok : checkTreeNode 12 85 11 [1,0,3,0,7,9,5,8,0,4,2] [10] [] t98401 = true := by
  decide +kernel
def t98400 : CertTree := (.conflictDup 6 8 8 10)
theorem t98400_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,5,9,10,4,2] [] [] t98400 = true := by
  decide +kernel
def t98399 : CertTree := (.conflictDup 2 4 5 7)
theorem t98399_ok : checkTreeNode 12 85 11 [1,0,3,10,7,8,5,9,0,4,2] [] [] t98399 = true := by
  decide +kernel
def t98398 : CertTree := (.conflictDup 0 3 6 8)
theorem t98398_ok : checkTreeNode 12 85 11 [1,10,3,0,7,8,5,9,0,4,2] [] [] t98398 = true := by
  decide +kernel
def t98397 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98397_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,5,9,0,4,2] [10] [] t98397 = true := by
  decide +kernel
def t98396 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t98396_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,5,0,10,4,2] [] [] t98396 = true := by
  decide +kernel
def t98395 : CertTree := (.advance 1 3 t136945)
theorem t98395_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,5,10,0,4,2] [] [] t98395 = true := by
  dsimp only [t98395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136945_ok]
  decide +kernel
def t98394 : CertTree := (.advance 1 3 t136944)
theorem t98394_ok : checkTreeNode 12 85 11 [1,8,3,0,7,10,5,0,0,4,2] [] [] t98394 = true := by
  dsimp only [t98394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136944_ok]
  decide +kernel
def t98393 : CertTree := (.dual 4 [(1,p 0x5d321071e398a),(1,p 0x4210)] [])
theorem t98393_ok : checkTreeNode 12 85 11 [1,8,3,10,7,0,5,0,0,4,2] [] [] t98393 = true := by
  decide +kernel
def t98392 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t98392_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,5,0,0,4,2] [10] [] t98392 = true := by
  decide +kernel
def t98391 : CertTree := (.branch false t136940 [(1,t136941),(4,t136942),(8,t136943)])
theorem t98391_ok : checkTreeNode 12 85 11 [1,0,3,7,0,9,5,8,0,4,2] [] [] t98391 = true := by
  dsimp only [t98391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136940_ok,t136941_ok,t136942_ok,t136943_ok]
  decide +kernel
def t98390 : CertTree := (.branch false t136936 [(1,t136937),(4,t136938),(8,t136939)])
theorem t98390_ok : checkTreeNode 12 85 11 [1,0,3,7,0,8,5,9,0,4,2] [] [] t98390 = true := by
  dsimp only [t98390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136936_ok,t136937_ok,t136938_ok,t136939_ok]
  decide +kernel
def t60613 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60613_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,5,9,7,4,2] [] [] t60613 = true := by
  decide +kernel
def t60612 : CertTree := (.branch false t98437 [(1,t98438),(3,t98439),(7,t98440)])
theorem t60612_ok : checkTreeNode 12 85 10 [1,0,3,0,8,9,5,0,7,4,2] [] [] t60612 = true := by
  dsimp only [t60612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98437_ok,t98438_ok,t98439_ok,t98440_ok]
  decide +kernel
def t60611 : CertTree := (.branch false t98433 [(1,t98434),(5,t98435),(7,t98436)])
theorem t60611_ok : checkTreeNode 12 85 10 [1,0,3,9,8,0,5,0,7,4,2] [] [] t60611 = true := by
  dsimp only [t60611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98433_ok,t98434_ok,t98435_ok,t98436_ok]
  decide +kernel
def t60610 : CertTree := (.conflictDup 0 3 8 11)
theorem t60610_ok : checkTreeNode 12 85 10 [1,9,3,0,8,0,5,0,7,4,2] [] [] t60610 = true := by
  decide +kernel
def t60609 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60609_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,5,0,7,4,2] [9] [] t60609 = true := by
  decide +kernel
def t60608 : CertTree := (.conflictDup 5 7 8 10)
theorem t60608_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,5,7,9,4,2] [] [] t60608 = true := by
  decide +kernel
def t60607 : CertTree := (.branch false t98429 [(1,t98430),(3,t98431),(8,t98432)])
theorem t60607_ok : checkTreeNode 12 85 10 [1,0,3,0,9,8,5,7,0,4,2] [] [] t60607 = true := by
  dsimp only [t60607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98429_ok,t98430_ok,t98431_ok,t98432_ok]
  decide +kernel
def t60606 : CertTree := (.conflictDup 2 4 6 8)
theorem t60606_ok : checkTreeNode 12 85 10 [1,0,3,9,0,8,5,7,0,4,2] [] [] t60606 = true := by
  decide +kernel
def t60605 : CertTree := (.conflictDup 1 3 6 8)
theorem t60605_ok : checkTreeNode 12 85 10 [1,9,3,0,0,8,5,7,0,4,2] [] [] t60605 = true := by
  decide +kernel
def t60604 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60604_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,5,7,0,4,2] [9] [] t60604 = true := by
  decide +kernel
def t60603 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t60603_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,5,7,9,4,2] [] [] t60603 = true := by
  decide +kernel
def t60602 : CertTree := (.branch false t98425 [(1,t98426),(3,t98427),(8,t98428)])
theorem t60602_ok : checkTreeNode 12 85 10 [1,0,3,0,8,9,5,7,0,4,2] [] [] t60602 = true := by
  dsimp only [t60602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98425_ok,t98426_ok,t98427_ok,t98428_ok]
  decide +kernel
def t60601 : CertTree := (.conflictDup 2 4 6 8)
theorem t60601_ok : checkTreeNode 12 85 10 [1,0,3,9,8,0,5,7,0,4,2] [] [] t60601 = true := by
  decide +kernel
def t60600 : CertTree := (.conflictDup 1 3 6 8)
theorem t60600_ok : checkTreeNode 12 85 10 [1,9,3,0,8,0,5,7,0,4,2] [] [] t60600 = true := by
  decide +kernel
def t60599 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60599_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,5,7,0,4,2] [9] [] t60599 = true := by
  decide +kernel
def t60598 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60598_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,5,7,9,4,2] [] [] t60598 = true := by
  decide +kernel
def t60597 : CertTree := (.branch false t98421 [(1,t98422),(4,t98423),(8,t98424)])
theorem t60597_ok : checkTreeNode 12 85 10 [1,0,3,8,0,9,5,7,0,4,2] [] [] t60597 = true := by
  dsimp only [t60597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98421_ok,t98422_ok,t98423_ok,t98424_ok]
  decide +kernel
def t60596 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60596_ok : checkTreeNode 12 85 10 [1,0,3,8,9,0,5,7,0,4,2] [] [] t60596 = true := by
  decide +kernel
def t60595 : CertTree := (.conflictDup 1 3 6 8)
theorem t60595_ok : checkTreeNode 12 85 10 [1,9,3,8,0,0,5,7,0,4,2] [] [] t60595 = true := by
  decide +kernel
def t60594 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60594_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,5,7,0,4,2] [9] [] t60594 = true := by
  decide +kernel
def t60593 : CertTree := (.conflictDup 6 8 8 10)
theorem t60593_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,5,8,9,4,2] [] [] t60593 = true := by
  decide +kernel
def t60592 : CertTree := (.branch false t98417 [(1,t98418),(3,t98419),(8,t98420)])
theorem t60592_ok : checkTreeNode 12 85 10 [1,0,3,0,9,7,5,8,0,4,2] [] [] t60592 = true := by
  dsimp only [t60592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98417_ok,t98418_ok,t98419_ok,t98420_ok]
  decide +kernel
def t60591 : CertTree := (.conflictDup 2 4 5 7)
theorem t60591_ok : checkTreeNode 12 85 10 [1,0,3,9,0,7,5,8,0,4,2] [] [] t60591 = true := by
  decide +kernel
def t60590 : CertTree := (.conflictDup 0 3 6 8)
theorem t60590_ok : checkTreeNode 12 85 10 [1,9,3,0,0,7,5,8,0,4,2] [] [] t60590 = true := by
  decide +kernel
def t60589 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60589_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,5,8,0,4,2] [9] [] t60589 = true := by
  decide +kernel
def t60588 : CertTree := (.conflictDup 4 6 8 11)
theorem t60588_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,5,0,9,4,2] [] [] t60588 = true := by
  decide +kernel
def t60587 : CertTree := (.branch false t98413 [(1,t98414),(3,t98415),(8,t98416)])
theorem t60587_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,5,9,0,4,2] [] [] t60587 = true := by
  dsimp only [t60587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98413_ok,t98414_ok,t98415_ok,t98416_ok]
  decide +kernel
def t60586 : CertTree := (.conflictDup 2 4 5 7)
theorem t60586_ok : checkTreeNode 12 85 10 [1,0,3,9,8,7,5,0,0,4,2] [] [] t60586 = true := by
  decide +kernel
def t60585 : CertTree := (.conflictDup 1 3 5 7)
theorem t60585_ok : checkTreeNode 12 85 10 [1,9,3,0,8,7,5,0,0,4,2] [] [] t60585 = true := by
  decide +kernel
def t60584 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60584_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,5,0,0,4,2] [9] [] t60584 = true := by
  decide +kernel
def t60583 : CertTree := (.branch false t98409 [(1,t98410),(4,t98411),(7,t98412)])
theorem t60583_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,5,0,9,4,2] [] [] t60583 = true := by
  dsimp only [t60583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98409_ok,t98410_ok,t98411_ok,t98412_ok]
  decide +kernel
def t60582 : CertTree := (.branch false t98405 [(1,t98406),(4,t98407),(8,t98408)])
theorem t60582_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,5,9,0,4,2] [] [] t60582 = true := by
  dsimp only [t60582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98405_ok,t98406_ok,t98407_ok,t98408_ok]
  decide +kernel
def t60581 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60581_ok : checkTreeNode 12 85 10 [1,0,3,8,9,7,5,0,0,4,2] [] [] t60581 = true := by
  decide +kernel
def t60580 : CertTree := (.conflictDup 1 3 5 7)
theorem t60580_ok : checkTreeNode 12 85 10 [1,9,3,8,0,7,5,0,0,4,2] [] [] t60580 = true := by
  decide +kernel
def t60579 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t60579_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,5,0,0,4,2] [9] [] t60579 = true := by
  decide +kernel
def t60578 : CertTree := (.conflictDup 6 8 8 11)
theorem t60578_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,9,8,4,2] [] [] t60578 = true := by
  decide +kernel
def t60577 : CertTree := (.conflictDup 5 7 8 11)
theorem t60577_ok : checkTreeNode 12 85 10 [1,0,3,0,7,9,5,0,8,4,2] [] [] t60577 = true := by
  decide +kernel
def t60576 : CertTree := (.conflictDup 2 4 8 10)
theorem t60576_ok : checkTreeNode 12 85 10 [1,0,3,9,7,0,5,0,8,4,2] [] [] t60576 = true := by
  decide +kernel
def t60575 : CertTree := (.conflictDup 1 3 8 10)
theorem t60575_ok : checkTreeNode 12 85 10 [1,9,3,0,7,0,5,0,8,4,2] [] [] t60575 = true := by
  decide +kernel
def t60574 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60574_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,0,8,4,2] [9] [] t60574 = true := by
  decide +kernel
def t60573 : CertTree := (.conflictDup 6 8 8 10)
theorem t60573_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,8,9,4,2] [] [] t60573 = true := by
  decide +kernel
def t60572 : CertTree := (.branch false t98401 [(1,t98402),(3,t98403),(8,t98404)])
theorem t60572_ok : checkTreeNode 12 85 10 [1,0,3,0,7,9,5,8,0,4,2] [] [] t60572 = true := by
  dsimp only [t60572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98401_ok,t98402_ok,t98403_ok,t98404_ok]
  decide +kernel
def t60571 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60571_ok : checkTreeNode 12 85 10 [1,0,3,9,7,0,5,8,0,4,2] [] [] t60571 = true := by
  decide +kernel
def t60570 : CertTree := (.conflictDup 0 3 6 8)
theorem t60570_ok : checkTreeNode 12 85 10 [1,9,3,0,7,0,5,8,0,4,2] [] [] t60570 = true := by
  decide +kernel
def t60569 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60569_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,8,0,4,2] [9] [] t60569 = true := by
  decide +kernel
def t60568 : CertTree := (.conflictDup 4 6 8 11)
theorem t60568_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,5,0,9,4,2] [] [] t60568 = true := by
  decide +kernel
def t60567 : CertTree := (.branch false t98397 [(1,t98398),(3,t98399),(8,t98400)])
theorem t60567_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,5,9,0,4,2] [] [] t60567 = true := by
  dsimp only [t60567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98397_ok,t98398_ok,t98399_ok,t98400_ok]
  decide +kernel
def t60566 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60566_ok : checkTreeNode 12 85 10 [1,0,3,9,7,8,5,0,0,4,2] [] [] t60566 = true := by
  decide +kernel
def t60565 : CertTree := (.conflictDup 0 3 5 7)
theorem t60565_ok : checkTreeNode 12 85 10 [1,9,3,0,7,8,5,0,0,4,2] [] [] t60565 = true := by
  decide +kernel
def t60564 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t60564_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,5,0,0,4,2] [9] [] t60564 = true := by
  decide +kernel
def t60563 : CertTree := (.branch false t98392 [(3,t98393),(5,t98394),(7,t98395),(8,t98396)])
theorem t60563_ok : checkTreeNode 12 85 10 [1,8,3,0,7,0,5,0,0,4,2] [] [] t60563 = true := by
  dsimp only [t60563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98392_ok,t98393_ok,t98394_ok,t98395_ok,t98396_ok]
  decide +kernel
def t60562 : CertTree := (.conflictDup 6 8 8 11)
theorem t60562_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,5,9,8,4,2] [] [] t60562 = true := by
  decide +kernel
def t60561 : CertTree := (.conflictDup 5 7 8 11)
theorem t60561_ok : checkTreeNode 12 85 10 [1,0,3,7,0,9,5,0,8,4,2] [] [] t60561 = true := by
  decide +kernel
def t60560 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t60560_ok : checkTreeNode 12 85 10 [1,0,3,7,9,0,5,0,8,4,2] [] [] t60560 = true := by
  decide +kernel
def t60559 : CertTree := (.conflictDup 1 3 8 10)
theorem t60559_ok : checkTreeNode 12 85 10 [1,9,3,7,0,0,5,0,8,4,2] [] [] t60559 = true := by
  decide +kernel
def t60558 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t60558_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,5,0,8,4,2] [9] [] t60558 = true := by
  decide +kernel
def t60557 : CertTree := (.conflictDup 6 8 8 10)
theorem t60557_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,5,8,9,4,2] [] [] t60557 = true := by
  decide +kernel
def t60556 : CertTree := (.advance 2 4 t98391)
theorem t60556_ok : checkTreeNode 12 85 10 [1,0,3,7,0,9,5,8,0,4,2] [] [] t60556 = true := by
  dsimp only [t60556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98391_ok]
  decide +kernel
def t60555 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t60555_ok : checkTreeNode 12 85 10 [1,0,3,7,9,0,5,8,0,4,2] [] [] t60555 = true := by
  decide +kernel
def t60554 : CertTree := (.conflictDup 0 3 6 8)
theorem t60554_ok : checkTreeNode 12 85 10 [1,9,3,7,0,0,5,8,0,4,2] [] [] t60554 = true := by
  decide +kernel
def t60553 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t60553_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,5,8,0,4,2] [9] [] t60553 = true := by
  decide +kernel
def t60552 : CertTree := (.conflictDup 5 7 8 10)
theorem t60552_ok : checkTreeNode 12 85 10 [1,0,3,7,0,8,5,0,9,4,2] [] [] t60552 = true := by
  decide +kernel
def t60551 : CertTree := (.advance 2 4 t98390)
theorem t60551_ok : checkTreeNode 12 85 10 [1,0,3,7,0,8,5,9,0,4,2] [] [] t60551 = true := by
  dsimp only [t60551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98390_ok]
  decide +kernel
def t60550 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t60550_ok : checkTreeNode 12 85 10 [1,0,3,7,9,8,5,0,0,4,2] [] [] t60550 = true := by
  decide +kernel
def t60549 : CertTree := (.conflictDup 0 3 5 7)
theorem t60549_ok : checkTreeNode 12 85 10 [1,9,3,7,0,8,5,0,0,4,2] [] [] t60549 = true := by
  decide +kernel
def t60548 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t60548_ok : checkTreeNode 12 85 10 [1,0,3,7,0,8,5,0,0,4,2] [9] [] t60548 = true := by
  decide +kernel
def t32169 : CertTree := (.conflictDup 6 8 8 11)
theorem t32169_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,5,8,7,4,2] [] [] t32169 = true := by
  decide +kernel
def t32168 : CertTree := (.conflictDup 5 7 8 11)
theorem t32168_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,5,0,7,4,2] [] [] t32168 = true := by
  decide +kernel
def t32167 : CertTree := (.branch false t60609 [(1,t60610),(3,t60611),(5,t60612),(7,t60613)])
theorem t32167_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,5,0,7,4,2] [] [] t32167 = true := by
  dsimp only [t32167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60609_ok,t60610_ok,t60611_ok,t60612_ok,t60613_ok]
  decide +kernel
def t32166 : CertTree := (.conflictDup 2 4 8 10)
theorem t32166_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,5,0,7,4,2] [] [] t32166 = true := by
  decide +kernel
def t32165 : CertTree := (.conflictDup 1 3 8 10)
theorem t32165_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,5,0,7,4,2] [] [] t32165 = true := by
  decide +kernel
def t32164 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t32164_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,5,0,7,4,2] [8] [] t32164 = true := by
  decide +kernel
def t32163 : CertTree := (.conflictDup 6 8 8 10)
theorem t32163_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,5,7,8,4,2] [] [] t32163 = true := by
  decide +kernel
def t32162 : CertTree := (.branch false t60604 [(1,t60605),(3,t60606),(4,t60607),(8,t60608)])
theorem t32162_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,5,7,0,4,2] [] [] t32162 = true := by
  dsimp only [t32162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60604_ok,t60605_ok,t60606_ok,t60607_ok,t60608_ok]
  decide +kernel
def t32161 : CertTree := (.branch false t60599 [(1,t60600),(3,t60601),(5,t60602),(8,t60603)])
theorem t32161_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,5,7,0,4,2] [] [] t32161 = true := by
  dsimp only [t32161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60599_ok,t60600_ok,t60601_ok,t60602_ok,t60603_ok]
  decide +kernel
def t32160 : CertTree := (.branch false t60594 [(1,t60595),(4,t60596),(5,t60597),(8,t60598)])
theorem t32160_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,5,7,0,4,2] [] [] t32160 = true := by
  dsimp only [t32160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60594_ok,t60595_ok,t60596_ok,t60597_ok,t60598_ok]
  decide +kernel
def t32159 : CertTree := (.conflictDup 0 3 6 8)
theorem t32159_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,5,7,0,4,2] [] [] t32159 = true := by
  decide +kernel
def t32158 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t32158_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,5,7,0,4,2] [8] [] t32158 = true := by
  decide +kernel
def t32157 : CertTree := (.conflictDup 5 7 8 10)
theorem t32157_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,5,0,8,4,2] [] [] t32157 = true := by
  decide +kernel
def t32156 : CertTree := (.branch false t60589 [(1,t60590),(3,t60591),(4,t60592),(8,t60593)])
theorem t32156_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,5,8,0,4,2] [] [] t32156 = true := by
  dsimp only [t32156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60589_ok,t60590_ok,t60591_ok,t60592_ok,t60593_ok]
  decide +kernel
def t32155 : CertTree := (.branch false t60584 [(1,t60585),(3,t60586),(7,t60587),(8,t60588)])
theorem t32155_ok : checkTreeNode 12 85 9 [1,0,3,0,8,7,5,0,0,4,2] [] [] t32155 = true := by
  dsimp only [t32155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60584_ok,t60585_ok,t60586_ok,t60587_ok,t60588_ok]
  decide +kernel
def t32154 : CertTree := (.branch false t60579 [(1,t60580),(4,t60581),(7,t60582),(8,t60583)])
theorem t32154_ok : checkTreeNode 12 85 9 [1,0,3,8,0,7,5,0,0,4,2] [] [] t32154 = true := by
  dsimp only [t32154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60579_ok,t60580_ok,t60581_ok,t60582_ok,t60583_ok]
  decide +kernel
def t32153 : CertTree := (.conflictDup 0 3 5 7)
theorem t32153_ok : checkTreeNode 12 85 9 [1,8,3,0,0,7,5,0,0,4,2] [] [] t32153 = true := by
  decide +kernel
def t32152 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t32152_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,5,0,0,4,2] [8] [] t32152 = true := by
  decide +kernel
def t32151 : CertTree := (.branch false t60574 [(1,t60575),(3,t60576),(5,t60577),(7,t60578)])
theorem t32151_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,5,0,8,4,2] [] [] t32151 = true := by
  dsimp only [t32151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60574_ok,t60575_ok,t60576_ok,t60577_ok,t60578_ok]
  decide +kernel
def t32150 : CertTree := (.branch false t60569 [(1,t60570),(3,t60571),(5,t60572),(8,t60573)])
theorem t32150_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,5,8,0,4,2] [] [] t32150 = true := by
  dsimp only [t32150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60569_ok,t60570_ok,t60571_ok,t60572_ok,t60573_ok]
  decide +kernel
def t32149 : CertTree := (.branch false t60564 [(1,t60565),(3,t60566),(7,t60567),(8,t60568)])
theorem t32149_ok : checkTreeNode 12 85 9 [1,0,3,0,7,8,5,0,0,4,2] [] [] t32149 = true := by
  dsimp only [t32149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60564_ok,t60565_ok,t60566_ok,t60567_ok,t60568_ok]
  decide +kernel
def t32148 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t32148_ok : checkTreeNode 12 85 9 [1,0,3,8,7,0,5,0,0,4,2] [] [] t32148 = true := by
  decide +kernel
def t32147 : CertTree := (.advance 0 2 t60563)
theorem t32147_ok : checkTreeNode 12 85 9 [1,8,3,0,7,0,5,0,0,4,2] [] [] t32147 = true := by
  dsimp only [t32147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60563_ok]
  decide +kernel
def t32146 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t32146_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,5,0,0,4,2] [8] [] t32146 = true := by
  decide +kernel
def t32145 : CertTree := (.branch false t60558 [(1,t60559),(4,t60560),(5,t60561),(7,t60562)])
theorem t32145_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,5,0,8,4,2] [] [] t32145 = true := by
  dsimp only [t32145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60558_ok,t60559_ok,t60560_ok,t60561_ok,t60562_ok]
  decide +kernel
def t32144 : CertTree := (.branch false t60553 [(1,t60554),(4,t60555),(5,t60556),(8,t60557)])
theorem t32144_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,5,8,0,4,2] [] [] t32144 = true := by
  dsimp only [t32144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60553_ok,t60554_ok,t60555_ok,t60556_ok,t60557_ok]
  decide +kernel
def t32143 : CertTree := (.branch false t60548 [(1,t60549),(4,t60550),(7,t60551),(8,t60552)])
theorem t32143_ok : checkTreeNode 12 85 9 [1,0,3,7,0,8,5,0,0,4,2] [] [] t32143 = true := by
  dsimp only [t32143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60548_ok,t60549_ok,t60550_ok,t60551_ok,t60552_ok]
  decide +kernel
def t32142 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t32142_ok : checkTreeNode 12 85 9 [1,0,3,7,8,0,5,0,0,4,2] [] [] t32142 = true := by
  decide +kernel
def t32141 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t32141_ok : checkTreeNode 12 85 9 [1,8,3,7,0,0,5,0,0,4,2] [] [] t32141 = true := by
  decide +kernel
def t32140 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t32140_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,5,0,0,4,2] [8] [] t32140 = true := by
  decide +kernel
def t16130 : CertTree := (.branch false t32164 [(1,t32165),(3,t32166),(4,t32167),(5,t32168),(7,t32169)])
theorem t16130_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,0,7,4,2] [] [] t16130 = true := by
  dsimp only [t16130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32164_ok,t32165_ok,t32166_ok,t32167_ok,t32168_ok,t32169_ok]
  decide +kernel
def t16129 : CertTree := (.branch false t32158 [(1,t32159),(3,t32160),(4,t32161),(5,t32162),(8,t32163)])
theorem t16129_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,7,0,4,2] [] [] t16129 = true := by
  dsimp only [t16129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32158_ok,t32159_ok,t32160_ok,t32161_ok,t32162_ok,t32163_ok]
  decide +kernel
def t16128 : CertTree := (.branch false t32152 [(1,t32153),(3,t32154),(4,t32155),(7,t32156),(8,t32157)])
theorem t16128_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,5,0,0,4,2] [] [] t16128 = true := by
  dsimp only [t16128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32152_ok,t32153_ok,t32154_ok,t32155_ok,t32156_ok,t32157_ok]
  decide +kernel
def t16127 : CertTree := (.branch false t32146 [(1,t32147),(3,t32148),(5,t32149),(7,t32150),(8,t32151)])
theorem t16127_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,5,0,0,4,2] [] [] t16127 = true := by
  dsimp only [t16127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32146_ok,t32147_ok,t32148_ok,t32149_ok,t32150_ok,t32151_ok]
  decide +kernel
def t16126 : CertTree := (.branch false t32140 [(1,t32141),(4,t32142),(5,t32143),(7,t32144),(8,t32145)])
theorem t16126_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,5,0,0,4,2] [] [] t16126 = true := by
  dsimp only [t16126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32140_ok,t32141_ok,t32142_ok,t32143_ok,t32144_ok,t32145_ok]
  decide +kernel
def t16125 : CertTree := (.dual 1 [(1,p 0x4c84206962108)] [])
theorem t16125_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,5,0,0,4,2] [] [] t16125 = true := by
  decide +kernel
def t16124 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t16124_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,0,0,4,2] [7] [] t16124 = true := by
  decide +kernel
def t7436 : CertTree := (.branch false t16124 [(1,t16125),(3,t16126),(4,t16127),(5,t16128),(7,t16129),(8,t16130)])
theorem t7436_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,5,0,0,4,2] [] [] t7436 = true := by
  dsimp only [t7436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16124_ok,t16125_ok,t16126_ok,t16127_ok,t16128_ok,t16129_ok,t16130_ok]
  decide +kernel
def t2893 : CertTree := (.advance 9 11 t7436)
theorem t2893_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,5,0,0,4,2] [] [] t2893 = true := by
  dsimp only [t2893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7436_ok]
  decide +kernel
end Pure12L85
