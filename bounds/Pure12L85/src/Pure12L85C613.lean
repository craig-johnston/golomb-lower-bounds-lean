import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211197 : CertTree := (.conflictDup 2 5 8 10)
theorem t211197_ok : checkTreeNode 12 85 19 [1,7,6,11,4,12,10,9,18,3,2] [] [] t211197 = true := by
  decide +kernel
def t211196 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211196_ok : checkTreeNode 12 85 19 [1,7,6,11,4,12,10,9,0,3,2] [18] [] t211196 = true := by
  decide +kernel
def t211080 : CertTree := (.branch false t211196 [(8,t211197)])
theorem t211080_ok : checkTreeNode 12 85 18 [1,7,6,11,4,12,10,9,0,3,2] [] [] t211080 = true := by
  dsimp only [t211080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211196_ok,t211197_ok]
  decide +kernel
def t210768 : CertTree := (.advance 2 4 t211080)
theorem t210768_ok : checkTreeNode 12 85 17 [1,7,6,11,4,12,10,9,0,3,2] [] [] t210768 = true := by
  dsimp only [t210768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211080_ok]
  decide +kernel
def t209840 : CertTree := (.advance 4 6 t210768)
theorem t209840_ok : checkTreeNode 12 85 16 [1,7,6,11,4,12,10,9,0,3,2] [] [] t209840 = true := by
  dsimp only [t209840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210768_ok]
  decide +kernel
def t206617 : CertTree := (.conflictDup 4 7 7 11)
theorem t206617_ok : checkTreeNode 12 85 15 [1,9,6,0,4,14,7,12,8,3,2] [] [] t206617 = true := by
  decide +kernel
def t206616 : CertTree := (.conflictDup 2 4 7 9)
theorem t206616_ok : checkTreeNode 12 85 15 [1,9,6,14,4,0,7,12,8,3,2] [] [] t206616 = true := by
  decide +kernel
def t206615 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206615_ok : checkTreeNode 12 85 15 [1,9,6,0,4,0,7,12,8,3,2] [14] [] t206615 = true := by
  decide +kernel
def t206614 : CertTree := (.advance 3 5 t209840)
theorem t206614_ok : checkTreeNode 12 85 15 [1,7,6,11,4,12,10,9,0,3,2] [] [] t206614 = true := by
  dsimp only [t206614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209840_ok]
  decide +kernel
def t197417 : CertTree := (.conflictDup 6 8 8 11)
theorem t197417_ok : checkTreeNode 12 85 14 [1,9,6,0,4,8,11,7,13,3,2] [] [] t197417 = true := by
  decide +kernel
def t197416 : CertTree := (.conflictDup 2 4 5 7)
theorem t197416_ok : checkTreeNode 12 85 14 [1,9,6,13,4,8,11,7,0,3,2] [] [] t197416 = true := by
  decide +kernel
def t197415 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197415_ok : checkTreeNode 12 85 14 [1,9,6,0,4,8,11,7,0,3,2] [13] [] t197415 = true := by
  decide +kernel
def t197414 : CertTree := (.branch false t206615 [(3,t206616),(5,t206617)])
theorem t197414_ok : checkTreeNode 12 85 14 [1,9,6,0,4,0,7,12,8,3,2] [] [] t197414 = true := by
  dsimp only [t197414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206615_ok,t206616_ok,t206617_ok]
  decide +kernel
def t197413 : CertTree := (.conflictDup 0 3 8 10)
theorem t197413_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,12,8,13,3,2] [] [] t197413 = true := by
  decide +kernel
def t197412 : CertTree := (.conflictDup 2 4 5 7)
theorem t197412_ok : checkTreeNode 12 85 14 [1,9,6,13,4,7,12,8,0,3,2] [] [] t197412 = true := by
  decide +kernel
def t197411 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197411_ok : checkTreeNode 12 85 14 [1,9,6,0,4,7,12,8,0,3,2] [13] [] t197411 = true := by
  decide +kernel
def t197410 : CertTree := (.conflictDup 4 7 7 9)
theorem t197410_ok : checkTreeNode 12 85 14 [1,8,6,0,4,7,12,10,13,3,2] [] [] t197410 = true := by
  decide +kernel
def t197409 : CertTree := (.conflictDup 2 4 5 7)
theorem t197409_ok : checkTreeNode 12 85 14 [1,8,6,13,4,7,12,10,0,3,2] [] [] t197409 = true := by
  decide +kernel
def t197408 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197408_ok : checkTreeNode 12 85 14 [1,8,6,0,4,7,12,10,0,3,2] [13] [] t197408 = true := by
  decide +kernel
def t197407 : CertTree := (.dual 10000 [(10000,p 0x2108)] [])
theorem t197407_ok : checkTreeNode 12 85 14 [1,8,6,0,4,7,10,12,13,3,2] [] [] t197407 = true := by
  decide +kernel
def t197406 : CertTree := (.conflictDup 3 5 5 7)
theorem t197406_ok : checkTreeNode 12 85 14 [1,8,6,13,4,7,10,12,0,3,2] [] [] t197406 = true := by
  decide +kernel
def t197405 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197405_ok : checkTreeNode 12 85 14 [1,8,6,0,4,7,10,12,0,3,2] [13] [] t197405 = true := by
  decide +kernel
def t197404 : CertTree := (.advance 0 3 t206614)
theorem t197404_ok : checkTreeNode 12 85 14 [1,7,6,11,4,12,10,9,0,3,2] [] [] t197404 = true := by
  dsimp only [t197404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206614_ok]
  decide +kernel
def t177680 : CertTree := (.branch false t197415 [(3,t197416),(8,t197417)])
theorem t177680_ok : checkTreeNode 12 85 13 [1,9,6,0,4,8,11,7,0,3,2] [] [] t177680 = true := by
  dsimp only [t177680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197415_ok,t197416_ok,t197417_ok]
  decide +kernel
def t177679 : CertTree := (.advance 8 11 t197414)
theorem t177679_ok : checkTreeNode 12 85 13 [1,9,6,0,4,0,7,12,8,3,2] [] [] t177679 = true := by
  dsimp only [t177679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197414_ok]
  decide +kernel
def t177678 : CertTree := (.conflictDup 0 3 4 6)
theorem t177678_ok : checkTreeNode 12 85 13 [1,9,6,0,4,12,7,0,8,3,2] [] [] t177678 = true := by
  decide +kernel
def t177677 : CertTree := (.conflictDup 0 3 3 5)
theorem t177677_ok : checkTreeNode 12 85 13 [1,9,6,12,4,0,7,0,8,3,2] [] [] t177677 = true := by
  decide +kernel
def t177676 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t177676_ok : checkTreeNode 12 85 13 [1,9,6,0,4,0,7,0,8,3,2] [12] [] t177676 = true := by
  decide +kernel
def t177675 : CertTree := (.conflictDup 1 3 8 10)
theorem t177675_ok : checkTreeNode 12 85 13 [1,9,6,0,4,7,0,8,12,3,2] [] [] t177675 = true := by
  decide +kernel
def t177674 : CertTree := (.branch false t197411 [(3,t197412),(8,t197413)])
theorem t177674_ok : checkTreeNode 12 85 13 [1,9,6,0,4,7,12,8,0,3,2] [] [] t177674 = true := by
  dsimp only [t177674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197411_ok,t197412_ok,t197413_ok]
  decide +kernel
def t177673 : CertTree := (.conflictDup 0 3 3 5)
theorem t177673_ok : checkTreeNode 12 85 13 [1,9,6,12,4,7,0,8,0,3,2] [] [] t177673 = true := by
  decide +kernel
def t177672 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t177672_ok : checkTreeNode 12 85 13 [1,9,6,0,4,7,0,8,0,3,2] [12] [] t177672 = true := by
  decide +kernel
def t177671 : CertTree := (.conflictDup 0 3 8 10)
theorem t177671_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,0,10,12,3,2] [] [] t177671 = true := by
  decide +kernel
def t177670 : CertTree := (.branch false t197408 [(3,t197409),(8,t197410)])
theorem t177670_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,12,10,0,3,2] [] [] t177670 = true := by
  dsimp only [t177670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197408_ok,t197409_ok,t197410_ok]
  decide +kernel
def t177669 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t177669_ok : checkTreeNode 12 85 13 [1,8,6,12,4,7,0,10,0,3,2] [] [] t177669 = true := by
  decide +kernel
def t177668 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t177668_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,0,10,0,3,2] [12] [] t177668 = true := by
  decide +kernel
def t177667 : CertTree := (.conflictDup 5 7 8 11)
theorem t177667_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,10,0,12,3,2] [] [] t177667 = true := by
  decide +kernel
def t177666 : CertTree := (.branch false t197405 [(3,t197406),(8,t197407)])
theorem t177666_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,10,12,0,3,2] [] [] t177666 = true := by
  dsimp only [t177666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197405_ok,t197406_ok,t197407_ok]
  decide +kernel
def t177665 : CertTree := (.dual 1 [(1,p 0x264210)] [])
theorem t177665_ok : checkTreeNode 12 85 13 [1,8,6,12,4,7,10,0,0,3,2] [] [] t177665 = true := by
  decide +kernel
def t177664 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t177664_ok : checkTreeNode 12 85 13 [1,8,6,0,4,7,10,0,0,3,2] [12] [] t177664 = true := by
  decide +kernel
def t177663 : CertTree := (.conflictDup 4 6 8 10)
theorem t177663_ok : checkTreeNode 12 85 13 [1,7,6,0,4,11,10,9,12,3,2] [] [] t177663 = true := by
  decide +kernel
def t177662 : CertTree := (.conflictDup 0 5 5 8)
theorem t177662_ok : checkTreeNode 12 85 13 [1,7,6,12,4,11,10,9,0,3,2] [] [] t177662 = true := by
  decide +kernel
def t177661 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177661_ok : checkTreeNode 12 85 13 [1,7,6,0,4,11,10,9,0,3,2] [12] [] t177661 = true := by
  decide +kernel
def t177660 : CertTree := (.conflictDup 2 4 8 11)
theorem t177660_ok : checkTreeNode 12 85 13 [1,7,6,11,4,0,10,9,12,3,2] [] [] t177660 = true := by
  decide +kernel
def t177659 : CertTree := (.advance 1 3 t197404)
theorem t177659_ok : checkTreeNode 12 85 13 [1,7,6,11,4,12,10,9,0,3,2] [] [] t177659 = true := by
  dsimp only [t177659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197404_ok]
  decide +kernel
def t177658 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177658_ok : checkTreeNode 12 85 13 [1,7,6,11,4,0,10,9,0,3,2] [12] [] t177658 = true := by
  decide +kernel
def t177657 : CertTree := (.conflictDup 4 6 8 10)
theorem t177657_ok : checkTreeNode 12 85 13 [1,7,6,0,4,11,9,10,12,3,2] [] [] t177657 = true := by
  decide +kernel
def t177656 : CertTree := (.conflictDup 0 5 5 8)
theorem t177656_ok : checkTreeNode 12 85 13 [1,7,6,12,4,11,9,10,0,3,2] [] [] t177656 = true := by
  decide +kernel
def t177655 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177655_ok : checkTreeNode 12 85 13 [1,7,6,0,4,11,9,10,0,3,2] [12] [] t177655 = true := by
  decide +kernel
def t177654 : CertTree := (.conflictDup 2 4 8 11)
theorem t177654_ok : checkTreeNode 12 85 13 [1,7,6,11,4,0,9,10,12,3,2] [] [] t177654 = true := by
  decide +kernel
def t177653 : CertTree := (.conflictDup 2 5 5 7)
theorem t177653_ok : checkTreeNode 12 85 13 [1,7,6,11,4,12,9,10,0,3,2] [] [] t177653 = true := by
  decide +kernel
def t177652 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177652_ok : checkTreeNode 12 85 13 [1,7,6,11,4,0,9,10,0,3,2] [12] [] t177652 = true := by
  decide +kernel
def t144858 : CertTree := (.conflictDup 4 7 7 10)
theorem t144858_ok : checkTreeNode 12 85 12 [1,0,6,0,4,9,8,11,7,3,2] [] [] t144858 = true := by
  decide +kernel
def t144857 : CertTree := (.conflictDup 2 4 5 7)
theorem t144857_ok : checkTreeNode 12 85 12 [1,0,6,11,4,9,8,0,7,3,2] [] [] t144857 = true := by
  decide +kernel
def t144856 : CertTree := (.conflictDup 0 2 8 11)
theorem t144856_ok : checkTreeNode 12 85 12 [1,11,6,0,4,9,8,0,7,3,2] [] [] t144856 = true := by
  decide +kernel
def t144855 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t144855_ok : checkTreeNode 12 85 12 [1,0,6,0,4,9,8,0,7,3,2] [11] [] t144855 = true := by
  decide +kernel
def t144854 : CertTree := (.conflictDup 2 5 6 8)
theorem t144854_ok : checkTreeNode 12 85 12 [1,0,6,9,4,0,8,11,7,3,2] [] [] t144854 = true := by
  decide +kernel
def t144853 : CertTree := (.conflictDup 2 5 5 7)
theorem t144853_ok : checkTreeNode 12 85 12 [1,0,6,9,4,11,8,0,7,3,2] [] [] t144853 = true := by
  decide +kernel
def t144852 : CertTree := (.conflictDup 0 2 8 11)
theorem t144852_ok : checkTreeNode 12 85 12 [1,11,6,9,4,0,8,0,7,3,2] [] [] t144852 = true := by
  decide +kernel
def t144851 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t144851_ok : checkTreeNode 12 85 12 [1,0,6,9,4,0,8,0,7,3,2] [11] [] t144851 = true := by
  decide +kernel
def t144850 : CertTree := (.conflictDup 0 3 8 11)
theorem t144850_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,0,7,11,3,2] [] [] t144850 = true := by
  decide +kernel
def t144849 : CertTree := (.advance 4 6 t177680)
theorem t144849_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,11,7,0,3,2] [] [] t144849 = true := by
  dsimp only [t144849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177680_ok]
  decide +kernel
def t144848 : CertTree := (.conflictDup 1 3 3 5)
theorem t144848_ok : checkTreeNode 12 85 12 [1,9,6,11,4,8,0,7,0,3,2] [] [] t144848 = true := by
  decide +kernel
def t144847 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t144847_ok : checkTreeNode 12 85 12 [1,9,6,0,4,8,0,7,0,3,2] [11] [] t144847 = true := by
  decide +kernel
def t144846 : CertTree := (.conflictDup 1 3 8 10)
theorem t144846_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,10,7,11,3,2] [] [] t144846 = true := by
  decide +kernel
def t144845 : CertTree := (.conflictDup 0 3 4 6)
theorem t144845_ok : checkTreeNode 12 85 12 [1,8,6,0,4,11,10,7,0,3,2] [] [] t144845 = true := by
  decide +kernel
def t144844 : CertTree := (.conflictDup 2 4 6 8)
theorem t144844_ok : checkTreeNode 12 85 12 [1,8,6,11,4,0,10,7,0,3,2] [] [] t144844 = true := by
  decide +kernel
def t144843 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t144843_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,10,7,0,3,2] [11] [] t144843 = true := by
  decide +kernel
def t144842 : CertTree := (.branch false t177676 [(3,t177677),(5,t177678),(7,t177679)])
theorem t144842_ok : checkTreeNode 12 85 12 [1,9,6,0,4,0,7,0,8,3,2] [] [] t144842 = true := by
  dsimp only [t144842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177676_ok,t177677_ok,t177678_ok,t177679_ok]
  decide +kernel
def t144841 : CertTree := (.conflictDup 1 3 8 10)
theorem t144841_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,7,10,11,3,2] [] [] t144841 = true := by
  decide +kernel
def t144840 : CertTree := (.conflictDup 0 3 4 6)
theorem t144840_ok : checkTreeNode 12 85 12 [1,8,6,0,4,11,7,10,0,3,2] [] [] t144840 = true := by
  decide +kernel
def t144839 : CertTree := (.conflictDup 2 4 6 8)
theorem t144839_ok : checkTreeNode 12 85 12 [1,8,6,11,4,0,7,10,0,3,2] [] [] t144839 = true := by
  decide +kernel
def t144838 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t144838_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,7,10,0,3,2] [11] [] t144838 = true := by
  decide +kernel
def t144837 : CertTree := (.branch false t177672 [(3,t177673),(6,t177674),(8,t177675)])
theorem t144837_ok : checkTreeNode 12 85 12 [1,9,6,0,4,7,0,8,0,3,2] [] [] t144837 = true := by
  dsimp only [t144837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177672_ok,t177673_ok,t177674_ok,t177675_ok]
  decide +kernel
def t144836 : CertTree := (.branch false t177668 [(3,t177669),(6,t177670),(8,t177671)])
theorem t144836_ok : checkTreeNode 12 85 12 [1,8,6,0,4,7,0,10,0,3,2] [] [] t144836 = true := by
  dsimp only [t144836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177668_ok,t177669_ok,t177670_ok,t177671_ok]
  decide +kernel
def t144835 : CertTree := (.branch false t177664 [(3,t177665),(7,t177666),(8,t177667)])
theorem t144835_ok : checkTreeNode 12 85 12 [1,8,6,0,4,7,10,0,0,3,2] [] [] t144835 = true := by
  dsimp only [t144835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177664_ok,t177665_ok,t177666_ok,t177667_ok]
  decide +kernel
def t144834 : CertTree := (.conflictDup 0 3 8 10)
theorem t144834_ok : checkTreeNode 12 85 12 [1,7,6,0,4,0,10,9,11,3,2] [] [] t144834 = true := by
  decide +kernel
def t144833 : CertTree := (.branch false t177661 [(3,t177662),(8,t177663)])
theorem t144833_ok : checkTreeNode 12 85 12 [1,7,6,0,4,11,10,9,0,3,2] [] [] t144833 = true := by
  dsimp only [t144833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177661_ok,t177662_ok,t177663_ok]
  decide +kernel
def t144832 : CertTree := (.branch false t177658 [(5,t177659),(8,t177660)])
theorem t144832_ok : checkTreeNode 12 85 12 [1,7,6,11,4,0,10,9,0,3,2] [] [] t144832 = true := by
  dsimp only [t144832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177658_ok,t177659_ok,t177660_ok]
  decide +kernel
def t144831 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t144831_ok : checkTreeNode 12 85 12 [1,7,6,0,4,0,10,9,0,3,2] [11] [] t144831 = true := by
  decide +kernel
def t144830 : CertTree := (.conflictDup 0 3 8 10)
theorem t144830_ok : checkTreeNode 12 85 12 [1,7,6,0,4,0,9,10,11,3,2] [] [] t144830 = true := by
  decide +kernel
def t144829 : CertTree := (.branch false t177655 [(3,t177656),(8,t177657)])
theorem t144829_ok : checkTreeNode 12 85 12 [1,7,6,0,4,11,9,10,0,3,2] [] [] t144829 = true := by
  dsimp only [t144829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177655_ok,t177656_ok,t177657_ok]
  decide +kernel
def t144828 : CertTree := (.branch false t177652 [(5,t177653),(8,t177654)])
theorem t144828_ok : checkTreeNode 12 85 12 [1,7,6,11,4,0,9,10,0,3,2] [] [] t144828 = true := by
  dsimp only [t144828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177652_ok,t177653_ok,t177654_ok]
  decide +kernel
def t144827 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t144827_ok : checkTreeNode 12 85 12 [1,7,6,0,4,0,9,10,0,3,2] [11] [] t144827 = true := by
  decide +kernel
def t105649 : CertTree := (.branch false t144855 [(1,t144856),(3,t144857),(7,t144858)])
theorem t105649_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,8,0,7,3,2] [] [] t105649 = true := by
  dsimp only [t105649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144855_ok,t144856_ok,t144857_ok,t144858_ok]
  decide +kernel
def t105648 : CertTree := (.branch false t144851 [(1,t144852),(5,t144853),(7,t144854)])
theorem t105648_ok : checkTreeNode 12 85 11 [1,0,6,9,4,0,8,0,7,3,2] [] [] t105648 = true := by
  dsimp only [t105648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144851_ok,t144852_ok,t144853_ok,t144854_ok]
  decide +kernel
def t105647 : CertTree := (.conflictDup 6 8 8 11)
theorem t105647_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,8,7,10,3,2] [] [] t105647 = true := by
  decide +kernel
def t105646 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t105646_ok : checkTreeNode 12 85 11 [1,0,6,10,4,9,8,7,0,3,2] [] [] t105646 = true := by
  decide +kernel
def t105645 : CertTree := (.conflictDup 0 3 5 7)
theorem t105645_ok : checkTreeNode 12 85 11 [1,10,6,0,4,9,8,7,0,3,2] [] [] t105645 = true := by
  decide +kernel
def t105644 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105644_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,8,7,0,3,2] [10] [] t105644 = true := by
  decide +kernel
def t105643 : CertTree := (.conflictDup 5 7 7 9)
theorem t105643_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,9,7,10,3,2] [] [] t105643 = true := by
  decide +kernel
def t105642 : CertTree := (.conflictDup 2 4 6 8)
theorem t105642_ok : checkTreeNode 12 85 11 [1,0,6,10,4,8,9,7,0,3,2] [] [] t105642 = true := by
  decide +kernel
def t105641 : CertTree := (.conflictDup 1 3 6 8)
theorem t105641_ok : checkTreeNode 12 85 11 [1,10,6,0,4,8,9,7,0,3,2] [] [] t105641 = true := by
  decide +kernel
def t105640 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105640_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,9,7,0,3,2] [10] [] t105640 = true := by
  decide +kernel
def t105639 : CertTree := (.branch false t144847 [(3,t144848),(6,t144849),(8,t144850)])
theorem t105639_ok : checkTreeNode 12 85 11 [1,9,6,0,4,8,0,7,0,3,2] [] [] t105639 = true := by
  dsimp only [t105639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144847_ok,t144848_ok,t144849_ok,t144850_ok]
  decide +kernel
def t105638 : CertTree := (.conflictDup 0 3 8 11)
theorem t105638_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,0,7,10,3,2] [] [] t105638 = true := by
  decide +kernel
def t105637 : CertTree := (.branch false t144843 [(3,t144844),(5,t144845),(8,t144846)])
theorem t105637_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,10,7,0,3,2] [] [] t105637 = true := by
  dsimp only [t105637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144843_ok,t144844_ok,t144845_ok,t144846_ok]
  decide +kernel
def t105636 : CertTree := (.conflictDup 1 3 4 6)
theorem t105636_ok : checkTreeNode 12 85 11 [1,8,6,0,4,10,0,7,0,3,2] [] [] t105636 = true := by
  decide +kernel
def t105635 : CertTree := (.conflictDup 1 3 3 5)
theorem t105635_ok : checkTreeNode 12 85 11 [1,8,6,10,4,0,0,7,0,3,2] [] [] t105635 = true := by
  decide +kernel
def t105634 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t105634_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,0,7,0,3,2] [10] [] t105634 = true := by
  decide +kernel
def t105633 : CertTree := (.advance 8 10 t144842)
theorem t105633_ok : checkTreeNode 12 85 11 [1,9,6,0,4,0,7,0,8,3,2] [] [] t105633 = true := by
  dsimp only [t105633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144842_ok]
  decide +kernel
def t105632 : CertTree := (.conflictDup 6 8 8 11)
theorem t105632_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,7,8,10,3,2] [] [] t105632 = true := by
  decide +kernel
def t105631 : CertTree := (.conflictDup 2 4 5 7)
theorem t105631_ok : checkTreeNode 12 85 11 [1,0,6,10,4,9,7,8,0,3,2] [] [] t105631 = true := by
  decide +kernel
def t105630 : CertTree := (.conflictDup 1 3 5 7)
theorem t105630_ok : checkTreeNode 12 85 11 [1,10,6,0,4,9,7,8,0,3,2] [] [] t105630 = true := by
  decide +kernel
def t105629 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105629_ok : checkTreeNode 12 85 11 [1,0,6,0,4,9,7,8,0,3,2] [10] [] t105629 = true := by
  decide +kernel
def t105628 : CertTree := (.conflictDup 5 7 8 11)
theorem t105628_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,7,9,10,3,2] [] [] t105628 = true := by
  decide +kernel
def t105627 : CertTree := (.conflictDup 2 4 6 8)
theorem t105627_ok : checkTreeNode 12 85 11 [1,0,6,10,4,8,7,9,0,3,2] [] [] t105627 = true := by
  decide +kernel
def t105626 : CertTree := (.conflictDup 1 3 6 8)
theorem t105626_ok : checkTreeNode 12 85 11 [1,10,6,0,4,8,7,9,0,3,2] [] [] t105626 = true := by
  decide +kernel
def t105625 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105625_ok : checkTreeNode 12 85 11 [1,0,6,0,4,8,7,9,0,3,2] [10] [] t105625 = true := by
  decide +kernel
def t105624 : CertTree := (.conflictDup 0 3 8 11)
theorem t105624_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,7,0,10,3,2] [] [] t105624 = true := by
  decide +kernel
def t105623 : CertTree := (.branch false t144838 [(3,t144839),(5,t144840),(8,t144841)])
theorem t105623_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,7,10,0,3,2] [] [] t105623 = true := by
  dsimp only [t105623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144838_ok,t144839_ok,t144840_ok,t144841_ok]
  decide +kernel
def t105622 : CertTree := (.conflictDup 1 3 4 6)
theorem t105622_ok : checkTreeNode 12 85 11 [1,8,6,0,4,10,7,0,0,3,2] [] [] t105622 = true := by
  decide +kernel
def t105621 : CertTree := (.conflictDup 1 3 3 5)
theorem t105621_ok : checkTreeNode 12 85 11 [1,8,6,10,4,0,7,0,0,3,2] [] [] t105621 = true := by
  decide +kernel
def t105620 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t105620_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,7,0,0,3,2] [10] [] t105620 = true := by
  decide +kernel
def t105619 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t105619_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,9,8,10,3,2] [] [] t105619 = true := by
  decide +kernel
def t105618 : CertTree := (.conflictDup 2 4 5 7)
theorem t105618_ok : checkTreeNode 12 85 11 [1,0,6,10,4,7,9,8,0,3,2] [] [] t105618 = true := by
  decide +kernel
def t105617 : CertTree := (.conflictDup 0 3 6 8)
theorem t105617_ok : checkTreeNode 12 85 11 [1,10,6,0,4,7,9,8,0,3,2] [] [] t105617 = true := by
  decide +kernel
def t105616 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105616_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,9,8,0,3,2] [10] [] t105616 = true := by
  decide +kernel
def t105615 : CertTree := (.advance 4 6 t144837)
theorem t105615_ok : checkTreeNode 12 85 11 [1,9,6,0,4,7,0,8,0,3,2] [] [] t105615 = true := by
  dsimp only [t105615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144837_ok]
  decide +kernel
def t105614 : CertTree := (.conflictDup 4 7 7 9)
theorem t105614_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,8,10,9,3,2] [] [] t105614 = true := by
  decide +kernel
def t105613 : CertTree := (.conflictDup 3 5 8 11)
theorem t105613_ok : checkTreeNode 12 85 11 [1,0,6,10,4,7,8,0,9,3,2] [] [] t105613 = true := by
  decide +kernel
def t105612 : CertTree := (.conflictDup 0 2 4 6)
theorem t105612_ok : checkTreeNode 12 85 11 [1,10,6,0,4,7,8,0,9,3,2] [] [] t105612 = true := by
  decide +kernel
def t105611 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t105611_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,8,0,9,3,2] [10] [] t105611 = true := by
  decide +kernel
def t105610 : CertTree := (.conflictDup 5 7 8 11)
theorem t105610_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,8,9,10,3,2] [] [] t105610 = true := by
  decide +kernel
def t105609 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t105609_ok : checkTreeNode 12 85 11 [1,0,6,10,4,7,8,9,0,3,2] [] [] t105609 = true := by
  decide +kernel
def t105608 : CertTree := (.conflictDup 0 3 6 8)
theorem t105608_ok : checkTreeNode 12 85 11 [1,10,6,0,4,7,8,9,0,3,2] [] [] t105608 = true := by
  decide +kernel
def t105607 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105607_ok : checkTreeNode 12 85 11 [1,0,6,0,4,7,8,9,0,3,2] [10] [] t105607 = true := by
  decide +kernel
def t105606 : CertTree := (.conflictDup 0 3 8 11)
theorem t105606_ok : checkTreeNode 12 85 11 [1,8,6,0,4,7,0,0,10,3,2] [] [] t105606 = true := by
  decide +kernel
def t105605 : CertTree := (.advance 4 6 t144836)
theorem t105605_ok : checkTreeNode 12 85 11 [1,8,6,0,4,7,0,10,0,3,2] [] [] t105605 = true := by
  dsimp only [t105605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144836_ok]
  decide +kernel
def t105604 : CertTree := (.advance 4 6 t144835)
theorem t105604_ok : checkTreeNode 12 85 11 [1,8,6,0,4,7,10,0,0,3,2] [] [] t105604 = true := by
  dsimp only [t105604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144835_ok]
  decide +kernel
def t105603 : CertTree := (.conflictDup 1 3 3 5)
theorem t105603_ok : checkTreeNode 12 85 11 [1,8,6,10,4,7,0,0,0,3,2] [] [] t105603 = true := by
  decide +kernel
def t105602 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t105602_ok : checkTreeNode 12 85 11 [1,8,6,0,4,7,0,0,0,3,2] [10] [] t105602 = true := by
  decide +kernel
def t105601 : CertTree := (.conflictDup 1 3 8 10)
theorem t105601_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,0,9,10,3,2] [] [] t105601 = true := by
  decide +kernel
def t105600 : CertTree := (.branch false t144831 [(3,t144832),(5,t144833),(8,t144834)])
theorem t105600_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,10,9,0,3,2] [] [] t105600 = true := by
  dsimp only [t105600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144831_ok,t144832_ok,t144833_ok,t144834_ok]
  decide +kernel
def t105599 : CertTree := (.conflictDup 0 3 4 6)
theorem t105599_ok : checkTreeNode 12 85 11 [1,7,6,0,4,10,0,9,0,3,2] [] [] t105599 = true := by
  decide +kernel
def t105598 : CertTree := (.conflictDup 0 3 3 5)
theorem t105598_ok : checkTreeNode 12 85 11 [1,7,6,10,4,0,0,9,0,3,2] [] [] t105598 = true := by
  decide +kernel
def t105597 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t105597_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,0,9,0,3,2] [10] [] t105597 = true := by
  decide +kernel
def t105596 : CertTree := (.conflictDup 1 3 8 10)
theorem t105596_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,9,0,10,3,2] [] [] t105596 = true := by
  decide +kernel
def t105595 : CertTree := (.branch false t144827 [(3,t144828),(5,t144829),(8,t144830)])
theorem t105595_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,9,10,0,3,2] [] [] t105595 = true := by
  dsimp only [t105595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144827_ok,t144828_ok,t144829_ok,t144830_ok]
  decide +kernel
def t105594 : CertTree := (.conflictDup 0 3 4 6)
theorem t105594_ok : checkTreeNode 12 85 11 [1,7,6,0,4,10,9,0,0,3,2] [] [] t105594 = true := by
  decide +kernel
def t105593 : CertTree := (.conflictDup 0 3 3 5)
theorem t105593_ok : checkTreeNode 12 85 11 [1,7,6,10,4,0,9,0,0,3,2] [] [] t105593 = true := by
  decide +kernel
def t105592 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t105592_ok : checkTreeNode 12 85 11 [1,7,6,0,4,0,9,0,0,3,2] [10] [] t105592 = true := by
  decide +kernel
def t67738 : CertTree := (.dual 10002 [(217,p 0x890628d1483122082),(870,p 0x88e628d1483122082),(217,p 0x88e628d14830e1882),(653,p 0x1e318a14840e1882)] [])
theorem t67738_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,8,9,7,3,2] [] [] t67738 = true := by
  decide +kernel
def t67737 : CertTree := (.advance 8 10 t105649)
theorem t67737_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,8,0,7,3,2] [] [] t67737 = true := by
  dsimp only [t67737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105649_ok]
  decide +kernel
def t67736 : CertTree := (.advance 8 10 t105648)
theorem t67736_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,8,0,7,3,2] [] [] t67736 = true := by
  dsimp only [t67736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105648_ok]
  decide +kernel
def t67735 : CertTree := (.conflictDup 0 2 8 10)
theorem t67735_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,8,0,7,3,2] [] [] t67735 = true := by
  decide +kernel
def t67734 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t67734_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,8,0,7,3,2] [9] [] t67734 = true := by
  decide +kernel
def t67733 : CertTree := (.dual 10002 [(217,p 0x890628d1483122082),(870,p 0x88e628d1483122082),(217,p 0x88e628d14830e1882),(653,p 0x1e318a14840e1882)] [])
theorem t67733_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,8,7,9,3,2] [] [] t67733 = true := by
  decide +kernel
def t67732 : CertTree := (.branch false t105644 [(1,t105645),(3,t105646),(8,t105647)])
theorem t67732_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,8,7,0,3,2] [] [] t67732 = true := by
  dsimp only [t67732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105644_ok,t105645_ok,t105646_ok,t105647_ok]
  decide +kernel
def t67731 : CertTree := (.conflictDup 2 4 6 8)
theorem t67731_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,8,7,0,3,2] [] [] t67731 = true := by
  decide +kernel
def t67730 : CertTree := (.conflictDup 1 3 6 8)
theorem t67730_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,8,7,0,3,2] [] [] t67730 = true := by
  decide +kernel
def t67729 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67729_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,8,7,0,3,2] [9] [] t67729 = true := by
  decide +kernel
def t67728 : CertTree := (.conflictDup 4 6 8 10)
theorem t67728_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,0,7,9,3,2] [] [] t67728 = true := by
  decide +kernel
def t67727 : CertTree := (.branch false t105640 [(1,t105641),(3,t105642),(8,t105643)])
theorem t67727_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,9,7,0,3,2] [] [] t67727 = true := by
  dsimp only [t67727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105640_ok,t105641_ok,t105642_ok,t105643_ok]
  decide +kernel
def t67726 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67726_ok : checkTreeNode 12 85 10 [1,0,6,9,4,8,0,7,0,3,2] [] [] t67726 = true := by
  decide +kernel
def t67725 : CertTree := (.advance 0 2 t105639)
theorem t67725_ok : checkTreeNode 12 85 10 [1,9,6,0,4,8,0,7,0,3,2] [] [] t67725 = true := by
  dsimp only [t67725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105639_ok]
  decide +kernel
def t67724 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67724_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,0,7,0,3,2] [9] [] t67724 = true := by
  decide +kernel
def t67723 : CertTree := (.branch false t105634 [(3,t105635),(5,t105636),(6,t105637),(8,t105638)])
theorem t67723_ok : checkTreeNode 12 85 10 [1,8,6,0,4,0,0,7,0,3,2] [] [] t67723 = true := by
  dsimp only [t67723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105634_ok,t105635_ok,t105636_ok,t105637_ok,t105638_ok]
  decide +kernel
def t67722 : CertTree := (.dual 10002 [(217,p 0x890628d1483122082),(870,p 0x88e628d1483122082),(217,p 0x88e628d14830e1882),(653,p 0x1e318a14840e1882)] [])
theorem t67722_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,7,9,8,3,2] [] [] t67722 = true := by
  decide +kernel
def t67721 : CertTree := (.conflictDup 4 6 8 11)
theorem t67721_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,7,0,8,3,2] [] [] t67721 = true := by
  decide +kernel
def t67720 : CertTree := (.conflictDup 3 5 8 11)
theorem t67720_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,7,0,8,3,2] [] [] t67720 = true := by
  decide +kernel
def t67719 : CertTree := (.advance 0 2 t105633)
theorem t67719_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,7,0,8,3,2] [] [] t67719 = true := by
  dsimp only [t67719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105633_ok]
  decide +kernel
def t67718 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t67718_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,7,0,8,3,2] [9] [] t67718 = true := by
  decide +kernel
def t67717 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t67717_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,7,8,9,3,2] [] [] t67717 = true := by
  decide +kernel
def t67716 : CertTree := (.branch false t105629 [(1,t105630),(3,t105631),(8,t105632)])
theorem t67716_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,7,8,0,3,2] [] [] t67716 = true := by
  dsimp only [t67716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105629_ok,t105630_ok,t105631_ok,t105632_ok]
  decide +kernel
def t67715 : CertTree := (.conflictDup 2 4 6 8)
theorem t67715_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,7,8,0,3,2] [] [] t67715 = true := by
  decide +kernel
def t67714 : CertTree := (.conflictDup 1 3 6 8)
theorem t67714_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,7,8,0,3,2] [] [] t67714 = true := by
  decide +kernel
def t67713 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67713_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,7,8,0,3,2] [9] [] t67713 = true := by
  decide +kernel
def t67712 : CertTree := (.conflictDup 4 6 8 10)
theorem t67712_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,7,0,9,3,2] [] [] t67712 = true := by
  decide +kernel
def t67711 : CertTree := (.branch false t105625 [(1,t105626),(3,t105627),(8,t105628)])
theorem t67711_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,7,9,0,3,2] [] [] t67711 = true := by
  dsimp only [t67711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105625_ok,t105626_ok,t105627_ok,t105628_ok]
  decide +kernel
def t67710 : CertTree := (.conflictDup 2 4 5 7)
theorem t67710_ok : checkTreeNode 12 85 10 [1,0,6,9,4,8,7,0,0,3,2] [] [] t67710 = true := by
  decide +kernel
def t67709 : CertTree := (.conflictDup 1 3 5 7)
theorem t67709_ok : checkTreeNode 12 85 10 [1,9,6,0,4,8,7,0,0,3,2] [] [] t67709 = true := by
  decide +kernel
def t67708 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67708_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,7,0,0,3,2] [9] [] t67708 = true := by
  decide +kernel
def t67707 : CertTree := (.branch false t105620 [(3,t105621),(5,t105622),(7,t105623),(8,t105624)])
theorem t67707_ok : checkTreeNode 12 85 10 [1,8,6,0,4,0,7,0,0,3,2] [] [] t67707 = true := by
  dsimp only [t67707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105620_ok,t105621_ok,t105622_ok,t105623_ok,t105624_ok]
  decide +kernel
def t67706 : CertTree := (.dual 8 [(1,p 0x111ce60e728d14830e1882),(1,p 0x111ce60e728b10830e1882)] [])
theorem t67706_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,0,8,9,3,2] [] [] t67706 = true := by
  decide +kernel
def t67705 : CertTree := (.branch false t105616 [(1,t105617),(3,t105618),(8,t105619)])
theorem t67705_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,9,8,0,3,2] [] [] t67705 = true := by
  dsimp only [t67705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105616_ok,t105617_ok,t105618_ok,t105619_ok]
  decide +kernel
def t67704 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67704_ok : checkTreeNode 12 85 10 [1,0,6,9,4,7,0,8,0,3,2] [] [] t67704 = true := by
  decide +kernel
def t67703 : CertTree := (.advance 0 2 t105615)
theorem t67703_ok : checkTreeNode 12 85 10 [1,9,6,0,4,7,0,8,0,3,2] [] [] t67703 = true := by
  dsimp only [t67703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105615_ok]
  decide +kernel
def t67702 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67702_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,0,8,0,3,2] [9] [] t67702 = true := by
  decide +kernel
def t67701 : CertTree := (.branch false t105611 [(1,t105612),(3,t105613),(7,t105614)])
theorem t67701_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,8,0,9,3,2] [] [] t67701 = true := by
  dsimp only [t67701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105611_ok,t105612_ok,t105613_ok,t105614_ok]
  decide +kernel
def t67700 : CertTree := (.branch false t105607 [(1,t105608),(3,t105609),(8,t105610)])
theorem t67700_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,8,9,0,3,2] [] [] t67700 = true := by
  dsimp only [t67700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105607_ok,t105608_ok,t105609_ok,t105610_ok]
  decide +kernel
def t67699 : CertTree := (.conflictDup 2 4 5 7)
theorem t67699_ok : checkTreeNode 12 85 10 [1,0,6,9,4,7,8,0,0,3,2] [] [] t67699 = true := by
  decide +kernel
def t67698 : CertTree := (.conflictDup 1 3 5 7)
theorem t67698_ok : checkTreeNode 12 85 10 [1,9,6,0,4,7,8,0,0,3,2] [] [] t67698 = true := by
  decide +kernel
def t67697 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67697_ok : checkTreeNode 12 85 10 [1,0,6,0,4,7,8,0,0,3,2] [9] [] t67697 = true := by
  decide +kernel
def t67696 : CertTree := (.branch false t105602 [(3,t105603),(6,t105604),(7,t105605),(8,t105606)])
theorem t67696_ok : checkTreeNode 12 85 10 [1,8,6,0,4,7,0,0,0,3,2] [] [] t67696 = true := by
  dsimp only [t67696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105602_ok,t105603_ok,t105604_ok,t105605_ok,t105606_ok]
  decide +kernel
def t67695 : CertTree := (.conflictDup 0 3 8 11)
theorem t67695_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,0,0,9,3,2] [] [] t67695 = true := by
  decide +kernel
def t67694 : CertTree := (.branch false t105597 [(3,t105598),(5,t105599),(6,t105600),(8,t105601)])
theorem t67694_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,0,9,0,3,2] [] [] t67694 = true := by
  dsimp only [t67694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105597_ok,t105598_ok,t105599_ok,t105600_ok,t105601_ok]
  decide +kernel
def t67693 : CertTree := (.branch false t105592 [(3,t105593),(5,t105594),(7,t105595),(8,t105596)])
theorem t67693_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,9,0,0,3,2] [] [] t67693 = true := by
  dsimp only [t67693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105592_ok,t105593_ok,t105594_ok,t105595_ok,t105596_ok]
  decide +kernel
def t67692 : CertTree := (.conflictDup 1 3 4 6)
theorem t67692_ok : checkTreeNode 12 85 10 [1,7,6,0,4,9,0,0,0,3,2] [] [] t67692 = true := by
  decide +kernel
def t67691 : CertTree := (.conflictDup 1 3 3 5)
theorem t67691_ok : checkTreeNode 12 85 10 [1,7,6,9,4,0,0,0,0,3,2] [] [] t67691 = true := by
  decide +kernel
def t67690 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t67690_ok : checkTreeNode 12 85 10 [1,7,6,0,4,0,0,0,0,3,2] [9] [] t67690 = true := by
  decide +kernel
def t36419 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36419_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,8,7,3,2] [] [] t36419 = true := by
  decide +kernel
def t36418 : CertTree := (.branch false t67734 [(1,t67735),(3,t67736),(5,t67737),(7,t67738)])
theorem t36418_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,8,0,7,3,2] [] [] t36418 = true := by
  dsimp only [t36418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67734_ok,t67735_ok,t67736_ok,t67737_ok,t67738_ok]
  decide +kernel
def t36417 : CertTree := (.conflictDup 4 6 8 11)
theorem t36417_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,0,0,7,3,2] [] [] t36417 = true := by
  decide +kernel
def t36416 : CertTree := (.conflictDup 3 5 8 11)
theorem t36416_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,0,0,7,3,2] [] [] t36416 = true := by
  decide +kernel
def t36415 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t36415_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,0,0,7,3,2] [] [] t36415 = true := by
  decide +kernel
def t36414 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t36414_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,0,7,3,2] [8] [] t36414 = true := by
  decide +kernel
def t36413 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36413_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,7,8,3,2] [] [] t36413 = true := by
  decide +kernel
def t36412 : CertTree := (.branch false t67729 [(1,t67730),(3,t67731),(5,t67732),(8,t67733)])
theorem t36412_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,8,7,0,3,2] [] [] t36412 = true := by
  dsimp only [t36412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67729_ok,t67730_ok,t67731_ok,t67732_ok,t67733_ok]
  decide +kernel
def t36411 : CertTree := (.branch false t67724 [(1,t67725),(3,t67726),(6,t67727),(8,t67728)])
theorem t36411_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,0,7,0,3,2] [] [] t36411 = true := by
  dsimp only [t36411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67724_ok,t67725_ok,t67726_ok,t67727_ok,t67728_ok]
  decide +kernel
def t36410 : CertTree := (.dual 10001 [(313,p 0xb969417448314398818c3162882),(312,p 0xb969417447314398818c3162882),(312,p 0xb969415447314398818c3162882),(1,p 0xb969411447314398818c3162882),(312,p 0xb969411447314318818c3162882)] [])
theorem t36410_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,0,7,0,3,2] [] [] t36410 = true := by
  decide +kernel
def t36409 : CertTree := (.advance 0 2 t67723)
theorem t36409_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,0,7,0,3,2] [] [] t36409 = true := by
  dsimp only [t36409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67723_ok]
  decide +kernel
def t36408 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36408_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,0,7,0,3,2] [8] [] t36408 = true := by
  decide +kernel
def t36407 : CertTree := (.branch false t67718 [(1,t67719),(3,t67720),(5,t67721),(7,t67722)])
theorem t36407_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,7,0,8,3,2] [] [] t36407 = true := by
  dsimp only [t36407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67718_ok,t67719_ok,t67720_ok,t67721_ok,t67722_ok]
  decide +kernel
def t36406 : CertTree := (.branch false t67713 [(1,t67714),(3,t67715),(5,t67716),(8,t67717)])
theorem t36406_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,7,8,0,3,2] [] [] t36406 = true := by
  dsimp only [t36406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67713_ok,t67714_ok,t67715_ok,t67716_ok,t67717_ok]
  decide +kernel
def t36405 : CertTree := (.branch false t67708 [(1,t67709),(3,t67710),(7,t67711),(8,t67712)])
theorem t36405_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,7,0,0,3,2] [] [] t36405 = true := by
  dsimp only [t36405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67708_ok,t67709_ok,t67710_ok,t67711_ok,t67712_ok]
  decide +kernel
def t36404 : CertTree := (.dual 16 [(1,p 0xbae5a0e447314398818c3162882),(1,p 0xbae4a0e447314398818c3162882)] [])
theorem t36404_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,7,0,0,3,2] [] [] t36404 = true := by
  decide +kernel
def t36403 : CertTree := (.advance 0 2 t67707)
theorem t36403_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,7,0,0,3,2] [] [] t36403 = true := by
  dsimp only [t36403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67707_ok]
  decide +kernel
def t36402 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36402_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,7,0,0,3,2] [8] [] t36402 = true := by
  decide +kernel
def t36401 : CertTree := (.conflictDup 4 6 8 10)
theorem t36401_ok : checkTreeNode 12 85 9 [1,0,6,0,4,7,0,0,8,3,2] [] [] t36401 = true := by
  decide +kernel
def t36400 : CertTree := (.branch false t67702 [(1,t67703),(3,t67704),(6,t67705),(8,t67706)])
theorem t36400_ok : checkTreeNode 12 85 9 [1,0,6,0,4,7,0,8,0,3,2] [] [] t36400 = true := by
  dsimp only [t36400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67702_ok,t67703_ok,t67704_ok,t67705_ok,t67706_ok]
  decide +kernel
def t36399 : CertTree := (.branch false t67697 [(1,t67698),(3,t67699),(7,t67700),(8,t67701)])
theorem t36399_ok : checkTreeNode 12 85 9 [1,0,6,0,4,7,8,0,0,3,2] [] [] t36399 = true := by
  dsimp only [t36399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67697_ok,t67698_ok,t67699_ok,t67700_ok,t67701_ok]
  decide +kernel
def t36398 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36398_ok : checkTreeNode 12 85 9 [1,0,6,8,4,7,0,0,0,3,2] [] [] t36398 = true := by
  decide +kernel
def t36397 : CertTree := (.advance 0 2 t67696)
theorem t36397_ok : checkTreeNode 12 85 9 [1,8,6,0,4,7,0,0,0,3,2] [] [] t36397 = true := by
  dsimp only [t36397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67696_ok]
  decide +kernel
def t36396 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t36396_ok : checkTreeNode 12 85 9 [1,0,6,0,4,7,0,0,0,3,2] [8] [] t36396 = true := by
  decide +kernel
def t36395 : CertTree := (.branch false t67690 [(3,t67691),(5,t67692),(6,t67693),(7,t67694),(8,t67695)])
theorem t36395_ok : checkTreeNode 12 85 9 [1,7,6,0,4,0,0,0,0,3,2] [] [] t36395 = true := by
  dsimp only [t36395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67690_ok,t67691_ok,t67692_ok,t67693_ok,t67694_ok,t67695_ok]
  decide +kernel
def t18458 : CertTree := (.branch false t36414 [(1,t36415),(3,t36416),(5,t36417),(6,t36418),(7,t36419)])
theorem t18458_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,0,7,3,2] [] [] t18458 = true := by
  dsimp only [t18458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36414_ok,t36415_ok,t36416_ok,t36417_ok,t36418_ok,t36419_ok]
  decide +kernel
def t18457 : CertTree := (.branch false t36408 [(1,t36409),(3,t36410),(5,t36411),(6,t36412),(8,t36413)])
theorem t18457_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,7,0,3,2] [] [] t18457 = true := by
  dsimp only [t18457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36408_ok,t36409_ok,t36410_ok,t36411_ok,t36412_ok,t36413_ok]
  decide +kernel
def t18456 : CertTree := (.branch false t36402 [(1,t36403),(3,t36404),(5,t36405),(7,t36406),(8,t36407)])
theorem t18456_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,7,0,0,3,2] [] [] t18456 = true := by
  dsimp only [t18456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36402_ok,t36403_ok,t36404_ok,t36405_ok,t36406_ok,t36407_ok]
  decide +kernel
def t18455 : CertTree := (.branch false t36396 [(1,t36397),(3,t36398),(6,t36399),(7,t36400),(8,t36401)])
theorem t18455_ok : checkTreeNode 12 85 8 [1,0,6,0,4,7,0,0,0,3,2] [] [] t18455 = true := by
  dsimp only [t18455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36396_ok,t36397_ok,t36398_ok,t36399_ok,t36400_ok,t36401_ok]
  decide +kernel
def t18454 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t18454_ok : checkTreeNode 12 85 8 [1,0,6,7,4,0,0,0,0,3,2] [] [] t18454 = true := by
  decide +kernel
def t18453 : CertTree := (.advance 0 2 t36395)
theorem t18453_ok : checkTreeNode 12 85 8 [1,7,6,0,4,0,0,0,0,3,2] [] [] t18453 = true := by
  dsimp only [t18453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36395_ok]
  decide +kernel
def t18452 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t18452_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,0,0,0,3,2] [7] [] t18452 = true := by
  decide +kernel
def t8622 : CertTree := (.branch false t18452 [(1,t18453),(3,t18454),(5,t18455),(6,t18456),(7,t18457),(8,t18458)])
theorem t8622_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,0,0,0,3,2] [] [] t8622 = true := by
  dsimp only [t8622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18452_ok,t18453_ok,t18454_ok,t18455_ok,t18456_ok,t18457_ok,t18458_ok]
  decide +kernel
end Pure12L85
