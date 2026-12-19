import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211113 : CertTree := (.conflictDup 2 4 8 10)
theorem t211113_ok : checkTreeNode 12 85 18 [3,9,1,17,5,11,8,7,14,4,2] [] [] t211113 = true := by
  decide +kernel
def t211112 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211112_ok : checkTreeNode 12 85 18 [3,9,1,0,5,11,8,7,14,4,2] [17] [] t211112 = true := by
  decide +kernel
def t210882 : CertTree := (.branch false t211112 [(3,t211113)])
theorem t210882_ok : checkTreeNode 12 85 17 [3,9,1,0,5,11,8,7,14,4,2] [] [] t210882 = true := by
  dsimp only [t210882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211112_ok,t211113_ok]
  decide +kernel
def t210881 : CertTree := (.conflictDup 4 7 8 10)
theorem t210881_ok : checkTreeNode 12 85 17 [3,10,1,0,5,7,8,9,16,4,2] [] [] t210881 = true := by
  decide +kernel
def t210880 : CertTree := (.conflictDup 2 4 6 8)
theorem t210880_ok : checkTreeNode 12 85 17 [3,10,1,16,5,7,8,9,0,4,2] [] [] t210880 = true := by
  decide +kernel
def t210879 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210879_ok : checkTreeNode 12 85 17 [3,10,1,0,5,7,8,9,0,4,2] [16] [] t210879 = true := by
  decide +kernel
def t210140 : CertTree := (.advance 4 6 t210882)
theorem t210140_ok : checkTreeNode 12 85 16 [3,9,1,0,5,11,8,7,14,4,2] [] [] t210140 = true := by
  dsimp only [t210140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210882_ok]
  decide +kernel
def t210139 : CertTree := (.conflictDup 4 7 8 11)
theorem t210139_ok : checkTreeNode 12 85 16 [3,10,1,0,5,7,9,8,15,4,2] [] [] t210139 = true := by
  decide +kernel
def t210138 : CertTree := (.conflictDup 2 4 5 7)
theorem t210138_ok : checkTreeNode 12 85 16 [3,10,1,15,5,7,9,8,0,4,2] [] [] t210138 = true := by
  decide +kernel
def t210137 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210137_ok : checkTreeNode 12 85 16 [3,10,1,0,5,7,9,8,0,4,2] [15] [] t210137 = true := by
  decide +kernel
def t210136 : CertTree := (.branch false t210879 [(3,t210880),(8,t210881)])
theorem t210136_ok : checkTreeNode 12 85 16 [3,10,1,0,5,7,8,9,0,4,2] [] [] t210136 = true := by
  dsimp only [t210136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210879_ok,t210880_ok,t210881_ok]
  decide +kernel
def t210123 : CertTree := (.conflictDup 6 8 8 11)
theorem t210123_ok : checkTreeNode 12 85 16 [2,9,1,0,8,6,15,5,13,4,3] [] [] t210123 = true := by
  decide +kernel
def t210122 : CertTree := (.conflictDup 1 4 7 11)
theorem t210122_ok : checkTreeNode 12 85 16 [2,9,1,15,8,6,0,5,13,4,3] [] [] t210122 = true := by
  decide +kernel
def t210121 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210121_ok : checkTreeNode 12 85 16 [2,9,1,0,8,6,0,5,13,4,3] [15] [] t210121 = true := by
  decide +kernel
def t210120 : CertTree := (.conflictDup 5 7 8 10)
theorem t210120_ok : checkTreeNode 12 85 16 [2,9,1,0,8,6,13,5,15,4,3] [] [] t210120 = true := by
  decide +kernel
def t210119 : CertTree := (.conflictDup 2 5 5 8)
theorem t210119_ok : checkTreeNode 12 85 16 [2,9,1,15,8,6,13,5,0,4,3] [] [] t210119 = true := by
  decide +kernel
def t210118 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210118_ok : checkTreeNode 12 85 16 [2,9,1,0,8,6,13,5,0,4,3] [15] [] t210118 = true := by
  decide +kernel
def t210117 : CertTree := (.conflictDup 6 8 8 11)
theorem t210117_ok : checkTreeNode 12 85 16 [2,9,1,0,6,8,15,5,13,4,3] [] [] t210117 = true := by
  decide +kernel
def t210116 : CertTree := (.conflictDup 1 4 7 11)
theorem t210116_ok : checkTreeNode 12 85 16 [2,9,1,15,6,8,0,5,13,4,3] [] [] t210116 = true := by
  decide +kernel
def t210115 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210115_ok : checkTreeNode 12 85 16 [2,9,1,0,6,8,0,5,13,4,3] [15] [] t210115 = true := by
  decide +kernel
def t210114 : CertTree := (.conflictDup 4 7 7 11)
theorem t210114_ok : checkTreeNode 12 85 16 [2,9,1,0,6,8,13,5,15,4,3] [] [] t210114 = true := by
  decide +kernel
def t210113 : CertTree := (.conflictDup 3 5 5 7)
theorem t210113_ok : checkTreeNode 12 85 16 [2,9,1,15,6,8,13,5,0,4,3] [] [] t210113 = true := by
  decide +kernel
def t210112 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210112_ok : checkTreeNode 12 85 16 [2,9,1,0,6,8,13,5,0,4,3] [15] [] t210112 = true := by
  decide +kernel
def t207723 : CertTree := (.advance 6 8 t210140)
theorem t207723_ok : checkTreeNode 12 85 15 [3,9,1,0,5,11,8,7,14,4,2] [] [] t207723 = true := by
  dsimp only [t207723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210140_ok]
  decide +kernel
def t207722 : CertTree := (.conflictDup 2 4 6 8)
theorem t207722_ok : checkTreeNode 12 85 15 [3,9,1,14,5,11,8,7,0,4,2] [] [] t207722 = true := by
  decide +kernel
def t207721 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207721_ok : checkTreeNode 12 85 15 [3,9,1,0,5,11,8,7,0,4,2] [14] [] t207721 = true := by
  decide +kernel
def t207720 : CertTree := (.conflictDup 4 6 8 10)
theorem t207720_ok : checkTreeNode 12 85 15 [3,8,1,0,5,13,10,7,14,4,2] [] [] t207720 = true := by
  decide +kernel
def t207719 : CertTree := (.conflictDup 1 4 5 7)
theorem t207719_ok : checkTreeNode 12 85 15 [3,8,1,14,5,13,10,7,0,4,2] [] [] t207719 = true := by
  decide +kernel
def t207718 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207718_ok : checkTreeNode 12 85 15 [3,8,1,0,5,13,10,7,0,4,2] [14] [] t207718 = true := by
  decide +kernel
def t207717 : CertTree := (.conflictDup 6 8 8 11)
theorem t207717_ok : checkTreeNode 12 85 15 [3,8,1,0,5,10,13,7,14,4,2] [] [] t207717 = true := by
  decide +kernel
def t207716 : CertTree := (.conflictDup 2 5 6 8)
theorem t207716_ok : checkTreeNode 12 85 15 [3,8,1,14,5,10,13,7,0,4,2] [] [] t207716 = true := by
  decide +kernel
def t207715 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207715_ok : checkTreeNode 12 85 15 [3,8,1,0,5,10,13,7,0,4,2] [14] [] t207715 = true := by
  decide +kernel
def t207714 : CertTree := (.conflictDup 5 7 8 10)
theorem t207714_ok : checkTreeNode 12 85 15 [3,9,1,0,5,11,7,8,14,4,2] [] [] t207714 = true := by
  decide +kernel
def t207713 : CertTree := (.conflictDup 2 4 6 8)
theorem t207713_ok : checkTreeNode 12 85 15 [3,9,1,14,5,11,7,8,0,4,2] [] [] t207713 = true := by
  decide +kernel
def t207712 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207712_ok : checkTreeNode 12 85 15 [3,9,1,0,5,11,7,8,0,4,2] [14] [] t207712 = true := by
  decide +kernel
def t207711 : CertTree := (.conflictDup 5 7 8 11)
theorem t207711_ok : checkTreeNode 12 85 15 [3,8,1,0,5,13,7,10,14,4,2] [] [] t207711 = true := by
  decide +kernel
def t207710 : CertTree := (.conflictDup 2 5 5 7)
theorem t207710_ok : checkTreeNode 12 85 15 [3,8,1,14,5,13,7,10,0,4,2] [] [] t207710 = true := by
  decide +kernel
def t207709 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207709_ok : checkTreeNode 12 85 15 [3,8,1,0,5,13,7,10,0,4,2] [14] [] t207709 = true := by
  decide +kernel
def t207708 : CertTree := (.branch false t210137 [(3,t210138),(8,t210139)])
theorem t207708_ok : checkTreeNode 12 85 15 [3,10,1,0,5,7,9,8,0,4,2] [] [] t207708 = true := by
  dsimp only [t207708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210137_ok,t210138_ok,t210139_ok]
  decide +kernel
def t207707 : CertTree := (.advance 5 7 t210136)
theorem t207707_ok : checkTreeNode 12 85 15 [3,10,1,0,5,7,8,9,0,4,2] [] [] t207707 = true := by
  dsimp only [t207707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210136_ok]
  decide +kernel
def t207686 : CertTree := (.branch false t210121 [(3,t210122),(6,t210123)])
theorem t207686_ok : checkTreeNode 12 85 15 [2,9,1,0,8,6,0,5,13,4,3] [] [] t207686 = true := by
  dsimp only [t207686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210121_ok,t210122_ok,t210123_ok]
  decide +kernel
def t207685 : CertTree := (.branch false t210118 [(3,t210119),(8,t210120)])
theorem t207685_ok : checkTreeNode 12 85 15 [2,9,1,0,8,6,13,5,0,4,3] [] [] t207685 = true := by
  dsimp only [t207685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210118_ok,t210119_ok,t210120_ok]
  decide +kernel
def t207684 : CertTree := (.branch false t210115 [(3,t210116),(6,t210117)])
theorem t207684_ok : checkTreeNode 12 85 15 [2,9,1,0,6,8,0,5,13,4,3] [] [] t207684 = true := by
  dsimp only [t207684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210115_ok,t210116_ok,t210117_ok]
  decide +kernel
def t207683 : CertTree := (.branch false t210112 [(3,t210113),(8,t210114)])
theorem t207683_ok : checkTreeNode 12 85 15 [2,9,1,0,6,8,13,5,0,4,3] [] [] t207683 = true := by
  dsimp only [t207683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210112_ok,t210113_ok,t210114_ok]
  decide +kernel
def t200919 : CertTree := (.branch false t207721 [(3,t207722),(8,t207723)])
theorem t200919_ok : checkTreeNode 12 85 14 [3,9,1,0,5,11,8,7,0,4,2] [] [] t200919 = true := by
  dsimp only [t200919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207721_ok,t207722_ok,t207723_ok]
  decide +kernel
def t200918 : CertTree := (.conflictDup 6 8 8 10)
theorem t200918_ok : checkTreeNode 12 85 14 [3,8,1,0,5,0,10,7,13,4,2] [] [] t200918 = true := by
  decide +kernel
def t200917 : CertTree := (.branch false t207718 [(3,t207719),(8,t207720)])
theorem t200917_ok : checkTreeNode 12 85 14 [3,8,1,0,5,13,10,7,0,4,2] [] [] t200917 = true := by
  dsimp only [t200917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207718_ok,t207719_ok,t207720_ok]
  decide +kernel
def t200916 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200916_ok : checkTreeNode 12 85 14 [3,8,1,13,5,0,10,7,0,4,2] [] [] t200916 = true := by
  decide +kernel
def t200915 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t200915_ok : checkTreeNode 12 85 14 [3,8,1,0,5,0,10,7,0,4,2] [13] [] t200915 = true := by
  decide +kernel
def t200914 : CertTree := (.dual 5 [(1,p 0x2239cc2c520c2104)] [])
theorem t200914_ok : checkTreeNode 12 85 14 [3,8,1,0,5,10,0,7,13,4,2] [] [] t200914 = true := by
  decide +kernel
def t200913 : CertTree := (.branch false t207715 [(3,t207716),(8,t207717)])
theorem t200913_ok : checkTreeNode 12 85 14 [3,8,1,0,5,10,13,7,0,4,2] [] [] t200913 = true := by
  dsimp only [t200913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207715_ok,t207716_ok,t207717_ok]
  decide +kernel
def t200912 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200912_ok : checkTreeNode 12 85 14 [3,8,1,13,5,10,0,7,0,4,2] [] [] t200912 = true := by
  decide +kernel
def t200911 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200911_ok : checkTreeNode 12 85 14 [3,8,1,0,5,10,0,7,0,4,2] [13] [] t200911 = true := by
  decide +kernel
def t200910 : CertTree := (.branch false t207712 [(3,t207713),(8,t207714)])
theorem t200910_ok : checkTreeNode 12 85 14 [3,9,1,0,5,11,7,8,0,4,2] [] [] t200910 = true := by
  dsimp only [t200910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207712_ok,t207713_ok,t207714_ok]
  decide +kernel
def t200909 : CertTree := (.conflictDup 6 8 8 10)
theorem t200909_ok : checkTreeNode 12 85 14 [3,8,1,0,5,0,7,10,13,4,2] [] [] t200909 = true := by
  decide +kernel
def t200908 : CertTree := (.branch false t207709 [(3,t207710),(8,t207711)])
theorem t200908_ok : checkTreeNode 12 85 14 [3,8,1,0,5,13,7,10,0,4,2] [] [] t200908 = true := by
  dsimp only [t200908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207709_ok,t207710_ok,t207711_ok]
  decide +kernel
def t200907 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200907_ok : checkTreeNode 12 85 14 [3,8,1,13,5,0,7,10,0,4,2] [] [] t200907 = true := by
  decide +kernel
def t200906 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t200906_ok : checkTreeNode 12 85 14 [3,8,1,0,5,0,7,10,0,4,2] [13] [] t200906 = true := by
  decide +kernel
def t200905 : CertTree := (.advance 0 3 t207708)
theorem t200905_ok : checkTreeNode 12 85 14 [3,10,1,0,5,7,9,8,0,4,2] [] [] t200905 = true := by
  dsimp only [t200905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207708_ok]
  decide +kernel
def t200904 : CertTree := (.advance 0 3 t207707)
theorem t200904_ok : checkTreeNode 12 85 14 [3,10,1,0,5,7,8,9,0,4,2] [] [] t200904 = true := by
  dsimp only [t200904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207707_ok]
  decide +kernel
def t200877 : CertTree := (.advance 4 6 t207686)
theorem t200877_ok : checkTreeNode 12 85 14 [2,9,1,0,8,6,0,5,13,4,3] [] [] t200877 = true := by
  dsimp only [t200877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207686_ok]
  decide +kernel
def t200876 : CertTree := (.advance 4 6 t207685)
theorem t200876_ok : checkTreeNode 12 85 14 [2,9,1,0,8,6,13,5,0,4,3] [] [] t200876 = true := by
  dsimp only [t200876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207685_ok]
  decide +kernel
def t200875 : CertTree := (.conflictDup 2 4 4 6)
theorem t200875_ok : checkTreeNode 12 85 14 [2,9,1,13,8,6,0,5,0,4,3] [] [] t200875 = true := by
  decide +kernel
def t200874 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200874_ok : checkTreeNode 12 85 14 [2,9,1,0,8,6,0,5,0,4,3] [13] [] t200874 = true := by
  decide +kernel
def t200873 : CertTree := (.advance 4 6 t207684)
theorem t200873_ok : checkTreeNode 12 85 14 [2,9,1,0,6,8,0,5,13,4,3] [] [] t200873 = true := by
  dsimp only [t200873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207684_ok]
  decide +kernel
def t200872 : CertTree := (.advance 4 6 t207683)
theorem t200872_ok : checkTreeNode 12 85 14 [2,9,1,0,6,8,13,5,0,4,3] [] [] t200872 = true := by
  dsimp only [t200872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207683_ok]
  decide +kernel
def t200871 : CertTree := (.conflictDup 2 4 4 6)
theorem t200871_ok : checkTreeNode 12 85 14 [2,9,1,13,6,8,0,5,0,4,3] [] [] t200871 = true := by
  decide +kernel
def t200870 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200870_ok : checkTreeNode 12 85 14 [2,9,1,0,6,8,0,5,0,4,3] [13] [] t200870 = true := by
  decide +kernel
def t184988 : CertTree := (.advance 0 3 t200919)
theorem t184988_ok : checkTreeNode 12 85 13 [3,9,1,0,5,11,8,7,0,4,2] [] [] t184988 = true := by
  dsimp only [t184988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200919_ok]
  decide +kernel
def t184987 : CertTree := (.branch false t200915 [(3,t200916),(5,t200917),(8,t200918)])
theorem t184987_ok : checkTreeNode 12 85 13 [3,8,1,0,5,0,10,7,0,4,2] [] [] t184987 = true := by
  dsimp only [t184987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200915_ok,t200916_ok,t200917_ok,t200918_ok]
  decide +kernel
def t184986 : CertTree := (.branch false t200911 [(3,t200912),(6,t200913),(8,t200914)])
theorem t184986_ok : checkTreeNode 12 85 13 [3,8,1,0,5,10,0,7,0,4,2] [] [] t184986 = true := by
  dsimp only [t184986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200911_ok,t200912_ok,t200913_ok,t200914_ok]
  decide +kernel
def t184985 : CertTree := (.advance 0 3 t200910)
theorem t184985_ok : checkTreeNode 12 85 13 [3,9,1,0,5,11,7,8,0,4,2] [] [] t184985 = true := by
  dsimp only [t184985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200910_ok]
  decide +kernel
def t184984 : CertTree := (.branch false t200906 [(3,t200907),(5,t200908),(8,t200909)])
theorem t184984_ok : checkTreeNode 12 85 13 [3,8,1,0,5,0,7,10,0,4,2] [] [] t184984 = true := by
  dsimp only [t184984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200906_ok,t200907_ok,t200908_ok,t200909_ok]
  decide +kernel
def t184983 : CertTree := (.advance 0 2 t200905)
theorem t184983_ok : checkTreeNode 12 85 13 [3,10,1,0,5,7,9,8,0,4,2] [] [] t184983 = true := by
  dsimp only [t184983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200905_ok]
  decide +kernel
def t184982 : CertTree := (.advance 0 2 t200904)
theorem t184982_ok : checkTreeNode 12 85 13 [3,10,1,0,5,7,8,9,0,4,2] [] [] t184982 = true := by
  dsimp only [t184982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200904_ok]
  decide +kernel
def t184970 : CertTree := (.branch false t200874 [(3,t200875),(6,t200876),(8,t200877)])
theorem t184970_ok : checkTreeNode 12 85 13 [2,9,1,0,8,6,0,5,0,4,3] [] [] t184970 = true := by
  dsimp only [t184970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200874_ok,t200875_ok,t200876_ok,t200877_ok]
  decide +kernel
def t184969 : CertTree := (.branch false t200870 [(3,t200871),(6,t200872),(8,t200873)])
theorem t184969_ok : checkTreeNode 12 85 13 [2,9,1,0,6,8,0,5,0,4,3] [] [] t184969 = true := by
  dsimp only [t184969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200870_ok,t200871_ok,t200872_ok,t200873_ok]
  decide +kernel
def t155836 : CertTree := (.conflictDup 6 8 8 10)
theorem t155836_ok : checkTreeNode 12 85 12 [3,9,1,0,5,0,8,7,11,4,2] [] [] t155836 = true := by
  decide +kernel
def t155835 : CertTree := (.advance 0 2 t184988)
theorem t155835_ok : checkTreeNode 12 85 12 [3,9,1,0,5,11,8,7,0,4,2] [] [] t155835 = true := by
  dsimp only [t155835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184988_ok]
  decide +kernel
def t155834 : CertTree := (.conflictDup 0 2 2 4)
theorem t155834_ok : checkTreeNode 12 85 12 [3,9,1,11,5,0,8,7,0,4,2] [] [] t155834 = true := by
  decide +kernel
def t155833 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155833_ok : checkTreeNode 12 85 12 [3,9,1,0,5,0,8,7,0,4,2] [11] [] t155833 = true := by
  decide +kernel
def t155832 : CertTree := (.advance 0 3 t184987)
theorem t155832_ok : checkTreeNode 12 85 12 [3,8,1,0,5,0,10,7,0,4,2] [] [] t155832 = true := by
  dsimp only [t155832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184987_ok]
  decide +kernel
def t155831 : CertTree := (.advance 0 3 t184986)
theorem t155831_ok : checkTreeNode 12 85 12 [3,8,1,0,5,10,0,7,0,4,2] [] [] t155831 = true := by
  dsimp only [t155831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184986_ok]
  decide +kernel
def t155830 : CertTree := (.conflictDup 6 8 8 10)
theorem t155830_ok : checkTreeNode 12 85 12 [3,9,1,0,5,0,7,8,11,4,2] [] [] t155830 = true := by
  decide +kernel
def t155829 : CertTree := (.advance 0 2 t184985)
theorem t155829_ok : checkTreeNode 12 85 12 [3,9,1,0,5,11,7,8,0,4,2] [] [] t155829 = true := by
  dsimp only [t155829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184985_ok]
  decide +kernel
def t155828 : CertTree := (.conflictDup 0 2 2 4)
theorem t155828_ok : checkTreeNode 12 85 12 [3,9,1,11,5,0,7,8,0,4,2] [] [] t155828 = true := by
  decide +kernel
def t155827 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155827_ok : checkTreeNode 12 85 12 [3,9,1,0,5,0,7,8,0,4,2] [11] [] t155827 = true := by
  decide +kernel
def t155826 : CertTree := (.advance 0 3 t184984)
theorem t155826_ok : checkTreeNode 12 85 12 [3,8,1,0,5,0,7,10,0,4,2] [] [] t155826 = true := by
  dsimp only [t155826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184984_ok]
  decide +kernel
def t155825 : CertTree := (.advance 4 6 t184983)
theorem t155825_ok : checkTreeNode 12 85 12 [3,10,1,0,5,7,9,8,0,4,2] [] [] t155825 = true := by
  dsimp only [t155825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184983_ok]
  decide +kernel
def t155824 : CertTree := (.advance 4 6 t184982)
theorem t155824_ok : checkTreeNode 12 85 12 [3,10,1,0,5,7,8,9,0,4,2] [] [] t155824 = true := by
  dsimp only [t155824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184982_ok]
  decide +kernel
def t155800 : CertTree := (.advance 0 3 t184970)
theorem t155800_ok : checkTreeNode 12 85 12 [2,9,1,0,8,6,0,5,0,4,3] [] [] t155800 = true := by
  dsimp only [t155800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184970_ok]
  decide +kernel
def t155799 : CertTree := (.advance 0 3 t184969)
theorem t155799_ok : checkTreeNode 12 85 12 [2,9,1,0,6,8,0,5,0,4,3] [] [] t155799 = true := by
  dsimp only [t155799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184969_ok]
  decide +kernel
def t115837 : CertTree := (.conflictDup 4 6 8 10)
theorem t115837_ok : checkTreeNode 12 85 11 [3,0,1,0,5,9,8,7,10,4,2] [] [] t115837 = true := by
  decide +kernel
def t115836 : CertTree := (.conflictDup 3 5 6 8)
theorem t115836_ok : checkTreeNode 12 85 11 [3,0,1,10,5,9,8,7,0,4,2] [] [] t115836 = true := by
  decide +kernel
def t115835 : CertTree := (.conflictDup 0 3 4 6)
theorem t115835_ok : checkTreeNode 12 85 11 [3,10,1,0,5,9,8,7,0,4,2] [] [] t115835 = true := by
  decide +kernel
def t115834 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115834_ok : checkTreeNode 12 85 11 [3,0,1,0,5,9,8,7,0,4,2] [10] [] t115834 = true := by
  decide +kernel
def t115833 : CertTree := (.branch false t155833 [(3,t155834),(5,t155835),(8,t155836)])
theorem t115833_ok : checkTreeNode 12 85 11 [3,9,1,0,5,0,8,7,0,4,2] [] [] t115833 = true := by
  dsimp only [t115833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155833_ok,t155834_ok,t155835_ok,t155836_ok]
  decide +kernel
def t115832 : CertTree := (.conflictDup 6 8 8 11)
theorem t115832_ok : checkTreeNode 12 85 11 [3,0,1,0,5,8,9,7,10,4,2] [] [] t115832 = true := by
  decide +kernel
def t115831 : CertTree := (.conflictDup 2 5 6 8)
theorem t115831_ok : checkTreeNode 12 85 11 [3,0,1,10,5,8,9,7,0,4,2] [] [] t115831 = true := by
  decide +kernel
def t115830 : CertTree := (.conflictDup 0 2 4 6)
theorem t115830_ok : checkTreeNode 12 85 11 [3,10,1,0,5,8,9,7,0,4,2] [] [] t115830 = true := by
  decide +kernel
def t115829 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115829_ok : checkTreeNode 12 85 11 [3,0,1,0,5,8,9,7,0,4,2] [10] [] t115829 = true := by
  decide +kernel
def t115828 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t115828_ok : checkTreeNode 12 85 11 [3,8,1,0,5,0,0,7,10,4,2] [] [] t115828 = true := by
  decide +kernel
def t115827 : CertTree := (.advance 0 2 t155832)
theorem t115827_ok : checkTreeNode 12 85 11 [3,8,1,0,5,0,10,7,0,4,2] [] [] t115827 = true := by
  dsimp only [t115827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155832_ok]
  decide +kernel
def t115826 : CertTree := (.advance 0 2 t155831)
theorem t115826_ok : checkTreeNode 12 85 11 [3,8,1,0,5,10,0,7,0,4,2] [] [] t115826 = true := by
  dsimp only [t115826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155831_ok]
  decide +kernel
def t115825 : CertTree := (.conflictDup 0 2 2 4)
theorem t115825_ok : checkTreeNode 12 85 11 [3,8,1,10,5,0,0,7,0,4,2] [] [] t115825 = true := by
  decide +kernel
def t115824 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t115824_ok : checkTreeNode 12 85 11 [3,8,1,0,5,0,0,7,0,4,2] [10] [] t115824 = true := by
  decide +kernel
def t115823 : CertTree := (.conflictDup 5 7 8 11)
theorem t115823_ok : checkTreeNode 12 85 11 [3,0,1,0,5,9,7,8,10,4,2] [] [] t115823 = true := by
  decide +kernel
def t115822 : CertTree := (.conflictDup 3 5 6 8)
theorem t115822_ok : checkTreeNode 12 85 11 [3,0,1,10,5,9,7,8,0,4,2] [] [] t115822 = true := by
  decide +kernel
def t115821 : CertTree := (.conflictDup 0 3 4 6)
theorem t115821_ok : checkTreeNode 12 85 11 [3,10,1,0,5,9,7,8,0,4,2] [] [] t115821 = true := by
  decide +kernel
def t115820 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115820_ok : checkTreeNode 12 85 11 [3,0,1,0,5,9,7,8,0,4,2] [10] [] t115820 = true := by
  decide +kernel
def t115819 : CertTree := (.branch false t155827 [(3,t155828),(5,t155829),(8,t155830)])
theorem t115819_ok : checkTreeNode 12 85 11 [3,9,1,0,5,0,7,8,0,4,2] [] [] t115819 = true := by
  dsimp only [t115819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155827_ok,t155828_ok,t155829_ok,t155830_ok]
  decide +kernel
def t115818 : CertTree := (.conflictDup 6 8 8 11)
theorem t115818_ok : checkTreeNode 12 85 11 [3,0,1,0,5,8,7,9,10,4,2] [] [] t115818 = true := by
  decide +kernel
def t115817 : CertTree := (.conflictDup 2 5 6 8)
theorem t115817_ok : checkTreeNode 12 85 11 [3,0,1,10,5,8,7,9,0,4,2] [] [] t115817 = true := by
  decide +kernel
def t115816 : CertTree := (.conflictDup 0 2 4 6)
theorem t115816_ok : checkTreeNode 12 85 11 [3,10,1,0,5,8,7,9,0,4,2] [] [] t115816 = true := by
  decide +kernel
def t115815 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115815_ok : checkTreeNode 12 85 11 [3,0,1,0,5,8,7,9,0,4,2] [10] [] t115815 = true := by
  decide +kernel
def t115814 : CertTree := (.dual 4 [(1,p 0x990838f18c5162906),(1,p 0x8420318c)] [])
theorem t115814_ok : checkTreeNode 12 85 11 [3,8,1,0,5,0,7,0,10,4,2] [] [] t115814 = true := by
  decide +kernel
def t115813 : CertTree := (.advance 0 2 t155826)
theorem t115813_ok : checkTreeNode 12 85 11 [3,8,1,0,5,0,7,10,0,4,2] [] [] t115813 = true := by
  dsimp only [t115813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155826_ok]
  decide +kernel
def t115812 : CertTree := (.dual 4 [(1,p 0x5d12107162906),(1,p 0x264210)] [])
theorem t115812_ok : checkTreeNode 12 85 11 [3,8,1,0,5,10,7,0,0,4,2] [] [] t115812 = true := by
  decide +kernel
def t115811 : CertTree := (.conflictDup 0 2 2 4)
theorem t115811_ok : checkTreeNode 12 85 11 [3,8,1,10,5,0,7,0,0,4,2] [] [] t115811 = true := by
  decide +kernel
def t115810 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t115810_ok : checkTreeNode 12 85 11 [3,8,1,0,5,0,7,0,0,4,2] [10] [] t115810 = true := by
  decide +kernel
def t115809 : CertTree := (.conflictDup 5 7 8 11)
theorem t115809_ok : checkTreeNode 12 85 11 [3,0,1,0,5,7,9,8,10,4,2] [] [] t115809 = true := by
  decide +kernel
def t115808 : CertTree := (.conflictDup 2 5 5 7)
theorem t115808_ok : checkTreeNode 12 85 11 [3,0,1,10,5,7,9,8,0,4,2] [] [] t115808 = true := by
  decide +kernel
def t115807 : CertTree := (.advance 1 3 t155825)
theorem t115807_ok : checkTreeNode 12 85 11 [3,10,1,0,5,7,9,8,0,4,2] [] [] t115807 = true := by
  dsimp only [t115807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155825_ok]
  decide +kernel
def t115806 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115806_ok : checkTreeNode 12 85 11 [3,0,1,0,5,7,9,8,0,4,2] [10] [] t115806 = true := by
  decide +kernel
def t115805 : CertTree := (.dual 16 [(4,p 0xb14830e1882)] [])
theorem t115805_ok : checkTreeNode 12 85 11 [3,0,1,0,5,7,8,9,10,4,2] [] [] t115805 = true := by
  decide +kernel
def t115804 : CertTree := (.conflictDup 3 5 5 7)
theorem t115804_ok : checkTreeNode 12 85 11 [3,0,1,10,5,7,8,9,0,4,2] [] [] t115804 = true := by
  decide +kernel
def t115803 : CertTree := (.advance 1 3 t155824)
theorem t115803_ok : checkTreeNode 12 85 11 [3,10,1,0,5,7,8,9,0,4,2] [] [] t115803 = true := by
  dsimp only [t115803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155824_ok]
  decide +kernel
def t115802 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115802_ok : checkTreeNode 12 85 11 [3,0,1,0,5,7,8,9,0,4,2] [10] [] t115802 = true := by
  decide +kernel
def t115736 : CertTree := (.conflictDup 4 6 8 11)
theorem t115736_ok : checkTreeNode 12 85 11 [2,0,1,0,8,9,6,5,10,4,3] [] [] t115736 = true := by
  decide +kernel
def t115735 : CertTree := (.conflictDup 2 4 6 8)
theorem t115735_ok : checkTreeNode 12 85 11 [2,0,1,10,8,9,6,5,0,4,3] [] [] t115735 = true := by
  decide +kernel
def t115734 : CertTree := (.conflictDup 1 3 6 8)
theorem t115734_ok : checkTreeNode 12 85 11 [2,10,1,0,8,9,6,5,0,4,3] [] [] t115734 = true := by
  decide +kernel
def t115733 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115733_ok : checkTreeNode 12 85 11 [2,0,1,0,8,9,6,5,0,4,3] [10] [] t115733 = true := by
  decide +kernel
def t115732 : CertTree := (.conflictDup 5 7 8 10)
theorem t115732_ok : checkTreeNode 12 85 11 [2,0,1,0,9,6,8,5,10,4,3] [] [] t115732 = true := by
  decide +kernel
def t115731 : CertTree := (.conflictDup 3 5 5 8)
theorem t115731_ok : checkTreeNode 12 85 11 [2,0,1,10,9,6,8,5,0,4,3] [] [] t115731 = true := by
  decide +kernel
def t115730 : CertTree := (.conflictDup 0 3 6 8)
theorem t115730_ok : checkTreeNode 12 85 11 [2,10,1,0,9,6,8,5,0,4,3] [] [] t115730 = true := by
  decide +kernel
def t115729 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115729_ok : checkTreeNode 12 85 11 [2,0,1,0,9,6,8,5,0,4,3] [10] [] t115729 = true := by
  decide +kernel
def t115728 : CertTree := (.advance 0 2 t155800)
theorem t115728_ok : checkTreeNode 12 85 11 [2,9,1,0,8,6,0,5,0,4,3] [] [] t115728 = true := by
  dsimp only [t115728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155800_ok]
  decide +kernel
def t115727 : CertTree := (.conflictDup 5 7 8 11)
theorem t115727_ok : checkTreeNode 12 85 11 [2,0,1,0,6,9,8,5,10,4,3] [] [] t115727 = true := by
  decide +kernel
def t115726 : CertTree := (.conflictDup 2 5 5 7)
theorem t115726_ok : checkTreeNode 12 85 11 [2,0,1,10,6,9,8,5,0,4,3] [] [] t115726 = true := by
  decide +kernel
def t115725 : CertTree := (.conflictDup 0 3 6 8)
theorem t115725_ok : checkTreeNode 12 85 11 [2,10,1,0,6,9,8,5,0,4,3] [] [] t115725 = true := by
  decide +kernel
def t115724 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115724_ok : checkTreeNode 12 85 11 [2,0,1,0,6,9,8,5,0,4,3] [10] [] t115724 = true := by
  decide +kernel
def t115723 : CertTree := (.advance 0 2 t155799)
theorem t115723_ok : checkTreeNode 12 85 11 [2,9,1,0,6,8,0,5,0,4,3] [] [] t115723 = true := by
  dsimp only [t115723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155799_ok]
  decide +kernel
def t76653 : CertTree := (.conflictDup 6 8 8 11)
theorem t76653_ok : checkTreeNode 12 85 10 [3,0,1,0,5,0,8,7,9,4,2] [] [] t76653 = true := by
  decide +kernel
def t76652 : CertTree := (.branch false t115834 [(1,t115835),(3,t115836),(8,t115837)])
theorem t76652_ok : checkTreeNode 12 85 10 [3,0,1,0,5,9,8,7,0,4,2] [] [] t76652 = true := by
  dsimp only [t76652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115834_ok,t115835_ok,t115836_ok,t115837_ok]
  decide +kernel
def t76651 : CertTree := (.conflictDup 2 5 6 8)
theorem t76651_ok : checkTreeNode 12 85 10 [3,0,1,9,5,0,8,7,0,4,2] [] [] t76651 = true := by
  decide +kernel
def t76650 : CertTree := (.advance 1 3 t115833)
theorem t76650_ok : checkTreeNode 12 85 10 [3,9,1,0,5,0,8,7,0,4,2] [] [] t76650 = true := by
  dsimp only [t76650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115833_ok]
  decide +kernel
def t76649 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76649_ok : checkTreeNode 12 85 10 [3,0,1,0,5,0,8,7,0,4,2] [9] [] t76649 = true := by
  decide +kernel
def t76648 : CertTree := (.conflictDup 4 6 8 10)
theorem t76648_ok : checkTreeNode 12 85 10 [3,0,1,0,5,8,0,7,9,4,2] [] [] t76648 = true := by
  decide +kernel
def t76647 : CertTree := (.branch false t115829 [(1,t115830),(3,t115831),(8,t115832)])
theorem t76647_ok : checkTreeNode 12 85 10 [3,0,1,0,5,8,9,7,0,4,2] [] [] t76647 = true := by
  dsimp only [t76647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115829_ok,t115830_ok,t115831_ok,t115832_ok]
  decide +kernel
def t76646 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76646_ok : checkTreeNode 12 85 10 [3,0,1,9,5,8,0,7,0,4,2] [] [] t76646 = true := by
  decide +kernel
def t76645 : CertTree := (.conflictDup 0 3 4 6)
theorem t76645_ok : checkTreeNode 12 85 10 [3,9,1,0,5,8,0,7,0,4,2] [] [] t76645 = true := by
  decide +kernel
def t76644 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76644_ok : checkTreeNode 12 85 10 [3,0,1,0,5,8,0,7,0,4,2] [9] [] t76644 = true := by
  decide +kernel
def t76643 : CertTree := (.branch false t115824 [(3,t115825),(5,t115826),(6,t115827),(8,t115828)])
theorem t76643_ok : checkTreeNode 12 85 10 [3,8,1,0,5,0,0,7,0,4,2] [] [] t76643 = true := by
  dsimp only [t76643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115824_ok,t115825_ok,t115826_ok,t115827_ok,t115828_ok]
  decide +kernel
def t76642 : CertTree := (.conflictDup 6 8 8 11)
theorem t76642_ok : checkTreeNode 12 85 10 [3,0,1,0,5,0,7,8,9,4,2] [] [] t76642 = true := by
  decide +kernel
def t76641 : CertTree := (.branch false t115820 [(1,t115821),(3,t115822),(8,t115823)])
theorem t76641_ok : checkTreeNode 12 85 10 [3,0,1,0,5,9,7,8,0,4,2] [] [] t76641 = true := by
  dsimp only [t76641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115820_ok,t115821_ok,t115822_ok,t115823_ok]
  decide +kernel
def t76640 : CertTree := (.conflictDup 2 5 6 8)
theorem t76640_ok : checkTreeNode 12 85 10 [3,0,1,9,5,0,7,8,0,4,2] [] [] t76640 = true := by
  decide +kernel
def t76639 : CertTree := (.advance 1 3 t115819)
theorem t76639_ok : checkTreeNode 12 85 10 [3,9,1,0,5,0,7,8,0,4,2] [] [] t76639 = true := by
  dsimp only [t76639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115819_ok]
  decide +kernel
def t76638 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76638_ok : checkTreeNode 12 85 10 [3,0,1,0,5,0,7,8,0,4,2] [9] [] t76638 = true := by
  decide +kernel
def t76637 : CertTree := (.conflictDup 5 7 8 11)
theorem t76637_ok : checkTreeNode 12 85 10 [3,0,1,0,5,8,7,0,9,4,2] [] [] t76637 = true := by
  decide +kernel
def t76636 : CertTree := (.branch false t115815 [(1,t115816),(3,t115817),(8,t115818)])
theorem t76636_ok : checkTreeNode 12 85 10 [3,0,1,0,5,8,7,9,0,4,2] [] [] t76636 = true := by
  dsimp only [t76636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115815_ok,t115816_ok,t115817_ok,t115818_ok]
  decide +kernel
def t76635 : CertTree := (.conflictDup 2 5 5 7)
theorem t76635_ok : checkTreeNode 12 85 10 [3,0,1,9,5,8,7,0,0,4,2] [] [] t76635 = true := by
  decide +kernel
def t76634 : CertTree := (.conflictDup 0 3 4 6)
theorem t76634_ok : checkTreeNode 12 85 10 [3,9,1,0,5,8,7,0,0,4,2] [] [] t76634 = true := by
  decide +kernel
def t76633 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76633_ok : checkTreeNode 12 85 10 [3,0,1,0,5,8,7,0,0,4,2] [9] [] t76633 = true := by
  decide +kernel
def t76632 : CertTree := (.branch false t115810 [(3,t115811),(5,t115812),(7,t115813),(8,t115814)])
theorem t76632_ok : checkTreeNode 12 85 10 [3,8,1,0,5,0,7,0,0,4,2] [] [] t76632 = true := by
  dsimp only [t76632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115810_ok,t115811_ok,t115812_ok,t115813_ok,t115814_ok]
  decide +kernel
def t76631 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76631_ok : checkTreeNode 12 85 10 [3,0,1,0,5,7,0,8,9,4,2] [] [] t76631 = true := by
  decide +kernel
def t76630 : CertTree := (.branch false t115806 [(1,t115807),(3,t115808),(8,t115809)])
theorem t76630_ok : checkTreeNode 12 85 10 [3,0,1,0,5,7,9,8,0,4,2] [] [] t76630 = true := by
  dsimp only [t76630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115806_ok,t115807_ok,t115808_ok,t115809_ok]
  decide +kernel
def t76629 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76629_ok : checkTreeNode 12 85 10 [3,0,1,9,5,7,0,8,0,4,2] [] [] t76629 = true := by
  decide +kernel
def t76628 : CertTree := (.conflictDup 0 2 4 6)
theorem t76628_ok : checkTreeNode 12 85 10 [3,9,1,0,5,7,0,8,0,4,2] [] [] t76628 = true := by
  decide +kernel
def t76627 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76627_ok : checkTreeNode 12 85 10 [3,0,1,0,5,7,0,8,0,4,2] [9] [] t76627 = true := by
  decide +kernel
def t76626 : CertTree := (.conflictDup 5 7 8 11)
theorem t76626_ok : checkTreeNode 12 85 10 [3,0,1,0,5,7,8,0,9,4,2] [] [] t76626 = true := by
  decide +kernel
def t76625 : CertTree := (.branch false t115802 [(1,t115803),(3,t115804),(8,t115805)])
theorem t76625_ok : checkTreeNode 12 85 10 [3,0,1,0,5,7,8,9,0,4,2] [] [] t76625 = true := by
  dsimp only [t76625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115802_ok,t115803_ok,t115804_ok,t115805_ok]
  decide +kernel
def t76624 : CertTree := (.conflictDup 2 5 5 7)
theorem t76624_ok : checkTreeNode 12 85 10 [3,0,1,9,5,7,8,0,0,4,2] [] [] t76624 = true := by
  decide +kernel
def t76623 : CertTree := (.conflictDup 0 2 4 6)
theorem t76623_ok : checkTreeNode 12 85 10 [3,9,1,0,5,7,8,0,0,4,2] [] [] t76623 = true := by
  decide +kernel
def t76622 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76622_ok : checkTreeNode 12 85 10 [3,0,1,0,5,7,8,0,0,4,2] [9] [] t76622 = true := by
  decide +kernel
def t76531 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76531_ok : checkTreeNode 12 85 10 [2,0,1,0,8,0,6,5,9,4,3] [] [] t76531 = true := by
  decide +kernel
def t76530 : CertTree := (.branch false t115733 [(1,t115734),(3,t115735),(8,t115736)])
theorem t76530_ok : checkTreeNode 12 85 10 [2,0,1,0,8,9,6,5,0,4,3] [] [] t76530 = true := by
  dsimp only [t76530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115733_ok,t115734_ok,t115735_ok,t115736_ok]
  decide +kernel
def t76529 : CertTree := (.dual 9998 [(333,p 0x5cb4a05a4e4c8314398818c3162882),(667,p 0x2e5a50252722398a18c4122082),(333,p 0x172d2822398a18c4122082),(667,p 0x18c60a1082)] [])
theorem t76529_ok : checkTreeNode 12 85 10 [2,0,1,9,8,0,6,5,0,4,3] [] [] t76529 = true := by
  decide +kernel
def t76528 : CertTree := (.conflictDup 0 2 6 8)
theorem t76528_ok : checkTreeNode 12 85 10 [2,9,1,0,8,0,6,5,0,4,3] [] [] t76528 = true := by
  decide +kernel
def t76527 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76527_ok : checkTreeNode 12 85 10 [2,0,1,0,8,0,6,5,0,4,3] [9] [] t76527 = true := by
  decide +kernel
def t76526 : CertTree := (.conflictDup 6 8 8 10)
theorem t76526_ok : checkTreeNode 12 85 10 [2,0,1,0,0,6,8,5,9,4,3] [] [] t76526 = true := by
  decide +kernel
def t76525 : CertTree := (.branch false t115729 [(1,t115730),(3,t115731),(8,t115732)])
theorem t76525_ok : checkTreeNode 12 85 10 [2,0,1,0,9,6,8,5,0,4,3] [] [] t76525 = true := by
  dsimp only [t76525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115729_ok,t115730_ok,t115731_ok,t115732_ok]
  decide +kernel
def t76524 : CertTree := (.dual 10000 [(185,p 0x5cb4a05a4e2d2622414820a31a3082),(1111,p 0x2e5a5025271e314814a3122082),(371,p 0x14a50e1882)] [])
theorem t76524_ok : checkTreeNode 12 85 10 [2,0,1,9,0,6,8,5,0,4,3] [] [] t76524 = true := by
  decide +kernel
def t76523 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t76523_ok : checkTreeNode 12 85 10 [2,9,1,0,0,6,8,5,0,4,3] [] [] t76523 = true := by
  decide +kernel
def t76522 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76522_ok : checkTreeNode 12 85 10 [2,0,1,0,0,6,8,5,0,4,3] [9] [] t76522 = true := by
  decide +kernel
def t76521 : CertTree := (.conflictDup 4 6 7 9)
theorem t76521_ok : checkTreeNode 12 85 10 [2,0,1,0,8,6,0,5,9,4,3] [] [] t76521 = true := by
  decide +kernel
def t76520 : CertTree := (.conflictDup 4 6 6 8)
theorem t76520_ok : checkTreeNode 12 85 10 [2,0,1,0,8,6,9,5,0,4,3] [] [] t76520 = true := by
  decide +kernel
def t76519 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76519_ok : checkTreeNode 12 85 10 [2,0,1,9,8,6,0,5,0,4,3] [] [] t76519 = true := by
  decide +kernel
def t76518 : CertTree := (.advance 1 3 t115728)
theorem t76518_ok : checkTreeNode 12 85 10 [2,9,1,0,8,6,0,5,0,4,3] [] [] t76518 = true := by
  dsimp only [t76518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115728_ok]
  decide +kernel
def t76517 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76517_ok : checkTreeNode 12 85 10 [2,0,1,0,8,6,0,5,0,4,3] [9] [] t76517 = true := by
  decide +kernel
def t76516 : CertTree := (.conflictDup 6 8 8 10)
theorem t76516_ok : checkTreeNode 12 85 10 [2,0,1,0,6,0,8,5,9,4,3] [] [] t76516 = true := by
  decide +kernel
def t76515 : CertTree := (.branch false t115724 [(1,t115725),(3,t115726),(8,t115727)])
theorem t76515_ok : checkTreeNode 12 85 10 [2,0,1,0,6,9,8,5,0,4,3] [] [] t76515 = true := by
  dsimp only [t76515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115724_ok,t115725_ok,t115726_ok,t115727_ok]
  decide +kernel
def t76514 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76514_ok : checkTreeNode 12 85 10 [2,0,1,9,6,0,8,5,0,4,3] [] [] t76514 = true := by
  decide +kernel
def t76513 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e44831468c41852082902),(1,p 0x94a4318c),(1,p 0x318c)] [])
theorem t76513_ok : checkTreeNode 12 85 10 [2,9,1,0,6,0,8,5,0,4,3] [] [] t76513 = true := by
  decide +kernel
def t76512 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76512_ok : checkTreeNode 12 85 10 [2,0,1,0,6,0,8,5,0,4,3] [9] [] t76512 = true := by
  decide +kernel
def t76511 : CertTree := (.conflictDup 4 6 7 9)
theorem t76511_ok : checkTreeNode 12 85 10 [2,0,1,0,6,8,0,5,9,4,3] [] [] t76511 = true := by
  decide +kernel
def t76510 : CertTree := (.conflictDup 4 6 6 8)
theorem t76510_ok : checkTreeNode 12 85 10 [2,0,1,0,6,8,9,5,0,4,3] [] [] t76510 = true := by
  decide +kernel
def t76509 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76509_ok : checkTreeNode 12 85 10 [2,0,1,9,6,8,0,5,0,4,3] [] [] t76509 = true := by
  decide +kernel
def t76508 : CertTree := (.advance 1 3 t115723)
theorem t76508_ok : checkTreeNode 12 85 10 [2,9,1,0,6,8,0,5,0,4,3] [] [] t76508 = true := by
  dsimp only [t76508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115723_ok]
  decide +kernel
def t76507 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76507_ok : checkTreeNode 12 85 10 [2,0,1,0,6,8,0,5,0,4,3] [9] [] t76507 = true := by
  decide +kernel
def t41442 : CertTree := (.dual 9999 [(1111,p 0x2688e628d1483122082),(278,p 0x2688e628b14830e1882),(555,p 0x89e318a14840e1882)] [])
theorem t41442_ok : checkTreeNode 12 85 9 [3,0,1,0,5,0,0,7,8,4,2] [] [] t41442 = true := by
  decide +kernel
def t41441 : CertTree := (.branch false t76649 [(1,t76650),(3,t76651),(5,t76652),(8,t76653)])
theorem t41441_ok : checkTreeNode 12 85 9 [3,0,1,0,5,0,8,7,0,4,2] [] [] t41441 = true := by
  dsimp only [t41441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76649_ok,t76650_ok,t76651_ok,t76652_ok,t76653_ok]
  decide +kernel
def t41440 : CertTree := (.branch false t76644 [(1,t76645),(3,t76646),(6,t76647),(8,t76648)])
theorem t41440_ok : checkTreeNode 12 85 9 [3,0,1,0,5,8,0,7,0,4,2] [] [] t41440 = true := by
  dsimp only [t41440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76644_ok,t76645_ok,t76646_ok,t76647_ok,t76648_ok]
  decide +kernel
def t41439 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41439_ok : checkTreeNode 12 85 9 [3,0,1,8,5,0,0,7,0,4,2] [] [] t41439 = true := by
  decide +kernel
def t41438 : CertTree := (.advance 1 3 t76643)
theorem t41438_ok : checkTreeNode 12 85 9 [3,8,1,0,5,0,0,7,0,4,2] [] [] t41438 = true := by
  dsimp only [t41438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76643_ok]
  decide +kernel
def t41437 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41437_ok : checkTreeNode 12 85 9 [3,0,1,0,5,0,0,7,0,4,2] [8] [] t41437 = true := by
  decide +kernel
def t41436 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41436_ok : checkTreeNode 12 85 9 [3,0,1,0,5,0,7,0,8,4,2] [] [] t41436 = true := by
  decide +kernel
def t41435 : CertTree := (.branch false t76638 [(1,t76639),(3,t76640),(5,t76641),(8,t76642)])
theorem t41435_ok : checkTreeNode 12 85 9 [3,0,1,0,5,0,7,8,0,4,2] [] [] t41435 = true := by
  dsimp only [t41435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76638_ok,t76639_ok,t76640_ok,t76641_ok,t76642_ok]
  decide +kernel
def t41434 : CertTree := (.branch false t76633 [(1,t76634),(3,t76635),(7,t76636),(8,t76637)])
theorem t41434_ok : checkTreeNode 12 85 9 [3,0,1,0,5,8,7,0,0,4,2] [] [] t41434 = true := by
  dsimp only [t41434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76633_ok,t76634_ok,t76635_ok,t76636_ok,t76637_ok]
  decide +kernel
def t41433 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41433_ok : checkTreeNode 12 85 9 [3,0,1,8,5,0,7,0,0,4,2] [] [] t41433 = true := by
  decide +kernel
def t41432 : CertTree := (.advance 1 3 t76632)
theorem t41432_ok : checkTreeNode 12 85 9 [3,8,1,0,5,0,7,0,0,4,2] [] [] t41432 = true := by
  dsimp only [t41432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76632_ok]
  decide +kernel
def t41431 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41431_ok : checkTreeNode 12 85 9 [3,0,1,0,5,0,7,0,0,4,2] [8] [] t41431 = true := by
  decide +kernel
def t41430 : CertTree := (.conflictDup 4 6 8 10)
theorem t41430_ok : checkTreeNode 12 85 9 [3,0,1,0,5,7,0,0,8,4,2] [] [] t41430 = true := by
  decide +kernel
def t41429 : CertTree := (.branch false t76627 [(1,t76628),(3,t76629),(6,t76630),(8,t76631)])
theorem t41429_ok : checkTreeNode 12 85 9 [3,0,1,0,5,7,0,8,0,4,2] [] [] t41429 = true := by
  dsimp only [t41429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76627_ok,t76628_ok,t76629_ok,t76630_ok,t76631_ok]
  decide +kernel
def t41428 : CertTree := (.branch false t76622 [(1,t76623),(3,t76624),(7,t76625),(8,t76626)])
theorem t41428_ok : checkTreeNode 12 85 9 [3,0,1,0,5,7,8,0,0,4,2] [] [] t41428 = true := by
  dsimp only [t41428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76622_ok,t76623_ok,t76624_ok,t76625_ok,t76626_ok]
  decide +kernel
def t41427 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41427_ok : checkTreeNode 12 85 9 [3,0,1,8,5,7,0,0,0,4,2] [] [] t41427 = true := by
  decide +kernel
def t41426 : CertTree := (.conflictDup 0 3 4 6)
theorem t41426_ok : checkTreeNode 12 85 9 [3,8,1,0,5,7,0,0,0,4,2] [] [] t41426 = true := by
  decide +kernel
def t41425 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41425_ok : checkTreeNode 12 85 9 [3,0,1,0,5,7,0,0,0,4,2] [8] [] t41425 = true := by
  decide +kernel
def t41298 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t41298_ok : checkTreeNode 12 85 9 [2,0,1,0,0,0,6,5,8,4,3] [] [] t41298 = true := by
  decide +kernel
def t41297 : CertTree := (.dual 10004 [(217,p 0xb96940b49c524c44f1c83162882),(653,p 0xb96940b49c4a4c44d1883122082),(1087,p 0x4a5234910830e1882)] [])
theorem t41297_ok : checkTreeNode 12 85 9 [2,0,1,0,0,8,6,5,0,4,3] [] [] t41297 = true := by
  decide +kernel
def t41296 : CertTree := (.branch false t76527 [(1,t76528),(3,t76529),(5,t76530),(8,t76531)])
theorem t41296_ok : checkTreeNode 12 85 9 [2,0,1,0,8,0,6,5,0,4,3] [] [] t41296 = true := by
  dsimp only [t41296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76527_ok,t76528_ok,t76529_ok,t76530_ok,t76531_ok]
  decide +kernel
def t41295 : CertTree := (.dual 50 [(2,p 0xb96940b49c9a239481ca3162882),(5,p 0xb94940949c89e294814a3122082),(1,p 0xf14a50e1882)] [])
theorem t41295_ok : checkTreeNode 12 85 9 [2,0,1,8,0,0,6,5,0,4,3] [] [] t41295 = true := by
  decide +kernel
def t41294 : CertTree := (.conflictDup 0 3 6 8)
theorem t41294_ok : checkTreeNode 12 85 9 [2,8,1,0,0,0,6,5,0,4,3] [] [] t41294 = true := by
  decide +kernel
def t41293 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t41293_ok : checkTreeNode 12 85 9 [2,0,1,0,0,0,6,5,0,4,3] [8] [] t41293 = true := by
  decide +kernel
def t41292 : CertTree := (.dual 10002 [(311,p 0x2e49cc44f1883162882),(75,p 0x2a41cc3cd1483122082),(634,p 0x2641cc3cd1483122082),(112,p 0x2639cc3cb1483122082),(74,p 0x2639cc3cb14830e1882),(249,p 0x1e39cc3c910830e1882),(75,p 0x1e39cc34910830e1882),(174,p 0x1e39cc18a50e1882),(75,p 0x39ce18a50e1882)] [])
theorem t41292_ok : checkTreeNode 12 85 9 [2,0,1,0,0,6,0,5,8,4,3] [] [] t41292 = true := by
  decide +kernel
def t41291 : CertTree := (.branch false t76522 [(1,t76523),(3,t76524),(4,t76525),(8,t76526)])
theorem t41291_ok : checkTreeNode 12 85 9 [2,0,1,0,0,6,8,5,0,4,3] [] [] t41291 = true := by
  dsimp only [t41291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76522_ok,t76523_ok,t76524_ok,t76525_ok,t76526_ok]
  decide +kernel
def t41290 : CertTree := (.branch false t76517 [(1,t76518),(3,t76519),(6,t76520),(8,t76521)])
theorem t41290_ok : checkTreeNode 12 85 9 [2,0,1,0,8,6,0,5,0,4,3] [] [] t41290 = true := by
  dsimp only [t41290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76517_ok,t76518_ok,t76519_ok,t76520_ok,t76521_ok]
  decide +kernel
def t41289 : CertTree := (.dual 10003 [(469,p 0xb96941320e61e314818a3122082),(625,p 0xb96941320e61e314814a3122082),(469,p 0xb94941120e61e314814a3122082),(156,p 0x2239cc14a50e1882)] [])
theorem t41289_ok : checkTreeNode 12 85 9 [2,0,1,8,0,6,0,5,0,4,3] [] [] t41289 = true := by
  decide +kernel
def t41288 : CertTree := (.dual 10002 [(1667,p 0xb96941120e61a58a41842082102),(3333,p 0x739c294a)] [])
theorem t41288_ok : checkTreeNode 12 85 9 [2,8,1,0,0,6,0,5,0,4,3] [] [] t41288 = true := by
  decide +kernel
def t41287 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41287_ok : checkTreeNode 12 85 9 [2,0,1,0,0,6,0,5,0,4,3] [8] [] t41287 = true := by
  decide +kernel
def t41286 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t41286_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,0,5,8,4,3] [] [] t41286 = true := by
  decide +kernel
def t41285 : CertTree := (.branch false t76512 [(1,t76513),(3,t76514),(5,t76515),(8,t76516)])
theorem t41285_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,8,5,0,4,3] [] [] t41285 = true := by
  dsimp only [t41285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76512_ok,t76513_ok,t76514_ok,t76515_ok,t76516_ok]
  decide +kernel
def t41284 : CertTree := (.branch false t76507 [(1,t76508),(3,t76509),(6,t76510),(8,t76511)])
theorem t41284_ok : checkTreeNode 12 85 9 [2,0,1,0,6,8,0,5,0,4,3] [] [] t41284 = true := by
  dsimp only [t41284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76507_ok,t76508_ok,t76509_ok,t76510_ok,t76511_ok]
  decide +kernel
def t41283 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41283_ok : checkTreeNode 12 85 9 [2,0,1,8,6,0,0,5,0,4,3] [] [] t41283 = true := by
  decide +kernel
def t41282 : CertTree := (.dual 20 [(1,p 0xb96941544831468c41852082902),(2,p 0x5cb4a089e318a2c520c2104),(6,p 0x1e318c)] [])
theorem t41282_ok : checkTreeNode 12 85 9 [2,8,1,0,6,0,0,5,0,4,3] [] [] t41282 = true := by
  decide +kernel
def t41281 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41281_ok : checkTreeNode 12 85 9 [2,0,1,0,6,0,0,5,0,4,3] [8] [] t41281 = true := by
  decide +kernel
def t20484 : CertTree := (.dual 16 [(3,p 0xba278e628b14830e1882),(1,p 0x89e78e628b14830e1882)] [])
theorem t20484_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,0,0,7,4,2] [] [] t20484 = true := by
  decide +kernel
def t20483 : CertTree := (.branch false t41437 [(1,t41438),(3,t41439),(5,t41440),(6,t41441),(8,t41442)])
theorem t20483_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,0,7,0,4,2] [] [] t20483 = true := by
  dsimp only [t20483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41437_ok,t41438_ok,t41439_ok,t41440_ok,t41441_ok,t41442_ok]
  decide +kernel
def t20482 : CertTree := (.branch false t41431 [(1,t41432),(3,t41433),(5,t41434),(7,t41435),(8,t41436)])
theorem t20482_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,7,0,0,4,2] [] [] t20482 = true := by
  dsimp only [t20482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41431_ok,t41432_ok,t41433_ok,t41434_ok,t41435_ok,t41436_ok]
  decide +kernel
def t20481 : CertTree := (.branch false t41425 [(1,t41426),(3,t41427),(6,t41428),(7,t41429),(8,t41430)])
theorem t20481_ok : checkTreeNode 12 85 8 [3,0,1,0,5,7,0,0,0,4,2] [] [] t20481 = true := by
  dsimp only [t20481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41425_ok,t41426_ok,t41427_ok,t41428_ok,t41429_ok,t41430_ok]
  decide +kernel
def t20480 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t20480_ok : checkTreeNode 12 85 8 [3,0,1,7,5,0,0,0,0,4,2] [] [] t20480 = true := by
  decide +kernel
def t20479 : CertTree := (.dual 8 [(1,p 0x175513c731458a41852082102),(1,p 0x4d13c63182108),(2,p 0x2689e318c),(1,p 0x89e318c)] [])
theorem t20479_ok : checkTreeNode 12 85 8 [3,7,1,0,5,0,0,0,0,4,2] [] [] t20479 = true := by
  decide +kernel
def t20478 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t20478_ok : checkTreeNode 12 85 8 [3,0,1,0,5,0,0,0,0,4,2] [7] [] t20478 = true := by
  decide +kernel
def t20370 : CertTree := (.branch false t41293 [(1,t41294),(3,t41295),(4,t41296),(5,t41297),(8,t41298)])
theorem t20370_ok : checkTreeNode 12 85 8 [2,0,1,0,0,0,6,5,0,4,3] [] [] t20370 = true := by
  dsimp only [t20370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41293_ok,t41294_ok,t41295_ok,t41296_ok,t41297_ok,t41298_ok]
  decide +kernel
def t20369 : CertTree := (.branch false t41287 [(1,t41288),(3,t41289),(4,t41290),(6,t41291),(8,t41292)])
theorem t20369_ok : checkTreeNode 12 85 8 [2,0,1,0,0,6,0,5,0,4,3] [] [] t20369 = true := by
  dsimp only [t20369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41287_ok,t41288_ok,t41289_ok,t41290_ok,t41291_ok,t41292_ok]
  decide +kernel
def t20368 : CertTree := (.branch false t41281 [(1,t41282),(3,t41283),(5,t41284),(6,t41285),(8,t41286)])
theorem t20368_ok : checkTreeNode 12 85 8 [2,0,1,0,6,0,0,5,0,4,3] [] [] t20368 = true := by
  dsimp only [t20368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41281_ok,t41282_ok,t41283_ok,t41284_ok,t41285_ok,t41286_ok]
  decide +kernel
def t9487 : CertTree := (.branch false t20478 [(1,t20479),(3,t20480),(5,t20481),(6,t20482),(7,t20483),(8,t20484)])
theorem t9487_ok : checkTreeNode 12 85 7 [3,0,1,0,5,0,0,0,0,4,2] [] [] t9487 = true := by
  dsimp only [t9487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20478_ok,t20479_ok,t20480_ok,t20481_ok,t20482_ok,t20483_ok,t20484_ok]
  decide +kernel
def t9378 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t9378_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,0,5,6,4,3] [] [] t9378 = true := by
  decide +kernel
def t9377 : CertTree := (.advance 9 11 t20370)
theorem t9377_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,6,5,0,4,3] [] [] t9377 = true := by
  dsimp only [t9377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20370_ok]
  decide +kernel
def t9376 : CertTree := (.advance 9 11 t20369)
theorem t9376_ok : checkTreeNode 12 85 7 [2,0,1,0,0,6,0,5,0,4,3] [] [] t9376 = true := by
  dsimp only [t9376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20369_ok]
  decide +kernel
def t9375 : CertTree := (.advance 9 11 t20368)
theorem t9375_ok : checkTreeNode 12 85 7 [2,0,1,0,6,0,0,5,0,4,3] [] [] t9375 = true := by
  dsimp only [t9375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20368_ok]
  decide +kernel
def t9374 : CertTree := (.conflictDup 2 4 9 11)
theorem t9374_ok : checkTreeNode 12 85 7 [2,0,1,6,0,0,0,5,0,4,3] [] [] t9374 = true := by
  decide +kernel
def t9373 : CertTree := (.conflictDup 1 3 9 11)
theorem t9373_ok : checkTreeNode 12 85 7 [2,6,1,0,0,0,0,5,0,4,3] [] [] t9373 = true := by
  decide +kernel
def t9372 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t9372_ok : checkTreeNode 12 85 7 [2,0,1,0,0,0,0,5,0,4,3] [6] [] t9372 = true := by
  decide +kernel
def t3754 : CertTree := (.advance 9 11 t9487)
theorem t3754_ok : checkTreeNode 12 85 6 [3,0,1,0,5,0,0,0,0,4,2] [] [] t3754 = true := by
  dsimp only [t3754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9487_ok]
  decide +kernel
def t3753 : CertTree := (.conflictDup 2 4 9 11)
theorem t3753_ok : checkTreeNode 12 85 6 [3,0,1,5,0,0,0,0,0,4,2] [] [] t3753 = true := by
  decide +kernel
def t3752 : CertTree := (.conflictDup 1 3 9 11)
theorem t3752_ok : checkTreeNode 12 85 6 [3,5,1,0,0,0,0,0,0,4,2] [] [] t3752 = true := by
  decide +kernel
def t3751 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t3751_ok : checkTreeNode 12 85 6 [3,0,1,0,0,0,0,0,0,4,2] [5] [] t3751 = true := by
  decide +kernel
def t3701 : CertTree := (.dual 10001 [(714,p 0x175513cd1883122082),(476,p 0x174cf3cb14830e1882),(239,p 0x1344f3cb14830e1882),(714,p 0x113cf34910830e1882)] [])
theorem t3701_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,0,5,4,3] [] [] t3701 = true := by
  decide +kernel
def t3700 : CertTree := (.branch false t9372 [(1,t9373),(3,t9374),(4,t9375),(5,t9376),(6,t9377),(8,t9378)])
theorem t3700_ok : checkTreeNode 12 85 6 [2,0,1,0,0,0,0,5,0,4,3] [] [] t3700 = true := by
  dsimp only [t3700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9372_ok,t9373_ok,t9374_ok,t9375_ok,t9376_ok,t9377_ok,t9378_ok]
  decide +kernel
end Pure12L85
