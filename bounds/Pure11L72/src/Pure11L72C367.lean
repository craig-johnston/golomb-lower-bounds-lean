import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230551 : CertTree := (.conflictDup 2 4 7 9)
theorem t230551_ok : checkTreeNode 11 72 19 [5,4,3,18,1,10,6,8,13,2] [] [] t230551 = true := by
  decide +kernel
def t230550 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230550_ok : checkTreeNode 11 72 19 [5,4,3,0,1,10,6,8,13,2] [18] [] t230550 = true := by
  decide +kernel
def t230310 : CertTree := (.branch false t230550 [(3,t230551)])
theorem t230310_ok : checkTreeNode 11 72 18 [5,4,3,0,1,10,6,8,13,2] [] [] t230310 = true := by
  dsimp only [t230310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230550_ok,t230551_ok]
  decide +kernel
def t229813 : CertTree := (.advance 4 7 t230310)
theorem t229813_ok : checkTreeNode 11 72 17 [5,4,3,0,1,10,6,8,13,2] [] [] t229813 = true := by
  dsimp only [t229813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230310_ok]
  decide +kernel
def t228432 : CertTree := (.conflictDup 2 4 7 10)
theorem t228432_ok : checkTreeNode 11 72 16 [5,4,3,15,1,13,11,10,6,2] [] [] t228432 = true := by
  decide +kernel
def t228431 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228431_ok : checkTreeNode 11 72 16 [5,4,3,0,1,13,11,10,6,2] [15] [] t228431 = true := by
  decide +kernel
def t228430 : CertTree := (.conflictDup 2 5 7 10)
theorem t228430_ok : checkTreeNode 11 72 16 [5,4,3,15,1,13,10,11,6,2] [] [] t228430 = true := by
  decide +kernel
def t228429 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228429_ok : checkTreeNode 11 72 16 [5,4,3,0,1,13,10,11,6,2] [15] [] t228429 = true := by
  decide +kernel
def t228428 : CertTree := (.advance 5 7 t229813)
theorem t228428_ok : checkTreeNode 11 72 16 [5,4,3,0,1,10,6,8,13,2] [] [] t228428 = true := by
  dsimp only [t228428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229813_ok]
  decide +kernel
def t225726 : CertTree := (.branch false t228431 [(3,t228432)])
theorem t225726_ok : checkTreeNode 11 72 15 [5,4,3,0,1,13,11,10,6,2] [] [] t225726 = true := by
  dsimp only [t225726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228431_ok,t228432_ok]
  decide +kernel
def t225725 : CertTree := (.branch false t228429 [(3,t228430)])
theorem t225725_ok : checkTreeNode 11 72 15 [5,4,3,0,1,13,10,11,6,2] [] [] t225725 = true := by
  dsimp only [t225725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228429_ok,t228430_ok]
  decide +kernel
def t225724 : CertTree := (.advance 8 10 t228428)
theorem t225724_ok : checkTreeNode 11 72 15 [5,4,3,0,1,10,6,8,13,2] [] [] t225724 = true := by
  dsimp only [t225724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228428_ok]
  decide +kernel
def t220143 : CertTree := (.advance 4 6 t225726)
theorem t220143_ok : checkTreeNode 11 72 14 [5,4,3,0,1,13,11,10,6,2] [] [] t220143 = true := by
  dsimp only [t220143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225726_ok]
  decide +kernel
def t220142 : CertTree := (.conflictDup 2 4 7 9)
theorem t220142_ok : checkTreeNode 11 72 14 [5,4,3,13,1,0,11,10,6,2] [] [] t220142 = true := by
  decide +kernel
def t220141 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t220141_ok : checkTreeNode 11 72 14 [5,4,3,0,1,0,11,10,6,2] [13] [] t220141 = true := by
  decide +kernel
def t220140 : CertTree := (.advance 4 6 t225725)
theorem t220140_ok : checkTreeNode 11 72 14 [5,4,3,0,1,13,10,11,6,2] [] [] t220140 = true := by
  dsimp only [t220140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225725_ok]
  decide +kernel
def t220139 : CertTree := (.conflictDup 2 5 7 9)
theorem t220139_ok : checkTreeNode 11 72 14 [5,4,3,13,1,0,10,11,6,2] [] [] t220139 = true := by
  decide +kernel
def t220138 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t220138_ok : checkTreeNode 11 72 14 [5,4,3,0,1,0,10,11,6,2] [13] [] t220138 = true := by
  decide +kernel
def t220137 : CertTree := (.conflictDup 4 7 7 9)
theorem t220137_ok : checkTreeNode 11 72 14 [5,4,3,0,1,10,8,6,13,2] [] [] t220137 = true := by
  decide +kernel
def t220136 : CertTree := (.conflictDup 3 5 6 8)
theorem t220136_ok : checkTreeNode 11 72 14 [5,4,3,13,1,10,8,6,0,2] [] [] t220136 = true := by
  decide +kernel
def t220135 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220135_ok : checkTreeNode 11 72 14 [5,4,3,0,1,10,8,6,0,2] [13] [] t220135 = true := by
  decide +kernel
def t220134 : CertTree := (.conflictDup 5 7 7 9)
theorem t220134_ok : checkTreeNode 11 72 14 [5,4,3,0,1,13,6,11,8,2] [] [] t220134 = true := by
  decide +kernel
def t220133 : CertTree := (.conflictDup 1 5 7 10)
theorem t220133_ok : checkTreeNode 11 72 14 [5,4,3,13,1,0,6,11,8,2] [] [] t220133 = true := by
  decide +kernel
def t220132 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t220132_ok : checkTreeNode 11 72 14 [5,4,3,0,1,0,6,11,8,2] [13] [] t220132 = true := by
  decide +kernel
def t220131 : CertTree := (.advance 6 8 t225724)
theorem t220131_ok : checkTreeNode 11 72 14 [5,4,3,0,1,10,6,8,13,2] [] [] t220131 = true := by
  dsimp only [t220131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225724_ok]
  decide +kernel
def t220130 : CertTree := (.conflictDup 3 5 6 8)
theorem t220130_ok : checkTreeNode 11 72 14 [5,4,3,13,1,10,6,8,0,2] [] [] t220130 = true := by
  decide +kernel
def t220129 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220129_ok : checkTreeNode 11 72 14 [5,4,3,0,1,10,6,8,0,2] [13] [] t220129 = true := by
  decide +kernel
def t207327 : CertTree := (.conflictDup 5 7 7 10)
theorem t207327_ok : checkTreeNode 11 72 13 [6,4,3,0,1,8,11,5,12,2] [] [] t207327 = true := by
  decide +kernel
def t207326 : CertTree := (.conflictDup 2 5 6 8)
theorem t207326_ok : checkTreeNode 11 72 13 [6,4,3,12,1,8,11,5,0,2] [] [] t207326 = true := by
  decide +kernel
def t207325 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207325_ok : checkTreeNode 11 72 13 [6,4,3,0,1,8,11,5,0,2] [12] [] t207325 = true := by
  decide +kernel
def t207324 : CertTree := (.branch false t220141 [(3,t220142),(5,t220143)])
theorem t207324_ok : checkTreeNode 11 72 13 [5,4,3,0,1,0,11,10,6,2] [] [] t207324 = true := by
  dsimp only [t207324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220141_ok,t220142_ok,t220143_ok]
  decide +kernel
def t207323 : CertTree := (.branch false t220138 [(3,t220139),(5,t220140)])
theorem t207323_ok : checkTreeNode 11 72 13 [5,4,3,0,1,0,10,11,6,2] [] [] t207323 = true := by
  dsimp only [t207323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220138_ok,t220139_ok,t220140_ok]
  decide +kernel
def t207322 : CertTree := (.branch false t220135 [(3,t220136),(8,t220137)])
theorem t207322_ok : checkTreeNode 11 72 13 [5,4,3,0,1,10,8,6,0,2] [] [] t207322 = true := by
  dsimp only [t207322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220135_ok,t220136_ok,t220137_ok]
  decide +kernel
def t207321 : CertTree := (.branch false t220132 [(3,t220133),(5,t220134)])
theorem t207321_ok : checkTreeNode 11 72 13 [5,4,3,0,1,0,6,11,8,2] [] [] t207321 = true := by
  dsimp only [t207321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220132_ok,t220133_ok,t220134_ok]
  decide +kernel
def t207320 : CertTree := (.branch false t220129 [(3,t220130),(8,t220131)])
theorem t207320_ok : checkTreeNode 11 72 13 [5,4,3,0,1,10,6,8,0,2] [] [] t207320 = true := by
  dsimp only [t207320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220129_ok,t220130_ok,t220131_ok]
  decide +kernel
def t182864 : CertTree := (.conflictDup 0 3 8 10)
theorem t182864_ok : checkTreeNode 11 72 12 [6,4,3,0,1,8,0,5,11,2] [] [] t182864 = true := by
  decide +kernel
def t182863 : CertTree := (.branch false t207325 [(3,t207326),(8,t207327)])
theorem t182863_ok : checkTreeNode 11 72 12 [6,4,3,0,1,8,11,5,0,2] [] [] t182863 = true := by
  dsimp only [t182863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207325_ok,t207326_ok,t207327_ok]
  decide +kernel
def t182862 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182862_ok : checkTreeNode 11 72 12 [6,4,3,11,1,8,0,5,0,2] [] [] t182862 = true := by
  decide +kernel
def t182861 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182861_ok : checkTreeNode 11 72 12 [6,4,3,0,1,8,0,5,0,2] [11] [] t182861 = true := by
  decide +kernel
def t182860 : CertTree := (.advance 0 3 t207324)
theorem t182860_ok : checkTreeNode 11 72 12 [5,4,3,0,1,0,11,10,6,2] [] [] t182860 = true := by
  dsimp only [t182860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207324_ok]
  decide +kernel
def t182859 : CertTree := (.conflictDup 0 3 4 6)
theorem t182859_ok : checkTreeNode 11 72 12 [5,4,3,0,1,11,0,10,6,2] [] [] t182859 = true := by
  decide +kernel
def t182858 : CertTree := (.conflictDup 1 4 7 10)
theorem t182858_ok : checkTreeNode 11 72 12 [5,4,3,11,1,0,0,10,6,2] [] [] t182858 = true := by
  decide +kernel
def t182857 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t182857_ok : checkTreeNode 11 72 12 [5,4,3,0,1,0,0,10,6,2] [11] [] t182857 = true := by
  decide +kernel
def t182856 : CertTree := (.advance 0 3 t207323)
theorem t182856_ok : checkTreeNode 11 72 12 [5,4,3,0,1,0,10,11,6,2] [] [] t182856 = true := by
  dsimp only [t182856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207323_ok]
  decide +kernel
def t182855 : CertTree := (.conflictDup 0 3 4 6)
theorem t182855_ok : checkTreeNode 11 72 12 [5,4,3,0,1,11,10,0,6,2] [] [] t182855 = true := by
  decide +kernel
def t182854 : CertTree := (.conflictDup 0 3 3 5)
theorem t182854_ok : checkTreeNode 11 72 12 [5,4,3,11,1,0,10,0,6,2] [] [] t182854 = true := by
  decide +kernel
def t182853 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182853_ok : checkTreeNode 11 72 12 [5,4,3,0,1,0,10,0,6,2] [11] [] t182853 = true := by
  decide +kernel
def t182852 : CertTree := (.advance 0 3 t207322)
theorem t182852_ok : checkTreeNode 11 72 12 [5,4,3,0,1,10,8,6,0,2] [] [] t182852 = true := by
  dsimp only [t182852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207322_ok]
  decide +kernel
def t182851 : CertTree := (.advance 0 3 t207321)
theorem t182851_ok : checkTreeNode 11 72 12 [5,4,3,0,1,0,6,11,8,2] [] [] t182851 = true := by
  dsimp only [t182851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207321_ok]
  decide +kernel
def t182850 : CertTree := (.conflictDup 0 3 4 6)
theorem t182850_ok : checkTreeNode 11 72 12 [5,4,3,0,1,11,6,0,8,2] [] [] t182850 = true := by
  decide +kernel
def t182849 : CertTree := (.conflictDup 0 3 3 5)
theorem t182849_ok : checkTreeNode 11 72 12 [5,4,3,11,1,0,6,0,8,2] [] [] t182849 = true := by
  decide +kernel
def t182848 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182848_ok : checkTreeNode 11 72 12 [5,4,3,0,1,0,6,0,8,2] [11] [] t182848 = true := by
  decide +kernel
def t182847 : CertTree := (.advance 0 3 t207320)
theorem t182847_ok : checkTreeNode 11 72 12 [5,4,3,0,1,10,6,8,0,2] [] [] t182847 = true := by
  dsimp only [t182847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207320_ok]
  decide +kernel
def t149904 : CertTree := (.conflictDup 0 3 7 9)
theorem t149904_ok : checkTreeNode 11 72 11 [5,6,3,0,1,7,0,4,10,2] [] [] t149904 = true := by
  decide +kernel
def t149903 : CertTree := (.conflictDup 0 3 6 8)
theorem t149903_ok : checkTreeNode 11 72 11 [5,6,3,0,1,7,10,4,0,2] [] [] t149903 = true := by
  decide +kernel
def t149902 : CertTree := (.conflictDup 0 2 3 5)
theorem t149902_ok : checkTreeNode 11 72 11 [5,6,3,10,1,7,0,4,0,2] [] [] t149902 = true := by
  decide +kernel
def t149901 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t149901_ok : checkTreeNode 11 72 11 [5,6,3,0,1,7,0,4,0,2] [10] [] t149901 = true := by
  decide +kernel
def t149900 : CertTree := (.conflictDup 0 3 6 8)
theorem t149900_ok : checkTreeNode 11 72 11 [6,5,3,0,1,0,4,10,7,2] [] [] t149900 = true := by
  decide +kernel
def t149899 : CertTree := (.conflictDup 0 3 5 7)
theorem t149899_ok : checkTreeNode 11 72 11 [6,5,3,0,1,10,4,0,7,2] [] [] t149899 = true := by
  decide +kernel
def t149898 : CertTree := (.conflictDup 0 2 3 5)
theorem t149898_ok : checkTreeNode 11 72 11 [6,5,3,10,1,0,4,0,7,2] [] [] t149898 = true := by
  decide +kernel
def t149897 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149897_ok : checkTreeNode 11 72 11 [6,5,3,0,1,0,4,0,7,2] [10] [] t149897 = true := by
  decide +kernel
def t149896 : CertTree := (.branch false t182861 [(3,t182862),(6,t182863),(8,t182864)])
theorem t149896_ok : checkTreeNode 11 72 11 [6,4,3,0,1,8,0,5,0,2] [] [] t149896 = true := by
  dsimp only [t149896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182861_ok,t182862_ok,t182863_ok,t182864_ok]
  decide +kernel
def t149895 : CertTree := (.branch false t182857 [(3,t182858),(5,t182859),(6,t182860)])
theorem t149895_ok : checkTreeNode 11 72 11 [5,4,3,0,1,0,0,10,6,2] [] [] t149895 = true := by
  dsimp only [t149895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182857_ok,t182858_ok,t182859_ok,t182860_ok]
  decide +kernel
def t149894 : CertTree := (.branch false t182853 [(3,t182854),(5,t182855),(7,t182856)])
theorem t149894_ok : checkTreeNode 11 72 11 [5,4,3,0,1,0,10,0,6,2] [] [] t149894 = true := by
  dsimp only [t149894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182853_ok,t182854_ok,t182855_ok,t182856_ok]
  decide +kernel
def t149893 : CertTree := (.dual 10000 [(909,p 0x2a88e730739468c41862082902),(6364,p 0x2239ce)] [])
theorem t149893_ok : checkTreeNode 11 72 11 [5,4,3,0,1,10,0,0,6,2] [] [] t149893 = true := by
  decide +kernel
def t149892 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t149892_ok : checkTreeNode 11 72 11 [5,4,3,10,1,0,0,0,6,2] [] [] t149892 = true := by
  decide +kernel
def t149891 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t149891_ok : checkTreeNode 11 72 11 [5,4,3,0,1,0,0,0,6,2] [10] [] t149891 = true := by
  decide +kernel
def t149890 : CertTree := (.conflictDup 0 3 8 10)
theorem t149890_ok : checkTreeNode 11 72 11 [5,4,3,0,1,0,8,6,10,2] [] [] t149890 = true := by
  decide +kernel
def t149889 : CertTree := (.advance 4 6 t182852)
theorem t149889_ok : checkTreeNode 11 72 11 [5,4,3,0,1,10,8,6,0,2] [] [] t149889 = true := by
  dsimp only [t149889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182852_ok]
  decide +kernel
def t149888 : CertTree := (.conflictDup 2 5 6 8)
theorem t149888_ok : checkTreeNode 11 72 11 [5,4,3,10,1,0,8,6,0,2] [] [] t149888 = true := by
  decide +kernel
def t149887 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149887_ok : checkTreeNode 11 72 11 [5,4,3,0,1,0,8,6,0,2] [10] [] t149887 = true := by
  decide +kernel
def t149886 : CertTree := (.branch false t182848 [(3,t182849),(5,t182850),(7,t182851)])
theorem t149886_ok : checkTreeNode 11 72 11 [5,4,3,0,1,0,6,0,8,2] [] [] t149886 = true := by
  dsimp only [t149886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182848_ok,t182849_ok,t182850_ok,t182851_ok]
  decide +kernel
def t149885 : CertTree := (.conflictDup 0 3 8 10)
theorem t149885_ok : checkTreeNode 11 72 11 [5,4,3,0,1,0,6,8,10,2] [] [] t149885 = true := by
  decide +kernel
def t149884 : CertTree := (.advance 4 6 t182847)
theorem t149884_ok : checkTreeNode 11 72 11 [5,4,3,0,1,10,6,8,0,2] [] [] t149884 = true := by
  dsimp only [t149884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182847_ok]
  decide +kernel
def t149883 : CertTree := (.conflictDup 2 5 6 8)
theorem t149883_ok : checkTreeNode 11 72 11 [5,4,3,10,1,0,6,8,0,2] [] [] t149883 = true := by
  decide +kernel
def t149882 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t149882_ok : checkTreeNode 11 72 11 [5,4,3,0,1,0,6,8,0,2] [10] [] t149882 = true := by
  decide +kernel
def t110679 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t110679_ok : checkTreeNode 11 72 10 [5,0,3,0,1,6,9,4,8,2] [] [] t110679 = true := by
  decide +kernel
def t110678 : CertTree := (.conflictDup 3 5 8 10)
theorem t110678_ok : checkTreeNode 11 72 10 [5,0,3,9,1,6,0,4,8,2] [] [] t110678 = true := by
  decide +kernel
def t110677 : CertTree := (.conflictDup 0 2 7 10)
theorem t110677_ok : checkTreeNode 11 72 10 [5,9,3,0,1,6,0,4,8,2] [] [] t110677 = true := by
  decide +kernel
def t110676 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110676_ok : checkTreeNode 11 72 10 [5,0,3,0,1,6,0,4,8,2] [9] [] t110676 = true := by
  decide +kernel
def t110675 : CertTree := (.conflictDup 1 3 8 10)
theorem t110675_ok : checkTreeNode 11 72 10 [5,8,3,0,1,6,0,4,9,2] [] [] t110675 = true := by
  decide +kernel
def t110674 : CertTree := (.conflictDup 0 2 6 8)
theorem t110674_ok : checkTreeNode 11 72 10 [5,8,3,0,1,6,9,4,0,2] [] [] t110674 = true := by
  decide +kernel
def t110673 : CertTree := (.conflictDup 0 3 3 6)
theorem t110673_ok : checkTreeNode 11 72 10 [5,8,3,9,1,6,0,4,0,2] [] [] t110673 = true := by
  decide +kernel
def t110672 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t110672_ok : checkTreeNode 11 72 10 [5,8,3,0,1,6,0,4,0,2] [9] [] t110672 = true := by
  decide +kernel
def t110671 : CertTree := (.branch false t149901 [(3,t149902),(6,t149903),(8,t149904)])
theorem t110671_ok : checkTreeNode 11 72 10 [5,6,3,0,1,7,0,4,0,2] [] [] t110671 = true := by
  dsimp only [t110671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149901_ok,t149902_ok,t149903_ok,t149904_ok]
  decide +kernel
def t110670 : CertTree := (.conflictDup 0 2 7 9)
theorem t110670_ok : checkTreeNode 11 72 10 [6,8,3,0,1,0,4,9,5,2] [] [] t110670 = true := by
  decide +kernel
def t110669 : CertTree := (.conflictDup 0 2 4 7)
theorem t110669_ok : checkTreeNode 11 72 10 [6,8,3,0,1,9,4,0,5,2] [] [] t110669 = true := by
  decide +kernel
def t110668 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143188),(1428,p 0x21081a318a)] [])
theorem t110668_ok : checkTreeNode 11 72 10 [6,8,3,9,1,0,4,0,5,2] [] [] t110668 = true := by
  decide +kernel
def t110667 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110667_ok : checkTreeNode 11 72 10 [6,8,3,0,1,0,4,0,5,2] [9] [] t110667 = true := by
  decide +kernel
def t110666 : CertTree := (.branch false t149897 [(3,t149898),(5,t149899),(7,t149900)])
theorem t110666_ok : checkTreeNode 11 72 10 [6,5,3,0,1,0,4,0,7,2] [] [] t110666 = true := by
  dsimp only [t110666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149897_ok,t149898_ok,t149899_ok,t149900_ok]
  decide +kernel
def t110665 : CertTree := (.conflictDup 0 3 7 9)
theorem t110665_ok : checkTreeNode 11 72 10 [5,7,3,0,1,0,4,9,6,2] [] [] t110665 = true := by
  decide +kernel
def t110664 : CertTree := (.conflictDup 1 3 4 6)
theorem t110664_ok : checkTreeNode 11 72 10 [5,7,3,0,1,9,4,0,6,2] [] [] t110664 = true := by
  decide +kernel
def t110663 : CertTree := (.conflictDup 1 3 3 5)
theorem t110663_ok : checkTreeNode 11 72 10 [5,7,3,9,1,0,4,0,6,2] [] [] t110663 = true := by
  decide +kernel
def t110662 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110662_ok : checkTreeNode 11 72 10 [5,7,3,0,1,0,4,0,6,2] [9] [] t110662 = true := by
  decide +kernel
def t110661 : CertTree := (.advance 0 2 t149896)
theorem t110661_ok : checkTreeNode 11 72 10 [6,4,3,0,1,8,0,5,0,2] [] [] t110661 = true := by
  dsimp only [t110661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149896_ok]
  decide +kernel
def t110660 : CertTree := (.branch false t149891 [(3,t149892),(5,t149893),(6,t149894),(7,t149895)])
theorem t110660_ok : checkTreeNode 11 72 10 [5,4,3,0,1,0,0,0,6,2] [] [] t110660 = true := by
  dsimp only [t110660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149891_ok,t149892_ok,t149893_ok,t149894_ok,t149895_ok]
  decide +kernel
def t110659 : CertTree := (.branch false t149887 [(3,t149888),(5,t149889),(8,t149890)])
theorem t110659_ok : checkTreeNode 11 72 10 [5,4,3,0,1,0,8,6,0,2] [] [] t110659 = true := by
  dsimp only [t110659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149887_ok,t149888_ok,t149889_ok,t149890_ok]
  decide +kernel
def t110658 : CertTree := (.advance 8 10 t149886)
theorem t110658_ok : checkTreeNode 11 72 10 [5,4,3,0,1,0,6,0,8,2] [] [] t110658 = true := by
  dsimp only [t110658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149886_ok]
  decide +kernel
def t110657 : CertTree := (.branch false t149882 [(3,t149883),(5,t149884),(8,t149885)])
theorem t110657_ok : checkTreeNode 11 72 10 [5,4,3,0,1,0,6,8,0,2] [] [] t110657 = true := by
  dsimp only [t110657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149882_ok,t149883_ok,t149884_ok,t149885_ok]
  decide +kernel
def t70966 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70966_ok : checkTreeNode 11 72 9 [6,0,3,0,1,0,8,4,5,2] [] [] t70966 = true := by
  decide +kernel
def t70965 : CertTree := (.conflictDup 4 6 7 9)
theorem t70965_ok : checkTreeNode 11 72 9 [6,0,3,0,1,8,0,4,5,2] [] [] t70965 = true := by
  decide +kernel
def t70964 : CertTree := (.conflictDup 2 4 7 10)
theorem t70964_ok : checkTreeNode 11 72 9 [6,0,3,8,1,0,0,4,5,2] [] [] t70964 = true := by
  decide +kernel
def t70963 : CertTree := (.conflictDup 1 3 7 10)
theorem t70963_ok : checkTreeNode 11 72 9 [6,8,3,0,1,0,0,4,5,2] [] [] t70963 = true := by
  decide +kernel
def t70962 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70962_ok : checkTreeNode 11 72 9 [6,0,3,0,1,0,0,4,5,2] [8] [] t70962 = true := by
  decide +kernel
def t70961 : CertTree := (.branch false t110676 [(1,t110677),(3,t110678),(6,t110679)])
theorem t70961_ok : checkTreeNode 11 72 9 [5,0,3,0,1,6,0,4,8,2] [] [] t70961 = true := by
  dsimp only [t70961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110676_ok,t110677_ok,t110678_ok,t110679_ok]
  decide +kernel
def t70960 : CertTree := (.dual 5 [(1,p 0x15292812938d14830e1882)] [])
theorem t70960_ok : checkTreeNode 11 72 9 [5,0,3,0,1,6,8,4,0,2] [] [] t70960 = true := by
  decide +kernel
def t70959 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t70959_ok : checkTreeNode 11 72 9 [5,0,3,8,1,6,0,4,0,2] [] [] t70959 = true := by
  decide +kernel
def t70958 : CertTree := (.branch false t110672 [(3,t110673),(6,t110674),(8,t110675)])
theorem t70958_ok : checkTreeNode 11 72 9 [5,8,3,0,1,6,0,4,0,2] [] [] t70958 = true := by
  dsimp only [t70958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110672_ok,t110673_ok,t110674_ok,t110675_ok]
  decide +kernel
def t70957 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70957_ok : checkTreeNode 11 72 9 [5,0,3,0,1,6,0,4,0,2] [8] [] t70957 = true := by
  decide +kernel
def t70956 : CertTree := (.advance 1 3 t110671)
theorem t70956_ok : checkTreeNode 11 72 9 [5,6,3,0,1,7,0,4,0,2] [] [] t70956 = true := by
  dsimp only [t70956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110671_ok]
  decide +kernel
def t70955 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70955_ok : checkTreeNode 11 72 9 [6,0,3,0,1,0,4,8,5,2] [] [] t70955 = true := by
  decide +kernel
def t70954 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70954_ok : checkTreeNode 11 72 9 [6,0,3,0,1,8,4,0,5,2] [] [] t70954 = true := by
  decide +kernel
def t70953 : CertTree := (.dual 6 [(1,p 0x2a520e3c7314318818c3161882)] [])
theorem t70953_ok : checkTreeNode 11 72 9 [6,0,3,8,1,0,4,0,5,2] [] [] t70953 = true := by
  decide +kernel
def t70952 : CertTree := (.branch false t110667 [(3,t110668),(5,t110669),(7,t110670)])
theorem t70952_ok : checkTreeNode 11 72 9 [6,8,3,0,1,0,4,0,5,2] [] [] t70952 = true := by
  dsimp only [t70952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110667_ok,t110668_ok,t110669_ok,t110670_ok]
  decide +kernel
def t70951 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70951_ok : checkTreeNode 11 72 9 [6,0,3,0,1,0,4,0,5,2] [8] [] t70951 = true := by
  decide +kernel
def t70950 : CertTree := (.advance 8 10 t110666)
theorem t70950_ok : checkTreeNode 11 72 9 [6,5,3,0,1,0,4,0,7,2] [] [] t70950 = true := by
  dsimp only [t70950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110666_ok]
  decide +kernel
def t70949 : CertTree := (.branch false t110662 [(3,t110663),(5,t110664),(7,t110665)])
theorem t70949_ok : checkTreeNode 11 72 9 [5,7,3,0,1,0,4,0,6,2] [] [] t70949 = true := by
  dsimp only [t70949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110662_ok,t110663_ok,t110664_ok,t110665_ok]
  decide +kernel
def t70948 : CertTree := (.conflictDup 0 2 8 10)
theorem t70948_ok : checkTreeNode 11 72 9 [6,4,3,0,1,0,0,5,8,2] [] [] t70948 = true := by
  decide +kernel
def t70947 : CertTree := (.conflictDup 0 3 6 8)
theorem t70947_ok : checkTreeNode 11 72 9 [6,4,3,0,1,0,8,5,0,2] [] [] t70947 = true := by
  decide +kernel
def t70946 : CertTree := (.advance 4 6 t110661)
theorem t70946_ok : checkTreeNode 11 72 9 [6,4,3,0,1,8,0,5,0,2] [] [] t70946 = true := by
  dsimp only [t70946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110661_ok]
  decide +kernel
def t70945 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t70945_ok : checkTreeNode 11 72 9 [6,4,3,8,1,0,0,5,0,2] [] [] t70945 = true := by
  decide +kernel
def t70944 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t70944_ok : checkTreeNode 11 72 9 [6,4,3,0,1,0,0,5,0,2] [8] [] t70944 = true := by
  decide +kernel
def t70943 : CertTree := (.conflictDup 0 2 8 10)
theorem t70943_ok : checkTreeNode 11 72 9 [6,4,3,0,1,0,5,0,8,2] [] [] t70943 = true := by
  decide +kernel
def t70942 : CertTree := (.conflictDup 0 3 6 8)
theorem t70942_ok : checkTreeNode 11 72 9 [6,4,3,0,1,0,5,8,0,2] [] [] t70942 = true := by
  decide +kernel
def t70941 : CertTree := (.conflictDup 0 3 5 7)
theorem t70941_ok : checkTreeNode 11 72 9 [6,4,3,0,1,8,5,0,0,2] [] [] t70941 = true := by
  decide +kernel
def t70940 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t70940_ok : checkTreeNode 11 72 9 [6,4,3,8,1,0,5,0,0,2] [] [] t70940 = true := by
  decide +kernel
def t70939 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t70939_ok : checkTreeNode 11 72 9 [6,4,3,0,1,0,5,0,0,2] [8] [] t70939 = true := by
  decide +kernel
def t70938 : CertTree := (.advance 0 2 t110660)
theorem t70938_ok : checkTreeNode 11 72 9 [5,4,3,0,1,0,0,0,6,2] [] [] t70938 = true := by
  dsimp only [t70938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110660_ok]
  decide +kernel
def t70937 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t70937_ok : checkTreeNode 11 72 9 [5,4,3,0,1,0,0,6,8,2] [] [] t70937 = true := by
  decide +kernel
def t70936 : CertTree := (.advance 0 2 t110659)
theorem t70936_ok : checkTreeNode 11 72 9 [5,4,3,0,1,0,8,6,0,2] [] [] t70936 = true := by
  dsimp only [t70936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110659_ok]
  decide +kernel
def t70935 : CertTree := (.conflictDup 0 2 4 6)
theorem t70935_ok : checkTreeNode 11 72 9 [5,4,3,0,1,8,0,6,0,2] [] [] t70935 = true := by
  decide +kernel
def t70934 : CertTree := (.conflictDup 0 2 3 5)
theorem t70934_ok : checkTreeNode 11 72 9 [5,4,3,8,1,0,0,6,0,2] [] [] t70934 = true := by
  decide +kernel
def t70933 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t70933_ok : checkTreeNode 11 72 9 [5,4,3,0,1,0,0,6,0,2] [8] [] t70933 = true := by
  decide +kernel
def t70932 : CertTree := (.advance 0 2 t110658)
theorem t70932_ok : checkTreeNode 11 72 9 [5,4,3,0,1,0,6,0,8,2] [] [] t70932 = true := by
  dsimp only [t70932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110658_ok]
  decide +kernel
def t70931 : CertTree := (.advance 0 2 t110657)
theorem t70931_ok : checkTreeNode 11 72 9 [5,4,3,0,1,0,6,8,0,2] [] [] t70931 = true := by
  dsimp only [t70931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110657_ok]
  decide +kernel
def t70930 : CertTree := (.conflictDup 0 2 4 6)
theorem t70930_ok : checkTreeNode 11 72 9 [5,4,3,0,1,8,6,0,0,2] [] [] t70930 = true := by
  decide +kernel
def t70929 : CertTree := (.conflictDup 0 2 3 5)
theorem t70929_ok : checkTreeNode 11 72 9 [5,4,3,8,1,0,6,0,0,2] [] [] t70929 = true := by
  decide +kernel
def t70928 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t70928_ok : checkTreeNode 11 72 9 [5,4,3,0,1,0,6,0,0,2] [8] [] t70928 = true := by
  decide +kernel
def t39013 : CertTree := (.branch false t70962 [(1,t70963),(3,t70964),(5,t70965),(6,t70966)])
theorem t39013_ok : checkTreeNode 11 72 8 [6,0,3,0,1,0,0,4,5,2] [] [] t39013 = true := by
  dsimp only [t39013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70962_ok,t70963_ok,t70964_ok,t70965_ok,t70966_ok]
  decide +kernel
def t39012 : CertTree := (.conflictDup 0 2 7 9)
theorem t39012_ok : checkTreeNode 11 72 8 [6,5,3,0,1,0,0,4,7,2] [] [] t39012 = true := by
  decide +kernel
def t39011 : CertTree := (.conflictDup 0 2 6 8)
theorem t39011_ok : checkTreeNode 11 72 8 [6,5,3,0,1,0,7,4,0,2] [] [] t39011 = true := by
  decide +kernel
def t39010 : CertTree := (.conflictDup 1 3 4 6)
theorem t39010_ok : checkTreeNode 11 72 8 [6,5,3,0,1,7,0,4,0,2] [] [] t39010 = true := by
  decide +kernel
def t39009 : CertTree := (.conflictDup 1 3 3 5)
theorem t39009_ok : checkTreeNode 11 72 8 [6,5,3,7,1,0,0,4,0,2] [] [] t39009 = true := by
  decide +kernel
def t39008 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t39008_ok : checkTreeNode 11 72 8 [6,5,3,0,1,0,0,4,0,2] [7] [] t39008 = true := by
  decide +kernel
def t39007 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t39007_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,7,4,6,2] [] [] t39007 = true := by
  decide +kernel
def t39006 : CertTree := (.conflictDup 4 6 8 10)
theorem t39006_ok : checkTreeNode 11 72 8 [5,0,3,0,1,7,0,4,6,2] [] [] t39006 = true := by
  decide +kernel
def t39005 : CertTree := (.conflictDup 3 5 8 10)
theorem t39005_ok : checkTreeNode 11 72 8 [5,0,3,7,1,0,0,4,6,2] [] [] t39005 = true := by
  decide +kernel
def t39004 : CertTree := (.conflictDup 0 2 7 10)
theorem t39004_ok : checkTreeNode 11 72 8 [5,7,3,0,1,0,0,4,6,2] [] [] t39004 = true := by
  decide +kernel
def t39003 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t39003_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,0,4,6,2] [7] [] t39003 = true := by
  decide +kernel
def t39002 : CertTree := (.branch false t70957 [(1,t70958),(3,t70959),(6,t70960),(8,t70961)])
theorem t39002_ok : checkTreeNode 11 72 8 [5,0,3,0,1,6,0,4,0,2] [] [] t39002 = true := by
  dsimp only [t39002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70957_ok,t70958_ok,t70959_ok,t70960_ok,t70961_ok]
  decide +kernel
def t39001 : CertTree := (.conflictDup 1 3 8 10)
theorem t39001_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,0,4,7,2] [] [] t39001 = true := by
  decide +kernel
def t39000 : CertTree := (.conflictDup 0 2 6 8)
theorem t39000_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,7,4,0,2] [] [] t39000 = true := by
  decide +kernel
def t38999 : CertTree := (.advance 4 6 t70956)
theorem t38999_ok : checkTreeNode 11 72 8 [5,6,3,0,1,7,0,4,0,2] [] [] t38999 = true := by
  dsimp only [t38999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70956_ok]
  decide +kernel
def t38998 : CertTree := (.conflictDup 0 2 2 5)
theorem t38998_ok : checkTreeNode 11 72 8 [5,6,3,7,1,0,0,4,0,2] [] [] t38998 = true := by
  decide +kernel
def t38997 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38997_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,0,4,0,2] [7] [] t38997 = true := by
  decide +kernel
def t38996 : CertTree := (.branch false t70951 [(1,t70952),(3,t70953),(5,t70954),(7,t70955)])
theorem t38996_ok : checkTreeNode 11 72 8 [6,0,3,0,1,0,4,0,5,2] [] [] t38996 = true := by
  dsimp only [t38996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70951_ok,t70952_ok,t70953_ok,t70954_ok,t70955_ok]
  decide +kernel
def t38995 : CertTree := (.advance 1 3 t70950)
theorem t38995_ok : checkTreeNode 11 72 8 [6,5,3,0,1,0,4,0,7,2] [] [] t38995 = true := by
  dsimp only [t38995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70950_ok]
  decide +kernel
def t38994 : CertTree := (.conflictDup 0 2 6 8)
theorem t38994_ok : checkTreeNode 11 72 8 [6,5,3,0,1,0,4,7,0,2] [] [] t38994 = true := by
  decide +kernel
def t38993 : CertTree := (.conflictDup 0 2 5 7)
theorem t38993_ok : checkTreeNode 11 72 8 [6,5,3,0,1,7,4,0,0,2] [] [] t38993 = true := by
  decide +kernel
def t38992 : CertTree := (.conflictDup 1 3 3 5)
theorem t38992_ok : checkTreeNode 11 72 8 [6,5,3,7,1,0,4,0,0,2] [] [] t38992 = true := by
  decide +kernel
def t38991 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38991_ok : checkTreeNode 11 72 8 [6,5,3,0,1,0,4,0,0,2] [7] [] t38991 = true := by
  decide +kernel
def t38990 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38990_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,4,7,6,2] [] [] t38990 = true := by
  decide +kernel
def t38989 : CertTree := (.conflictDup 4 6 8 10)
theorem t38989_ok : checkTreeNode 11 72 8 [5,0,3,0,1,7,4,0,6,2] [] [] t38989 = true := by
  decide +kernel
def t38988 : CertTree := (.conflictDup 3 5 8 10)
theorem t38988_ok : checkTreeNode 11 72 8 [5,0,3,7,1,0,4,0,6,2] [] [] t38988 = true := by
  decide +kernel
def t38987 : CertTree := (.advance 8 10 t70949)
theorem t38987_ok : checkTreeNode 11 72 8 [5,7,3,0,1,0,4,0,6,2] [] [] t38987 = true := by
  dsimp only [t38987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70949_ok]
  decide +kernel
def t38986 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38986_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,4,0,6,2] [7] [] t38986 = true := by
  decide +kernel
def t38985 : CertTree := (.conflictDup 1 3 8 10)
theorem t38985_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,4,0,7,2] [] [] t38985 = true := by
  decide +kernel
def t38984 : CertTree := (.conflictDup 0 2 6 8)
theorem t38984_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,4,7,0,2] [] [] t38984 = true := by
  decide +kernel
def t38983 : CertTree := (.conflictDup 0 2 5 7)
theorem t38983_ok : checkTreeNode 11 72 8 [5,6,3,0,1,7,4,0,0,2] [] [] t38983 = true := by
  decide +kernel
def t38982 : CertTree := (.conflictDup 0 2 2 5)
theorem t38982_ok : checkTreeNode 11 72 8 [5,6,3,7,1,0,4,0,0,2] [] [] t38982 = true := by
  decide +kernel
def t38981 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38981_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,4,0,0,2] [7] [] t38981 = true := by
  decide +kernel
def t38980 : CertTree := (.branch false t70944 [(3,t70945),(5,t70946),(6,t70947),(8,t70948)])
theorem t38980_ok : checkTreeNode 11 72 8 [6,4,3,0,1,0,0,5,0,2] [] [] t38980 = true := by
  dsimp only [t38980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70944_ok,t70945_ok,t70946_ok,t70947_ok,t70948_ok]
  decide +kernel
def t38979 : CertTree := (.branch false t70939 [(3,t70940),(5,t70941),(7,t70942),(8,t70943)])
theorem t38979_ok : checkTreeNode 11 72 8 [6,4,3,0,1,0,5,0,0,2] [] [] t38979 = true := by
  dsimp only [t38979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70939_ok,t70940_ok,t70941_ok,t70942_ok,t70943_ok]
  decide +kernel
def t38978 : CertTree := (.advance 8 10 t70938)
theorem t38978_ok : checkTreeNode 11 72 8 [5,4,3,0,1,0,0,0,6,2] [] [] t38978 = true := by
  dsimp only [t38978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70938_ok]
  decide +kernel
def t38977 : CertTree := (.branch false t70933 [(3,t70934),(5,t70935),(6,t70936),(8,t70937)])
theorem t38977_ok : checkTreeNode 11 72 8 [5,4,3,0,1,0,0,6,0,2] [] [] t38977 = true := by
  dsimp only [t38977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70933_ok,t70934_ok,t70935_ok,t70936_ok,t70937_ok]
  decide +kernel
def t38976 : CertTree := (.branch false t70928 [(3,t70929),(5,t70930),(7,t70931),(8,t70932)])
theorem t38976_ok : checkTreeNode 11 72 8 [5,4,3,0,1,0,6,0,0,2] [] [] t38976 = true := by
  dsimp only [t38976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70928_ok,t70929_ok,t70930_ok,t70931_ok,t70932_ok]
  decide +kernel
def t18800 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18800_ok : checkTreeNode 11 72 7 [0,0,3,0,1,0,6,4,5,2] [] [] t18800 = true := by
  decide +kernel
def t18799 : CertTree := (.conflictDup 4 6 8 10)
theorem t18799_ok : checkTreeNode 11 72 7 [0,0,3,0,1,6,0,4,5,2] [] [] t18799 = true := by
  decide +kernel
def t18798 : CertTree := (.conflictDup 3 5 8 10)
theorem t18798_ok : checkTreeNode 11 72 7 [0,0,3,6,1,0,0,4,5,2] [] [] t18798 = true := by
  decide +kernel
def t18797 : CertTree := (.conflictDup 1 3 7 9)
theorem t18797_ok : checkTreeNode 11 72 7 [0,6,3,0,1,0,0,4,5,2] [] [] t18797 = true := by
  decide +kernel
def t18796 : CertTree := (.advance 8 10 t39013)
theorem t18796_ok : checkTreeNode 11 72 7 [6,0,3,0,1,0,0,4,5,2] [] [] t18796 = true := by
  dsimp only [t18796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39013_ok]
  decide +kernel
def t18795 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t18795_ok : checkTreeNode 11 72 7 [0,0,3,0,1,0,0,4,5,2] [6] [] t18795 = true := by
  decide +kernel
def t18794 : CertTree := (.conflictDup 1 3 8 10)
theorem t18794_ok : checkTreeNode 11 72 7 [0,5,3,0,1,0,0,4,6,2] [] [] t18794 = true := by
  decide +kernel
def t18793 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t18793_ok : checkTreeNode 11 72 7 [0,5,3,0,1,0,6,4,0,2] [] [] t18793 = true := by
  decide +kernel
def t18792 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c830c410d),(715,p 0xa929407),(3571,p 0x3)] [])
theorem t18792_ok : checkTreeNode 11 72 7 [0,5,3,0,1,6,0,4,0,2] [] [] t18792 = true := by
  decide +kernel
def t18791 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t18791_ok : checkTreeNode 11 72 7 [0,5,3,6,1,0,0,4,0,2] [] [] t18791 = true := by
  decide +kernel
def t18790 : CertTree := (.branch false t39008 [(3,t39009),(5,t39010),(6,t39011),(8,t39012)])
theorem t18790_ok : checkTreeNode 11 72 7 [6,5,3,0,1,0,0,4,0,2] [] [] t18790 = true := by
  dsimp only [t18790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39008_ok,t39009_ok,t39010_ok,t39011_ok,t39012_ok]
  decide +kernel
def t18789 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t18789_ok : checkTreeNode 11 72 7 [0,5,3,0,1,0,0,4,0,2] [6] [] t18789 = true := by
  decide +kernel
def t18788 : CertTree := (.branch false t39003 [(1,t39004),(3,t39005),(5,t39006),(6,t39007)])
theorem t18788_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,0,4,6,2] [] [] t18788 = true := by
  dsimp only [t18788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39003_ok,t39004_ok,t39005_ok,t39006_ok,t39007_ok]
  decide +kernel
def t18787 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18787_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,6,4,0,2] [] [] t18787 = true := by
  decide +kernel
def t18786 : CertTree := (.advance 4 6 t39002)
theorem t18786_ok : checkTreeNode 11 72 7 [5,0,3,0,1,6,0,4,0,2] [] [] t18786 = true := by
  dsimp only [t18786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39002_ok]
  decide +kernel
def t18785 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18785_ok : checkTreeNode 11 72 7 [5,0,3,6,1,0,0,4,0,2] [] [] t18785 = true := by
  decide +kernel
def t18784 : CertTree := (.branch false t38997 [(3,t38998),(5,t38999),(6,t39000),(8,t39001)])
theorem t18784_ok : checkTreeNode 11 72 7 [5,6,3,0,1,0,0,4,0,2] [] [] t18784 = true := by
  dsimp only [t18784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38997_ok,t38998_ok,t38999_ok,t39000_ok,t39001_ok]
  decide +kernel
def t18783 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18783_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,0,4,0,2] [6] [] t18783 = true := by
  decide +kernel
def t18782 : CertTree := (.dual 10003 [(417,p 0x1528c51e390634b),(416,p 0xf1cc51a29062c7),(417,p 0xf1cc51629061c7),(2083,p 0x143)] [])
theorem t18782_ok : checkTreeNode 11 72 7 [0,0,3,0,1,0,4,6,5,2] [] [] t18782 = true := by
  decide +kernel
def t18781 : CertTree := (.conflictDup 4 6 8 10)
theorem t18781_ok : checkTreeNode 11 72 7 [0,0,3,0,1,6,4,0,5,2] [] [] t18781 = true := by
  decide +kernel
def t18780 : CertTree := (.conflictDup 3 5 8 10)
theorem t18780_ok : checkTreeNode 11 72 7 [0,0,3,6,1,0,4,0,5,2] [] [] t18780 = true := by
  decide +kernel
def t18779 : CertTree := (.dual 9999 [(476,p 0x54a41ca94628f1c830c410b),(476,p 0x54a41c78e628b14830a4107),(238,p 0x2a520e3c731458a4187),(5477,p 0x3)] [])
theorem t18779_ok : checkTreeNode 11 72 7 [0,6,3,0,1,0,4,0,5,2] [] [] t18779 = true := by
  decide +kernel
def t18778 : CertTree := (.advance 8 10 t38996)
theorem t18778_ok : checkTreeNode 11 72 7 [6,0,3,0,1,0,4,0,5,2] [] [] t18778 = true := by
  dsimp only [t18778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38996_ok]
  decide +kernel
def t18777 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18777_ok : checkTreeNode 11 72 7 [0,0,3,0,1,0,4,0,5,2] [6] [] t18777 = true := by
  decide +kernel
def t18776 : CertTree := (.conflictDup 1 3 8 10)
theorem t18776_ok : checkTreeNode 11 72 7 [0,5,3,0,1,0,4,0,6,2] [] [] t18776 = true := by
  decide +kernel
def t18775 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t18775_ok : checkTreeNode 11 72 7 [0,5,3,0,1,0,4,6,0,2] [] [] t18775 = true := by
  decide +kernel
def t18774 : CertTree := (.dual 9998 [(714,p 0xaaa520e290614828f1c830c410d),(1429,p 0xa908405)] [])
theorem t18774_ok : checkTreeNode 11 72 7 [0,5,3,0,1,6,4,0,0,2] [] [] t18774 = true := by
  decide +kernel
def t18773 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t18773_ok : checkTreeNode 11 72 7 [0,5,3,6,1,0,4,0,0,2] [] [] t18773 = true := by
  decide +kernel
def t18772 : CertTree := (.branch false t38991 [(3,t38992),(5,t38993),(7,t38994),(8,t38995)])
theorem t18772_ok : checkTreeNode 11 72 7 [6,5,3,0,1,0,4,0,0,2] [] [] t18772 = true := by
  dsimp only [t18772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38991_ok,t38992_ok,t38993_ok,t38994_ok,t38995_ok]
  decide +kernel
def t18771 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18771_ok : checkTreeNode 11 72 7 [0,5,3,0,1,0,4,0,0,2] [6] [] t18771 = true := by
  decide +kernel
def t18770 : CertTree := (.branch false t38986 [(1,t38987),(3,t38988),(5,t38989),(7,t38990)])
theorem t18770_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,4,0,6,2] [] [] t18770 = true := by
  dsimp only [t18770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38986_ok,t38987_ok,t38988_ok,t38989_ok,t38990_ok]
  decide +kernel
def t18769 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18769_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,4,6,0,2] [] [] t18769 = true := by
  decide +kernel
def t18768 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18768_ok : checkTreeNode 11 72 7 [5,0,3,0,1,6,4,0,0,2] [] [] t18768 = true := by
  decide +kernel
def t18767 : CertTree := (.dual 16 [(1,p 0xaaa520e448314398818c3162882),(1,p 0xaaa520e3c7314398818c3162882),(1,p 0xaa2420e)] [])
theorem t18767_ok : checkTreeNode 11 72 7 [5,0,3,6,1,0,4,0,0,2] [] [] t18767 = true := by
  decide +kernel
def t18766 : CertTree := (.branch false t38981 [(3,t38982),(5,t38983),(7,t38984),(8,t38985)])
theorem t18766_ok : checkTreeNode 11 72 7 [5,6,3,0,1,0,4,0,0,2] [] [] t18766 = true := by
  dsimp only [t18766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38981_ok,t38982_ok,t38983_ok,t38984_ok,t38985_ok]
  decide +kernel
def t18765 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18765_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,4,0,0,2] [6] [] t18765 = true := by
  decide +kernel
def t18764 : CertTree := (.dual 10001 [(667,p 0x2a890628d14830a410b),(666,p 0x2678e628b14830a4107),(1334,p 0x1e68c6287),(666,p 0x3)] [])
theorem t18764_ok : checkTreeNode 11 72 7 [0,4,3,0,1,0,0,5,6,2] [] [] t18764 = true := by
  decide +kernel
def t18763 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t18763_ok : checkTreeNode 11 72 7 [0,4,3,0,1,0,6,5,0,2] [] [] t18763 = true := by
  decide +kernel
def t18762 : CertTree := (.conflictDup 1 3 4 6)
theorem t18762_ok : checkTreeNode 11 72 7 [0,4,3,0,1,6,0,5,0,2] [] [] t18762 = true := by
  decide +kernel
def t18761 : CertTree := (.conflictDup 1 3 3 5)
theorem t18761_ok : checkTreeNode 11 72 7 [0,4,3,6,1,0,0,5,0,2] [] [] t18761 = true := by
  decide +kernel
def t18760 : CertTree := (.advance 1 3 t38980)
theorem t18760_ok : checkTreeNode 11 72 7 [6,4,3,0,1,0,0,5,0,2] [] [] t18760 = true := by
  dsimp only [t18760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38980_ok]
  decide +kernel
def t18759 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t18759_ok : checkTreeNode 11 72 7 [0,4,3,0,1,0,0,5,0,2] [6] [] t18759 = true := by
  decide +kernel
def t18758 : CertTree := (.dual 10003 [(385,p 0x54a41ca94628f1c830c410b),(384,p 0x54a41c890628d14830a4107),(385,p 0x54a41c78e628b14830a4107),(5769,p 0x3)] [])
theorem t18758_ok : checkTreeNode 11 72 7 [0,4,3,0,1,0,5,0,6,2] [] [] t18758 = true := by
  decide +kernel
def t18757 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t18757_ok : checkTreeNode 11 72 7 [0,4,3,0,1,0,5,6,0,2] [] [] t18757 = true := by
  decide +kernel
def t18756 : CertTree := (.conflictDup 1 3 4 6)
theorem t18756_ok : checkTreeNode 11 72 7 [0,4,3,0,1,6,5,0,0,2] [] [] t18756 = true := by
  decide +kernel
def t18755 : CertTree := (.conflictDup 1 3 3 5)
theorem t18755_ok : checkTreeNode 11 72 7 [0,4,3,6,1,0,5,0,0,2] [] [] t18755 = true := by
  decide +kernel
def t18754 : CertTree := (.advance 1 3 t38979)
theorem t18754_ok : checkTreeNode 11 72 7 [6,4,3,0,1,0,5,0,0,2] [] [] t18754 = true := by
  dsimp only [t18754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38979_ok]
  decide +kernel
def t18753 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18753_ok : checkTreeNode 11 72 7 [0,4,3,0,1,0,5,0,0,2] [6] [] t18753 = true := by
  decide +kernel
def t18752 : CertTree := (.advance 1 3 t38978)
theorem t18752_ok : checkTreeNode 11 72 7 [5,4,3,0,1,0,0,0,6,2] [] [] t18752 = true := by
  dsimp only [t18752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38978_ok]
  decide +kernel
def t18751 : CertTree := (.advance 1 3 t38977)
theorem t18751_ok : checkTreeNode 11 72 7 [5,4,3,0,1,0,0,6,0,2] [] [] t18751 = true := by
  dsimp only [t18751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38977_ok]
  decide +kernel
def t18750 : CertTree := (.advance 1 3 t38976)
theorem t18750_ok : checkTreeNode 11 72 7 [5,4,3,0,1,0,6,0,0,2] [] [] t18750 = true := by
  dsimp only [t18750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38976_ok]
  decide +kernel
def t18749 : CertTree := (.conflictDup 1 3 4 6)
theorem t18749_ok : checkTreeNode 11 72 7 [5,4,3,0,1,6,0,0,0,2] [] [] t18749 = true := by
  decide +kernel
def t18748 : CertTree := (.conflictDup 1 3 3 5)
theorem t18748_ok : checkTreeNode 11 72 7 [5,4,3,6,1,0,0,0,0,2] [] [] t18748 = true := by
  decide +kernel
def t18747 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t18747_ok : checkTreeNode 11 72 7 [5,4,3,0,1,0,0,0,0,2] [6] [] t18747 = true := by
  decide +kernel
def t6842 : CertTree := (.branch false t18795 [(0,t18796),(1,t18797),(3,t18798),(5,t18799),(6,t18800)])
theorem t6842_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,0,4,5,2] [] [] t6842 = true := by
  dsimp only [t6842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18795_ok,t18796_ok,t18797_ok,t18798_ok,t18799_ok,t18800_ok]
  decide +kernel
def t6841 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6841_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,5,4,0,2] [] [] t6841 = true := by
  decide +kernel
def t6840 : CertTree := (.dual 10002 [(526,p 0x1529282a51cc28e51a310634b),(527,p 0x1529282641cc20e51a31062c7),(1052,p 0x52521c3),(4737,p 0x3)] [])
theorem t6840_ok : checkTreeNode 11 72 6 [0,0,3,0,1,5,0,4,0,2] [] [] t6840 = true := by
  decide +kernel
def t6839 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t6839_ok : checkTreeNode 11 72 6 [0,0,3,5,1,0,0,4,0,2] [] [] t6839 = true := by
  decide +kernel
def t6838 : CertTree := (.branch false t18789 [(0,t18790),(3,t18791),(5,t18792),(6,t18793),(8,t18794)])
theorem t6838_ok : checkTreeNode 11 72 6 [0,5,3,0,1,0,0,4,0,2] [] [] t6838 = true := by
  dsimp only [t6838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18789_ok,t18790_ok,t18791_ok,t18792_ok,t18793_ok,t18794_ok]
  decide +kernel
def t6837 : CertTree := (.branch false t18783 [(1,t18784),(3,t18785),(5,t18786),(6,t18787),(8,t18788)])
theorem t6837_ok : checkTreeNode 11 72 6 [5,0,3,0,1,0,0,4,0,2] [] [] t6837 = true := by
  dsimp only [t6837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18783_ok,t18784_ok,t18785_ok,t18786_ok,t18787_ok,t18788_ok]
  decide +kernel
def t6836 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t6836_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,0,4,0,2] [5] [] t6836 = true := by
  decide +kernel
def t6835 : CertTree := (.branch false t18777 [(0,t18778),(1,t18779),(3,t18780),(5,t18781),(7,t18782)])
theorem t6835_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,4,0,5,2] [] [] t6835 = true := by
  dsimp only [t6835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18777_ok,t18778_ok,t18779_ok,t18780_ok,t18781_ok,t18782_ok]
  decide +kernel
def t6834 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6834_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,4,5,0,2] [] [] t6834 = true := by
  decide +kernel
def t6833 : CertTree := (.dual 10000 [(714,p 0x1554a41c520c29051e390634d),(715,p 0x2a4a101c7),(3571,p 0x3)] [])
theorem t6833_ok : checkTreeNode 11 72 6 [0,0,3,0,1,5,4,0,0,2] [] [] t6833 = true := by
  decide +kernel
def t6832 : CertTree := (.dual 9999 [(833,p 0x1554a41c98e628631031862c9),(417,p 0x1554941c88c62863103186249),(208,p 0x55521071e318a249),(209,p 0xa4a4318c1c3),(416,p 0x149483),(3542,p 0x3)] [])
theorem t6832_ok : checkTreeNode 11 72 6 [0,0,3,5,1,0,4,0,0,2] [] [] t6832 = true := by
  decide +kernel
def t6831 : CertTree := (.branch false t18771 [(0,t18772),(3,t18773),(5,t18774),(7,t18775),(8,t18776)])
theorem t6831_ok : checkTreeNode 11 72 6 [0,5,3,0,1,0,4,0,0,2] [] [] t6831 = true := by
  dsimp only [t6831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18771_ok,t18772_ok,t18773_ok,t18774_ok,t18775_ok,t18776_ok]
  decide +kernel
def t6830 : CertTree := (.branch false t18765 [(1,t18766),(3,t18767),(5,t18768),(7,t18769),(8,t18770)])
theorem t6830_ok : checkTreeNode 11 72 6 [5,0,3,0,1,0,4,0,0,2] [] [] t6830 = true := by
  dsimp only [t6830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18765_ok,t18766_ok,t18767_ok,t18768_ok,t18769_ok,t18770_ok]
  decide +kernel
def t6829 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t6829_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,4,0,0,2] [5] [] t6829 = true := by
  decide +kernel
def t6828 : CertTree := (.conflictDup 1 3 8 10)
theorem t6828_ok : checkTreeNode 11 72 6 [0,4,3,0,1,0,0,0,5,2] [] [] t6828 = true := by
  decide +kernel
def t6827 : CertTree := (.branch false t18759 [(0,t18760),(3,t18761),(5,t18762),(6,t18763),(8,t18764)])
theorem t6827_ok : checkTreeNode 11 72 6 [0,4,3,0,1,0,0,5,0,2] [] [] t6827 = true := by
  dsimp only [t6827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18759_ok,t18760_ok,t18761_ok,t18762_ok,t18763_ok,t18764_ok]
  decide +kernel
def t6826 : CertTree := (.branch false t18753 [(0,t18754),(3,t18755),(5,t18756),(7,t18757),(8,t18758)])
theorem t6826_ok : checkTreeNode 11 72 6 [0,4,3,0,1,0,5,0,0,2] [] [] t6826 = true := by
  dsimp only [t6826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18753_ok,t18754_ok,t18755_ok,t18756_ok,t18757_ok,t18758_ok]
  decide +kernel
def t6825 : CertTree := (.dual 9999 [(714,p 0x1555528e614728f1c830c410d),(1429,p 0xa908405),(2857,p 0x3)] [])
theorem t6825_ok : checkTreeNode 11 72 6 [0,4,3,0,1,5,0,0,0,2] [] [] t6825 = true := by
  decide +kernel
def t6824 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t6824_ok : checkTreeNode 11 72 6 [0,4,3,5,1,0,0,0,0,2] [] [] t6824 = true := by
  decide +kernel
def t6823 : CertTree := (.branch false t18747 [(3,t18748),(5,t18749),(6,t18750),(7,t18751),(8,t18752)])
theorem t6823_ok : checkTreeNode 11 72 6 [5,4,3,0,1,0,0,0,0,2] [] [] t6823 = true := by
  dsimp only [t6823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18747_ok,t18748_ok,t18749_ok,t18750_ok,t18751_ok,t18752_ok]
  decide +kernel
def t6822 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6822_ok : checkTreeNode 11 72 6 [0,4,3,0,1,0,0,0,0,2] [5] [] t6822 = true := by
  decide +kernel
def t1947 : CertTree := (.branch false t6836 [(0,t6837),(1,t6838),(3,t6839),(5,t6840),(6,t6841),(8,t6842)])
theorem t1947_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,0,4,0,2] [] [] t1947 = true := by
  dsimp only [t1947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6836_ok,t6837_ok,t6838_ok,t6839_ok,t6840_ok,t6841_ok,t6842_ok]
  decide +kernel
def t1946 : CertTree := (.branch false t6829 [(0,t6830),(1,t6831),(3,t6832),(5,t6833),(7,t6834),(8,t6835)])
theorem t1946_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,4,0,0,2] [] [] t1946 = true := by
  dsimp only [t1946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6829_ok,t6830_ok,t6831_ok,t6832_ok,t6833_ok,t6834_ok,t6835_ok]
  decide +kernel
def t1945 : CertTree := (.dual 9999 [(714,p 0x2aaaa51cc28e51e390634d),(715,p 0x2a42101c5),(714,p 0x2a4210143),(3571,p 0x3)] [])
theorem t1945_ok : checkTreeNode 11 72 5 [0,0,3,0,1,4,0,0,0,2] [] [] t1945 = true := by
  decide +kernel
def t1944 : CertTree := (.dual 9999 [(833,p 0x2aaaa98e628631031862c9),(417,p 0x2aaa688c62863103186249),(208,p 0xaaa89e318a249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1944_ok : checkTreeNode 11 72 5 [0,0,3,4,1,0,0,0,0,2] [] [] t1944 = true := by
  decide +kernel
def t1943 : CertTree := (.branch false t6822 [(0,t6823),(3,t6824),(5,t6825),(6,t6826),(7,t6827),(8,t6828)])
theorem t1943_ok : checkTreeNode 11 72 5 [0,4,3,0,1,0,0,0,0,2] [] [] t1943 = true := by
  dsimp only [t1943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6822_ok,t6823_ok,t6824_ok,t6825_ok,t6826_ok,t6827_ok,t6828_ok]
  decide +kernel
end Pure11L72
