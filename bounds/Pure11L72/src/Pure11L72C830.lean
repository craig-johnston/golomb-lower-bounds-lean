import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227577 : CertTree := (.conflictDup 1 5 6 9)
theorem t227577_ok : checkTreeNode 11 72 16 [3,1,15,9,2,8,14,6,7,5] [] [] t227577 = true := by
  decide +kernel
def t227576 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t227576_ok : checkTreeNode 11 72 16 [3,1,0,9,2,8,14,6,7,5] [15] [] t227576 = true := by
  decide +kernel
def t227575 : CertTree := (.conflictDup 0 4 6 9)
theorem t227575_ok : checkTreeNode 11 72 16 [3,1,15,8,2,9,14,6,7,5] [] [] t227575 = true := by
  decide +kernel
def t227574 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227574_ok : checkTreeNode 11 72 16 [3,1,0,8,2,9,14,6,7,5] [15] [] t227574 = true := by
  decide +kernel
def t224119 : CertTree := (.conflictDup 2 4 7 10)
theorem t224119_ok : checkTreeNode 11 72 15 [4,1,6,14,2,13,10,8,9,3] [] [] t224119 = true := by
  decide +kernel
def t224118 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224118_ok : checkTreeNode 11 72 15 [4,1,6,0,2,13,10,8,9,3] [14] [] t224118 = true := by
  decide +kernel
def t224117 : CertTree := (.conflictDup 2 5 7 10)
theorem t224117_ok : checkTreeNode 11 72 15 [4,1,6,14,2,13,8,10,9,3] [] [] t224117 = true := by
  decide +kernel
def t224116 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224116_ok : checkTreeNode 11 72 15 [4,1,6,0,2,13,8,10,9,3] [14] [] t224116 = true := by
  decide +kernel
def t224115 : CertTree := (.conflictDup 3 5 8 10)
theorem t224115_ok : checkTreeNode 11 72 15 [4,1,6,14,2,10,8,9,13,3] [] [] t224115 = true := by
  decide +kernel
def t224114 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224114_ok : checkTreeNode 11 72 15 [4,1,6,0,2,10,8,9,13,3] [14] [] t224114 = true := by
  decide +kernel
def t224098 : CertTree := (.conflictDup 3 5 7 9)
theorem t224098_ok : checkTreeNode 11 72 15 [3,1,8,14,2,13,7,10,6,5] [] [] t224098 = true := by
  decide +kernel
def t224097 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224097_ok : checkTreeNode 11 72 15 [3,1,8,0,2,13,7,10,6,5] [14] [] t224097 = true := by
  decide +kernel
def t224096 : CertTree := (.conflictDup 1 4 7 10)
theorem t224096_ok : checkTreeNode 11 72 15 [3,1,14,8,2,7,13,12,6,5] [] [] t224096 = true := by
  decide +kernel
def t224095 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224095_ok : checkTreeNode 11 72 15 [3,1,0,8,2,7,13,12,6,5] [14] [] t224095 = true := by
  decide +kernel
def t224094 : CertTree := (.conflictDup 1 5 7 10)
theorem t224094_ok : checkTreeNode 11 72 15 [3,1,14,7,2,8,12,13,6,5] [] [] t224094 = true := by
  decide +kernel
def t224093 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224093_ok : checkTreeNode 11 72 15 [3,1,0,7,2,8,12,13,6,5] [14] [] t224093 = true := by
  decide +kernel
def t224092 : CertTree := (.branch false t227576 [(2,t227577)])
theorem t224092_ok : checkTreeNode 11 72 15 [3,1,0,9,2,8,14,6,7,5] [] [] t224092 = true := by
  dsimp only [t224092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227576_ok,t227577_ok]
  decide +kernel
def t224091 : CertTree := (.conflictDup 0 3 7 10)
theorem t224091_ok : checkTreeNode 11 72 15 [3,1,14,9,2,8,0,6,7,5] [] [] t224091 = true := by
  decide +kernel
def t224090 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t224090_ok : checkTreeNode 11 72 15 [3,1,0,9,2,8,0,6,7,5] [14] [] t224090 = true := by
  decide +kernel
def t224089 : CertTree := (.branch false t227574 [(2,t227575)])
theorem t224089_ok : checkTreeNode 11 72 15 [3,1,0,8,2,9,14,6,7,5] [] [] t224089 = true := by
  dsimp only [t224089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227574_ok,t227575_ok]
  decide +kernel
def t224088 : CertTree := (.conflictDup 0 3 7 10)
theorem t224088_ok : checkTreeNode 11 72 15 [3,1,14,8,2,9,0,6,7,5] [] [] t224088 = true := by
  decide +kernel
def t224087 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t224087_ok : checkTreeNode 11 72 15 [3,1,0,8,2,9,0,6,7,5] [14] [] t224087 = true := by
  decide +kernel
def t215912 : CertTree := (.branch false t224118 [(3,t224119)])
theorem t215912_ok : checkTreeNode 11 72 14 [4,1,6,0,2,13,10,8,9,3] [] [] t215912 = true := by
  dsimp only [t215912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224118_ok,t224119_ok]
  decide +kernel
def t215911 : CertTree := (.conflictDup 1 4 7 10)
theorem t215911_ok : checkTreeNode 11 72 14 [4,1,6,13,2,0,10,8,9,3] [] [] t215911 = true := by
  decide +kernel
def t215910 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215910_ok : checkTreeNode 11 72 14 [4,1,6,0,2,0,10,8,9,3] [13] [] t215910 = true := by
  decide +kernel
def t215909 : CertTree := (.conflictDup 4 7 7 9)
theorem t215909_ok : checkTreeNode 11 72 14 [4,1,6,0,2,10,9,8,13,3] [] [] t215909 = true := by
  decide +kernel
def t215908 : CertTree := (.conflictDup 2 4 5 7)
theorem t215908_ok : checkTreeNode 11 72 14 [4,1,6,13,2,10,9,8,0,3] [] [] t215908 = true := by
  decide +kernel
def t215907 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215907_ok : checkTreeNode 11 72 14 [4,1,6,0,2,10,9,8,0,3] [13] [] t215907 = true := by
  decide +kernel
def t215906 : CertTree := (.branch false t224116 [(3,t224117)])
theorem t215906_ok : checkTreeNode 11 72 14 [4,1,6,0,2,13,8,10,9,3] [] [] t215906 = true := by
  dsimp only [t215906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224116_ok,t224117_ok]
  decide +kernel
def t215905 : CertTree := (.conflictDup 1 5 7 10)
theorem t215905_ok : checkTreeNode 11 72 14 [4,1,6,13,2,0,8,10,9,3] [] [] t215905 = true := by
  decide +kernel
def t215904 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215904_ok : checkTreeNode 11 72 14 [4,1,6,0,2,0,8,10,9,3] [13] [] t215904 = true := by
  decide +kernel
def t215903 : CertTree := (.branch false t224114 [(3,t224115)])
theorem t215903_ok : checkTreeNode 11 72 14 [4,1,6,0,2,10,8,9,13,3] [] [] t215903 = true := by
  dsimp only [t215903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224114_ok,t224115_ok]
  decide +kernel
def t215902 : CertTree := (.conflictDup 1 4 4 7)
theorem t215902_ok : checkTreeNode 11 72 14 [4,1,6,13,2,10,8,9,0,3] [] [] t215902 = true := by
  decide +kernel
def t215901 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215901_ok : checkTreeNode 11 72 14 [4,1,6,0,2,10,8,9,0,3] [13] [] t215901 = true := by
  decide +kernel
def t215853 : CertTree := (.branch false t224097 [(3,t224098)])
theorem t215853_ok : checkTreeNode 11 72 14 [3,1,8,0,2,13,7,10,6,5] [] [] t215853 = true := by
  dsimp only [t215853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224097_ok,t224098_ok]
  decide +kernel
def t215852 : CertTree := (.conflictDup 2 4 7 10)
theorem t215852_ok : checkTreeNode 11 72 14 [3,1,8,13,2,0,7,10,6,5] [] [] t215852 = true := by
  decide +kernel
def t215851 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215851_ok : checkTreeNode 11 72 14 [3,1,8,0,2,0,7,10,6,5] [13] [] t215851 = true := by
  decide +kernel
def t215850 : CertTree := (.conflictDup 3 6 7 9)
theorem t215850_ok : checkTreeNode 11 72 14 [3,1,0,10,2,7,8,13,6,5] [] [] t215850 = true := by
  decide +kernel
def t215849 : CertTree := (.conflictDup 0 3 4 7)
theorem t215849_ok : checkTreeNode 11 72 14 [3,1,13,10,2,7,8,0,6,5] [] [] t215849 = true := by
  decide +kernel
def t215848 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215848_ok : checkTreeNode 11 72 14 [3,1,0,10,2,7,8,0,6,5] [13] [] t215848 = true := by
  decide +kernel
def t215847 : CertTree := (.branch false t224095 [(2,t224096)])
theorem t215847_ok : checkTreeNode 11 72 14 [3,1,0,8,2,7,13,12,6,5] [] [] t215847 = true := by
  dsimp only [t215847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224095_ok,t224096_ok]
  decide +kernel
def t215846 : CertTree := (.conflictDup 2 5 7 10)
theorem t215846_ok : checkTreeNode 11 72 14 [3,1,13,8,2,7,0,12,6,5] [] [] t215846 = true := by
  decide +kernel
def t215845 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t215845_ok : checkTreeNode 11 72 14 [3,1,0,8,2,7,0,12,6,5] [13] [] t215845 = true := by
  decide +kernel
def t215844 : CertTree := (.conflictDup 5 7 7 9)
theorem t215844_ok : checkTreeNode 11 72 14 [3,1,0,8,2,7,12,13,6,5] [] [] t215844 = true := by
  decide +kernel
def t215843 : CertTree := (.conflictDup 2 4 4 7)
theorem t215843_ok : checkTreeNode 11 72 14 [3,1,13,8,2,7,12,0,6,5] [] [] t215843 = true := by
  decide +kernel
def t215842 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215842_ok : checkTreeNode 11 72 14 [3,1,0,8,2,7,12,0,6,5] [13] [] t215842 = true := by
  decide +kernel
def t215841 : CertTree := (.conflictDup 3 6 7 9)
theorem t215841_ok : checkTreeNode 11 72 14 [3,1,0,7,2,10,8,13,6,5] [] [] t215841 = true := by
  decide +kernel
def t215840 : CertTree := (.conflictDup 2 4 4 7)
theorem t215840_ok : checkTreeNode 11 72 14 [3,1,13,7,2,10,8,0,6,5] [] [] t215840 = true := by
  decide +kernel
def t215839 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215839_ok : checkTreeNode 11 72 14 [3,1,0,7,2,10,8,0,6,5] [13] [] t215839 = true := by
  decide +kernel
def t215838 : CertTree := (.conflictDup 4 7 7 10)
theorem t215838_ok : checkTreeNode 11 72 14 [3,1,0,7,2,8,13,12,6,5] [] [] t215838 = true := by
  decide +kernel
def t215837 : CertTree := (.conflictDup 1 5 7 10)
theorem t215837_ok : checkTreeNode 11 72 14 [3,1,13,7,2,8,0,12,6,5] [] [] t215837 = true := by
  decide +kernel
def t215836 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t215836_ok : checkTreeNode 11 72 14 [3,1,0,7,2,8,0,12,6,5] [13] [] t215836 = true := by
  decide +kernel
def t215835 : CertTree := (.branch false t224093 [(2,t224094)])
theorem t215835_ok : checkTreeNode 11 72 14 [3,1,0,7,2,8,12,13,6,5] [] [] t215835 = true := by
  dsimp only [t215835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224093_ok,t224094_ok]
  decide +kernel
def t215834 : CertTree := (.conflictDup 2 4 5 7)
theorem t215834_ok : checkTreeNode 11 72 14 [3,1,13,7,2,8,12,0,6,5] [] [] t215834 = true := by
  decide +kernel
def t215833 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215833_ok : checkTreeNode 11 72 14 [3,1,0,7,2,8,12,0,6,5] [13] [] t215833 = true := by
  decide +kernel
def t215832 : CertTree := (.branch false t224090 [(2,t224091),(6,t224092)])
theorem t215832_ok : checkTreeNode 11 72 14 [3,1,0,9,2,8,0,6,7,5] [] [] t215832 = true := by
  dsimp only [t215832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224090_ok,t224091_ok,t224092_ok]
  decide +kernel
def t215831 : CertTree := (.branch false t224087 [(2,t224088),(6,t224089)])
theorem t215831_ok : checkTreeNode 11 72 14 [3,1,0,8,2,9,0,6,7,5] [] [] t215831 = true := by
  dsimp only [t215831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224087_ok,t224088_ok,t224089_ok]
  decide +kernel
def t199309 : CertTree := (.branch false t215910 [(3,t215911),(5,t215912)])
theorem t199309_ok : checkTreeNode 11 72 13 [4,1,6,0,2,0,10,8,9,3] [] [] t199309 = true := by
  dsimp only [t199309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215910_ok,t215911_ok,t215912_ok]
  decide +kernel
def t199308 : CertTree := (.conflictDup 5 7 7 10)
theorem t199308_ok : checkTreeNode 11 72 13 [4,1,6,0,2,12,9,8,10,3] [] [] t199308 = true := by
  decide +kernel
def t199307 : CertTree := (.conflictDup 1 5 7 10)
theorem t199307_ok : checkTreeNode 11 72 13 [4,1,6,12,2,0,9,8,10,3] [] [] t199307 = true := by
  decide +kernel
def t199306 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199306_ok : checkTreeNode 11 72 13 [4,1,6,0,2,0,9,8,10,3] [12] [] t199306 = true := by
  decide +kernel
def t199305 : CertTree := (.branch false t215907 [(3,t215908),(8,t215909)])
theorem t199305_ok : checkTreeNode 11 72 13 [4,1,6,0,2,10,9,8,0,3] [] [] t199305 = true := by
  dsimp only [t199305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215907_ok,t215908_ok,t215909_ok]
  decide +kernel
def t199304 : CertTree := (.branch false t215904 [(3,t215905),(5,t215906)])
theorem t199304_ok : checkTreeNode 11 72 13 [4,1,6,0,2,0,8,10,9,3] [] [] t199304 = true := by
  dsimp only [t199304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215904_ok,t215905_ok,t215906_ok]
  decide +kernel
def t199303 : CertTree := (.conflictDup 4 7 7 10)
theorem t199303_ok : checkTreeNode 11 72 13 [4,1,6,0,2,12,8,9,10,3] [] [] t199303 = true := by
  decide +kernel
def t199302 : CertTree := (.conflictDup 1 4 7 9)
theorem t199302_ok : checkTreeNode 11 72 13 [4,1,6,12,2,0,8,9,10,3] [] [] t199302 = true := by
  decide +kernel
def t199301 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199301_ok : checkTreeNode 11 72 13 [4,1,6,0,2,0,8,9,10,3] [12] [] t199301 = true := by
  decide +kernel
def t199300 : CertTree := (.branch false t215901 [(3,t215902),(8,t215903)])
theorem t199300_ok : checkTreeNode 11 72 13 [4,1,6,0,2,10,8,9,0,3] [] [] t199300 = true := by
  dsimp only [t199300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215901_ok,t215902_ok,t215903_ok]
  decide +kernel
def t199204 : CertTree := (.conflictDup 3 6 6 9)
theorem t199204_ok : checkTreeNode 11 72 13 [3,1,0,12,2,8,9,7,6,5] [] [] t199204 = true := by
  decide +kernel
def t199203 : CertTree := (.conflictDup 1 3 7 9)
theorem t199203_ok : checkTreeNode 11 72 13 [3,1,12,0,2,8,9,7,6,5] [] [] t199203 = true := by
  decide +kernel
def t199202 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199202_ok : checkTreeNode 11 72 13 [3,1,0,0,2,8,9,7,6,5] [12] [] t199202 = true := by
  decide +kernel
def t199201 : CertTree := (.conflictDup 3 6 6 9)
theorem t199201_ok : checkTreeNode 11 72 13 [3,1,0,8,2,12,9,7,6,5] [] [] t199201 = true := by
  decide +kernel
def t199200 : CertTree := (.conflictDup 1 3 7 9)
theorem t199200_ok : checkTreeNode 11 72 13 [3,1,12,8,2,0,9,7,6,5] [] [] t199200 = true := by
  decide +kernel
def t199199 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199199_ok : checkTreeNode 11 72 13 [3,1,0,8,2,0,9,7,6,5] [12] [] t199199 = true := by
  decide +kernel
def t199198 : CertTree := (.conflictDup 5 7 7 10)
theorem t199198_ok : checkTreeNode 11 72 13 [3,1,9,0,2,12,7,8,6,5] [] [] t199198 = true := by
  decide +kernel
def t199197 : CertTree := (.conflictDup 3 5 7 9)
theorem t199197_ok : checkTreeNode 11 72 13 [3,1,9,12,2,0,7,8,6,5] [] [] t199197 = true := by
  decide +kernel
def t199196 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199196_ok : checkTreeNode 11 72 13 [3,1,9,0,2,0,7,8,6,5] [12] [] t199196 = true := by
  decide +kernel
def t199195 : CertTree := (.conflictDup 3 6 6 9)
theorem t199195_ok : checkTreeNode 11 72 13 [3,1,0,8,2,12,7,9,6,5] [] [] t199195 = true := by
  decide +kernel
def t199194 : CertTree := (.conflictDup 2 4 7 10)
theorem t199194_ok : checkTreeNode 11 72 13 [3,1,12,8,2,0,7,9,6,5] [] [] t199194 = true := by
  decide +kernel
def t199193 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199193_ok : checkTreeNode 11 72 13 [3,1,0,8,2,0,7,9,6,5] [12] [] t199193 = true := by
  decide +kernel
def t199192 : CertTree := (.branch false t215851 [(3,t215852),(5,t215853)])
theorem t199192_ok : checkTreeNode 11 72 13 [3,1,8,0,2,0,7,10,6,5] [] [] t199192 = true := by
  dsimp only [t199192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215851_ok,t215852_ok,t215853_ok]
  decide +kernel
def t199191 : CertTree := (.conflictDup 3 6 7 10)
theorem t199191_ok : checkTreeNode 11 72 13 [3,1,0,12,2,7,8,10,6,5] [] [] t199191 = true := by
  decide +kernel
def t199190 : CertTree := (.conflictDup 0 3 7 9)
theorem t199190_ok : checkTreeNode 11 72 13 [3,1,12,0,2,7,8,10,6,5] [] [] t199190 = true := by
  decide +kernel
def t199189 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199189_ok : checkTreeNode 11 72 13 [3,1,0,0,2,7,8,10,6,5] [12] [] t199189 = true := by
  decide +kernel
def t199188 : CertTree := (.branch false t215848 [(2,t215849),(7,t215850)])
theorem t199188_ok : checkTreeNode 11 72 13 [3,1,0,10,2,7,8,0,6,5] [] [] t199188 = true := by
  dsimp only [t199188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215848_ok,t215849_ok,t215850_ok]
  decide +kernel
def t199187 : CertTree := (.branch false t215845 [(2,t215846),(6,t215847)])
theorem t199187_ok : checkTreeNode 11 72 13 [3,1,0,8,2,7,0,12,6,5] [] [] t199187 = true := by
  dsimp only [t199187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215845_ok,t215846_ok,t215847_ok]
  decide +kernel
def t199186 : CertTree := (.branch false t215842 [(2,t215843),(7,t215844)])
theorem t199186_ok : checkTreeNode 11 72 13 [3,1,0,8,2,7,12,0,6,5] [] [] t199186 = true := by
  dsimp only [t199186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215842_ok,t215843_ok,t215844_ok]
  decide +kernel
def t199185 : CertTree := (.dual 10000 [(667,p 0x1554839841ca),(666,p 0x154c739839ca),(1334,p 0x2239ce)] [])
theorem t199185_ok : checkTreeNode 11 72 13 [3,1,12,8,2,7,0,0,6,5] [] [] t199185 = true := by
  decide +kernel
def t199184 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199184_ok : checkTreeNode 11 72 13 [3,1,0,8,2,7,0,0,6,5] [12] [] t199184 = true := by
  decide +kernel
def t199183 : CertTree := (.conflictDup 4 6 7 9)
theorem t199183_ok : checkTreeNode 11 72 13 [3,1,0,7,2,12,10,8,6,5] [] [] t199183 = true := by
  decide +kernel
def t199182 : CertTree := (.conflictDup 2 4 7 10)
theorem t199182_ok : checkTreeNode 11 72 13 [3,1,12,7,2,0,10,8,6,5] [] [] t199182 = true := by
  decide +kernel
def t199181 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199181_ok : checkTreeNode 11 72 13 [3,1,0,7,2,0,10,8,6,5] [12] [] t199181 = true := by
  decide +kernel
def t199180 : CertTree := (.conflictDup 3 6 7 10)
theorem t199180_ok : checkTreeNode 11 72 13 [3,1,0,7,2,12,8,10,6,5] [] [] t199180 = true := by
  decide +kernel
def t199179 : CertTree := (.conflictDup 2 5 7 10)
theorem t199179_ok : checkTreeNode 11 72 13 [3,1,12,7,2,0,8,10,6,5] [] [] t199179 = true := by
  decide +kernel
def t199178 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199178_ok : checkTreeNode 11 72 13 [3,1,0,7,2,0,8,10,6,5] [12] [] t199178 = true := by
  decide +kernel
def t199177 : CertTree := (.branch false t215839 [(2,t215840),(7,t215841)])
theorem t199177_ok : checkTreeNode 11 72 13 [3,1,0,7,2,10,8,0,6,5] [] [] t199177 = true := by
  dsimp only [t199177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215839_ok,t215840_ok,t215841_ok]
  decide +kernel
def t199176 : CertTree := (.branch false t215836 [(2,t215837),(6,t215838)])
theorem t199176_ok : checkTreeNode 11 72 13 [3,1,0,7,2,8,0,12,6,5] [] [] t199176 = true := by
  dsimp only [t199176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215836_ok,t215837_ok,t215838_ok]
  decide +kernel
def t199175 : CertTree := (.branch false t215833 [(2,t215834),(7,t215835)])
theorem t199175_ok : checkTreeNode 11 72 13 [3,1,0,7,2,8,12,0,6,5] [] [] t199175 = true := by
  dsimp only [t199175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215833_ok,t215834_ok,t215835_ok]
  decide +kernel
def t199174 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t199174_ok : checkTreeNode 11 72 13 [3,1,12,7,2,8,0,0,6,5] [] [] t199174 = true := by
  decide +kernel
def t199173 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199173_ok : checkTreeNode 11 72 13 [3,1,0,7,2,8,0,0,6,5] [12] [] t199173 = true := by
  decide +kernel
def t199172 : CertTree := (.advance 7 9 t215832)
theorem t199172_ok : checkTreeNode 11 72 13 [3,1,0,9,2,8,0,6,7,5] [] [] t199172 = true := by
  dsimp only [t199172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215832_ok]
  decide +kernel
def t199171 : CertTree := (.advance 7 9 t215831)
theorem t199171_ok : checkTreeNode 11 72 13 [3,1,0,8,2,9,0,6,7,5] [] [] t199171 = true := by
  dsimp only [t199171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215831_ok]
  decide +kernel
def t199170 : CertTree := (.conflictDup 4 6 8 10)
theorem t199170_ok : checkTreeNode 11 72 13 [3,1,7,0,2,12,10,6,9,5] [] [] t199170 = true := by
  decide +kernel
def t199169 : CertTree := (.conflictDup 3 5 8 10)
theorem t199169_ok : checkTreeNode 11 72 13 [3,1,7,12,2,0,10,6,9,5] [] [] t199169 = true := by
  decide +kernel
def t199168 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199168_ok : checkTreeNode 11 72 13 [3,1,7,0,2,0,10,6,9,5] [12] [] t199168 = true := by
  decide +kernel
def t172024 : CertTree := (.advance 8 10 t199309)
theorem t172024_ok : checkTreeNode 11 72 12 [4,1,6,0,2,0,10,8,9,3] [] [] t172024 = true := by
  dsimp only [t172024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199309_ok]
  decide +kernel
def t172023 : CertTree := (.branch false t199306 [(3,t199307),(5,t199308)])
theorem t172023_ok : checkTreeNode 11 72 12 [4,1,6,0,2,0,9,8,10,3] [] [] t172023 = true := by
  dsimp only [t172023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199306_ok,t199307_ok,t199308_ok]
  decide +kernel
def t172022 : CertTree := (.advance 4 6 t199305)
theorem t172022_ok : checkTreeNode 11 72 12 [4,1,6,0,2,10,9,8,0,3] [] [] t172022 = true := by
  dsimp only [t172022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199305_ok]
  decide +kernel
def t172021 : CertTree := (.advance 8 10 t199304)
theorem t172021_ok : checkTreeNode 11 72 12 [4,1,6,0,2,0,8,10,9,3] [] [] t172021 = true := by
  dsimp only [t172021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199304_ok]
  decide +kernel
def t172020 : CertTree := (.branch false t199301 [(3,t199302),(5,t199303)])
theorem t172020_ok : checkTreeNode 11 72 12 [4,1,6,0,2,0,8,9,10,3] [] [] t172020 = true := by
  dsimp only [t172020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199301_ok,t199302_ok,t199303_ok]
  decide +kernel
def t172019 : CertTree := (.advance 4 6 t199300)
theorem t172019_ok : checkTreeNode 11 72 12 [4,1,6,0,2,10,8,9,0,3] [] [] t172019 = true := by
  dsimp only [t172019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199300_ok]
  decide +kernel
def t171940 : CertTree := (.branch false t199202 [(2,t199203),(3,t199204)])
theorem t171940_ok : checkTreeNode 11 72 12 [3,1,0,0,2,8,9,7,6,5] [] [] t171940 = true := by
  dsimp only [t171940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199202_ok,t199203_ok,t199204_ok]
  decide +kernel
def t171939 : CertTree := (.branch false t199199 [(2,t199200),(5,t199201)])
theorem t171939_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,9,7,6,5] [] [] t171939 = true := by
  dsimp only [t171939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199199_ok,t199200_ok,t199201_ok]
  decide +kernel
def t171938 : CertTree := (.branch false t199196 [(3,t199197),(5,t199198)])
theorem t171938_ok : checkTreeNode 11 72 12 [3,1,9,0,2,0,7,8,6,5] [] [] t171938 = true := by
  dsimp only [t171938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199196_ok,t199197_ok,t199198_ok]
  decide +kernel
def t171937 : CertTree := (.branch false t199193 [(2,t199194),(5,t199195)])
theorem t171937_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,7,9,6,5] [] [] t171937 = true := by
  dsimp only [t171937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199193_ok,t199194_ok,t199195_ok]
  decide +kernel
def t171936 : CertTree := (.advance 0 3 t199192)
theorem t171936_ok : checkTreeNode 11 72 12 [3,1,8,0,2,0,7,10,6,5] [] [] t171936 = true := by
  dsimp only [t171936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199192_ok]
  decide +kernel
def t171935 : CertTree := (.branch false t199189 [(2,t199190),(3,t199191)])
theorem t171935_ok : checkTreeNode 11 72 12 [3,1,0,0,2,7,8,10,6,5] [] [] t171935 = true := by
  dsimp only [t171935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199189_ok,t199190_ok,t199191_ok]
  decide +kernel
def t171934 : CertTree := (.advance 3 5 t199188)
theorem t171934_ok : checkTreeNode 11 72 12 [3,1,0,10,2,7,8,0,6,5] [] [] t171934 = true := by
  dsimp only [t171934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199188_ok]
  decide +kernel
def t171933 : CertTree := (.branch false t199184 [(2,t199185),(6,t199186),(7,t199187)])
theorem t171933_ok : checkTreeNode 11 72 12 [3,1,0,8,2,7,0,0,6,5] [] [] t171933 = true := by
  dsimp only [t171933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199184_ok,t199185_ok,t199186_ok,t199187_ok]
  decide +kernel
def t171932 : CertTree := (.branch false t199181 [(2,t199182),(5,t199183)])
theorem t171932_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,10,8,6,5] [] [] t171932 = true := by
  dsimp only [t171932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199181_ok,t199182_ok,t199183_ok]
  decide +kernel
def t171931 : CertTree := (.branch false t199178 [(2,t199179),(5,t199180)])
theorem t171931_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,8,10,6,5] [] [] t171931 = true := by
  dsimp only [t171931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199178_ok,t199179_ok,t199180_ok]
  decide +kernel
def t171930 : CertTree := (.advance 4 6 t199177)
theorem t171930_ok : checkTreeNode 11 72 12 [3,1,0,7,2,10,8,0,6,5] [] [] t171930 = true := by
  dsimp only [t171930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199177_ok]
  decide +kernel
def t171929 : CertTree := (.branch false t199173 [(2,t199174),(6,t199175),(7,t199176)])
theorem t171929_ok : checkTreeNode 11 72 12 [3,1,0,7,2,8,0,0,6,5] [] [] t171929 = true := by
  dsimp only [t171929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199173_ok,t199174_ok,t199175_ok,t199176_ok]
  decide +kernel
def t171928 : CertTree := (.conflictDup 3 5 7 9)
theorem t171928_ok : checkTreeNode 11 72 12 [3,1,0,11,2,8,9,6,7,5] [] [] t171928 = true := by
  decide +kernel
def t171927 : CertTree := (.conflictDup 1 3 8 10)
theorem t171927_ok : checkTreeNode 11 72 12 [3,1,11,0,2,8,9,6,7,5] [] [] t171927 = true := by
  decide +kernel
def t171926 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171926_ok : checkTreeNode 11 72 12 [3,1,0,0,2,8,9,6,7,5] [11] [] t171926 = true := by
  decide +kernel
def t171925 : CertTree := (.advance 8 10 t199172)
theorem t171925_ok : checkTreeNode 11 72 12 [3,1,0,9,2,8,0,6,7,5] [] [] t171925 = true := by
  dsimp only [t171925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199172_ok]
  decide +kernel
def t171924 : CertTree := (.conflictDup 4 6 7 9)
theorem t171924_ok : checkTreeNode 11 72 12 [3,1,0,8,2,11,9,6,7,5] [] [] t171924 = true := by
  decide +kernel
def t171923 : CertTree := (.conflictDup 1 3 8 10)
theorem t171923_ok : checkTreeNode 11 72 12 [3,1,11,8,2,0,9,6,7,5] [] [] t171923 = true := by
  decide +kernel
def t171922 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171922_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,9,6,7,5] [11] [] t171922 = true := by
  decide +kernel
def t171921 : CertTree := (.advance 8 10 t199171)
theorem t171921_ok : checkTreeNode 11 72 12 [3,1,0,8,2,9,0,6,7,5] [] [] t171921 = true := by
  dsimp only [t171921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199171_ok]
  decide +kernel
def t171920 : CertTree := (.conflictDup 4 7 7 10)
theorem t171920_ok : checkTreeNode 11 72 12 [3,1,0,8,2,11,7,6,9,5] [] [] t171920 = true := by
  decide +kernel
def t171919 : CertTree := (.conflictDup 1 4 7 10)
theorem t171919_ok : checkTreeNode 11 72 12 [3,1,11,8,2,0,7,6,9,5] [] [] t171919 = true := by
  decide +kernel
def t171918 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171918_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,7,6,9,5] [11] [] t171918 = true := by
  decide +kernel
def t171917 : CertTree := (.conflictDup 4 6 6 8)
theorem t171917_ok : checkTreeNode 11 72 12 [3,1,8,0,2,11,7,6,10,5] [] [] t171917 = true := by
  decide +kernel
def t171916 : CertTree := (.conflictDup 2 5 7 10)
theorem t171916_ok : checkTreeNode 11 72 12 [3,1,8,11,2,0,7,6,10,5] [] [] t171916 = true := by
  decide +kernel
def t171915 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t171915_ok : checkTreeNode 11 72 12 [3,1,8,0,2,0,7,6,10,5] [11] [] t171915 = true := by
  decide +kernel
def t171914 : CertTree := (.conflictDup 4 6 8 10)
theorem t171914_ok : checkTreeNode 11 72 12 [3,1,0,7,2,11,10,6,8,5] [] [] t171914 = true := by
  decide +kernel
def t171913 : CertTree := (.conflictDup 1 4 7 10)
theorem t171913_ok : checkTreeNode 11 72 12 [3,1,11,7,2,0,10,6,8,5] [] [] t171913 = true := by
  decide +kernel
def t171912 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171912_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,10,6,8,5] [11] [] t171912 = true := by
  decide +kernel
def t171911 : CertTree := (.conflictDup 4 7 7 10)
theorem t171911_ok : checkTreeNode 11 72 12 [3,1,0,7,2,11,8,6,10,5] [] [] t171911 = true := by
  decide +kernel
def t171910 : CertTree := (.conflictDup 0 3 8 10)
theorem t171910_ok : checkTreeNode 11 72 12 [3,1,11,7,2,0,8,6,10,5] [] [] t171910 = true := by
  decide +kernel
def t171909 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171909_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,8,6,10,5] [11] [] t171909 = true := by
  decide +kernel
def t171908 : CertTree := (.branch false t199168 [(3,t199169),(5,t199170)])
theorem t171908_ok : checkTreeNode 11 72 12 [3,1,7,0,2,0,10,6,9,5] [] [] t171908 = true := by
  dsimp only [t171908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199168_ok,t199169_ok,t199170_ok]
  decide +kernel
def t136741 : CertTree := (.advance 0 3 t172024)
theorem t136741_ok : checkTreeNode 11 72 11 [4,1,6,0,2,0,10,8,9,3] [] [] t136741 = true := by
  dsimp only [t136741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172024_ok]
  decide +kernel
def t136740 : CertTree := (.conflictDup 4 6 8 10)
theorem t136740_ok : checkTreeNode 11 72 11 [4,1,6,0,2,10,0,8,9,3] [] [] t136740 = true := by
  decide +kernel
def t136739 : CertTree := (.conflictDup 3 5 8 10)
theorem t136739_ok : checkTreeNode 11 72 11 [4,1,6,10,2,0,0,8,9,3] [] [] t136739 = true := by
  decide +kernel
def t136738 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t136738_ok : checkTreeNode 11 72 11 [4,1,6,0,2,0,0,8,9,3] [10] [] t136738 = true := by
  decide +kernel
def t136737 : CertTree := (.advance 0 3 t172023)
theorem t136737_ok : checkTreeNode 11 72 11 [4,1,6,0,2,0,9,8,10,3] [] [] t136737 = true := by
  dsimp only [t136737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172023_ok]
  decide +kernel
def t136736 : CertTree := (.advance 0 3 t172022)
theorem t136736_ok : checkTreeNode 11 72 11 [4,1,6,0,2,10,9,8,0,3] [] [] t136736 = true := by
  dsimp only [t136736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172022_ok]
  decide +kernel
def t136735 : CertTree := (.conflictDup 1 4 6 8)
theorem t136735_ok : checkTreeNode 11 72 11 [4,1,6,10,2,0,9,8,0,3] [] [] t136735 = true := by
  decide +kernel
def t136734 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136734_ok : checkTreeNode 11 72 11 [4,1,6,0,2,0,9,8,0,3] [10] [] t136734 = true := by
  decide +kernel
def t136733 : CertTree := (.advance 0 3 t172021)
theorem t136733_ok : checkTreeNode 11 72 11 [4,1,6,0,2,0,8,10,9,3] [] [] t136733 = true := by
  dsimp only [t136733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172021_ok]
  decide +kernel
def t136732 : CertTree := (.conflictDup 4 6 8 10)
theorem t136732_ok : checkTreeNode 11 72 11 [4,1,6,0,2,10,8,0,9,3] [] [] t136732 = true := by
  decide +kernel
def t136731 : CertTree := (.conflictDup 3 5 8 10)
theorem t136731_ok : checkTreeNode 11 72 11 [4,1,6,10,2,0,8,0,9,3] [] [] t136731 = true := by
  decide +kernel
def t136730 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136730_ok : checkTreeNode 11 72 11 [4,1,6,0,2,0,8,0,9,3] [10] [] t136730 = true := by
  decide +kernel
def t136729 : CertTree := (.advance 0 3 t172020)
theorem t136729_ok : checkTreeNode 11 72 11 [4,1,6,0,2,0,8,9,10,3] [] [] t136729 = true := by
  dsimp only [t136729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172020_ok]
  decide +kernel
def t136728 : CertTree := (.advance 0 3 t172019)
theorem t136728_ok : checkTreeNode 11 72 11 [4,1,6,0,2,10,8,9,0,3] [] [] t136728 = true := by
  dsimp only [t136728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172019_ok]
  decide +kernel
def t136727 : CertTree := (.conflictDup 1 4 6 8)
theorem t136727_ok : checkTreeNode 11 72 11 [4,1,6,10,2,0,8,9,0,3] [] [] t136727 = true := by
  decide +kernel
def t136726 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136726_ok : checkTreeNode 11 72 11 [4,1,6,0,2,0,8,9,0,3] [10] [] t136726 = true := by
  decide +kernel
def t136639 : CertTree := (.advance 8 10 t171940)
theorem t136639_ok : checkTreeNode 11 72 11 [3,1,0,0,2,8,9,7,6,5] [] [] t136639 = true := by
  dsimp only [t136639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171940_ok]
  decide +kernel
def t136638 : CertTree := (.advance 8 10 t171939)
theorem t136638_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,9,7,6,5] [] [] t136638 = true := by
  dsimp only [t136638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171939_ok]
  decide +kernel
def t136637 : CertTree := (.advance 8 10 t171938)
theorem t136637_ok : checkTreeNode 11 72 11 [3,1,9,0,2,0,7,8,6,5] [] [] t136637 = true := by
  dsimp only [t136637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171938_ok]
  decide +kernel
def t136636 : CertTree := (.advance 8 10 t171937)
theorem t136636_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,7,9,6,5] [] [] t136636 = true := by
  dsimp only [t136636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171937_ok]
  decide +kernel
def t136635 : CertTree := (.advance 8 10 t171936)
theorem t136635_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,7,10,6,5] [] [] t136635 = true := by
  dsimp only [t136635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171936_ok]
  decide +kernel
def t136634 : CertTree := (.conflictDup 0 3 4 6)
theorem t136634_ok : checkTreeNode 11 72 11 [3,1,8,0,2,10,7,0,6,5] [] [] t136634 = true := by
  decide +kernel
def t136633 : CertTree := (.conflictDup 0 3 3 5)
theorem t136633_ok : checkTreeNode 11 72 11 [3,1,8,10,2,0,7,0,6,5] [] [] t136633 = true := by
  decide +kernel
def t136632 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136632_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,7,0,6,5] [10] [] t136632 = true := by
  decide +kernel
def t136631 : CertTree := (.conflictDup 4 7 7 10)
theorem t136631_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,10,8,6,5] [] [] t136631 = true := by
  decide +kernel
def t136630 : CertTree := (.conflictDup 3 6 7 10)
theorem t136630_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,0,8,6,5] [] [] t136630 = true := by
  decide +kernel
def t136629 : CertTree := (.conflictDup 1 3 8 10)
theorem t136629_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,0,8,6,5] [] [] t136629 = true := by
  decide +kernel
def t136628 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136628_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,0,8,6,5] [10] [] t136628 = true := by
  decide +kernel
def t136627 : CertTree := (.advance 8 10 t171935)
theorem t136627_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,8,10,6,5] [] [] t136627 = true := by
  dsimp only [t136627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171935_ok]
  decide +kernel
def t136626 : CertTree := (.advance 8 10 t171934)
theorem t136626_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,8,0,6,5] [] [] t136626 = true := by
  dsimp only [t136626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171934_ok]
  decide +kernel
def t136625 : CertTree := (.conflictDup 1 3 8 10)
theorem t136625_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,8,0,6,5] [] [] t136625 = true := by
  decide +kernel
def t136624 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136624_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,8,0,6,5] [10] [] t136624 = true := by
  decide +kernel
def t136623 : CertTree := (.advance 8 10 t171933)
theorem t136623_ok : checkTreeNode 11 72 11 [3,1,0,8,2,7,0,0,6,5] [] [] t136623 = true := by
  dsimp only [t136623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171933_ok]
  decide +kernel
def t136622 : CertTree := (.advance 8 10 t171932)
theorem t136622_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,10,8,6,5] [] [] t136622 = true := by
  dsimp only [t136622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171932_ok]
  decide +kernel
def t136621 : CertTree := (.conflictDup 3 6 7 10)
theorem t136621_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,0,8,6,5] [] [] t136621 = true := by
  decide +kernel
def t136620 : CertTree := (.conflictDup 1 3 8 10)
theorem t136620_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,0,8,6,5] [] [] t136620 = true := by
  decide +kernel
def t136619 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136619_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,0,8,6,5] [10] [] t136619 = true := by
  decide +kernel
def t136618 : CertTree := (.advance 8 10 t171931)
theorem t136618_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,8,10,6,5] [] [] t136618 = true := by
  dsimp only [t136618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171931_ok]
  decide +kernel
def t136617 : CertTree := (.advance 8 10 t171930)
theorem t136617_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,8,0,6,5] [] [] t136617 = true := by
  dsimp only [t136617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171930_ok]
  decide +kernel
def t136616 : CertTree := (.conflictDup 1 3 8 10)
theorem t136616_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,8,0,6,5] [] [] t136616 = true := by
  decide +kernel
def t136615 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136615_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,8,0,6,5] [10] [] t136615 = true := by
  decide +kernel
def t136614 : CertTree := (.advance 8 10 t171929)
theorem t136614_ok : checkTreeNode 11 72 11 [3,1,0,7,2,8,0,0,6,5] [] [] t136614 = true := by
  dsimp only [t136614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171929_ok]
  decide +kernel
def t136613 : CertTree := (.conflictDup 3 5 8 10)
theorem t136613_ok : checkTreeNode 11 72 11 [3,1,0,10,2,9,8,6,7,5] [] [] t136613 = true := by
  decide +kernel
def t136612 : CertTree := (.conflictDup 0 3 6 8)
theorem t136612_ok : checkTreeNode 11 72 11 [3,1,10,0,2,9,8,6,7,5] [] [] t136612 = true := by
  decide +kernel
def t136611 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t136611_ok : checkTreeNode 11 72 11 [3,1,0,0,2,9,8,6,7,5] [10] [] t136611 = true := by
  decide +kernel
def t136610 : CertTree := (.conflictDup 4 6 8 10)
theorem t136610_ok : checkTreeNode 11 72 11 [3,1,0,9,2,10,8,6,7,5] [] [] t136610 = true := by
  decide +kernel
def t136609 : CertTree := (.conflictDup 2 5 6 9)
theorem t136609_ok : checkTreeNode 11 72 11 [3,1,10,9,2,0,8,6,7,5] [] [] t136609 = true := by
  decide +kernel
def t136608 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t136608_ok : checkTreeNode 11 72 11 [3,1,0,9,2,0,8,6,7,5] [10] [] t136608 = true := by
  decide +kernel
def t136607 : CertTree := (.branch false t171926 [(2,t171927),(3,t171928)])
theorem t136607_ok : checkTreeNode 11 72 11 [3,1,0,0,2,8,9,6,7,5] [] [] t136607 = true := by
  dsimp only [t136607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171926_ok,t171927_ok,t171928_ok]
  decide +kernel
def t136606 : CertTree := (.advance 3 5 t171925)
theorem t136606_ok : checkTreeNode 11 72 11 [3,1,0,9,2,8,0,6,7,5] [] [] t136606 = true := by
  dsimp only [t136606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171925_ok]
  decide +kernel
def t136605 : CertTree := (.branch false t171922 [(2,t171923),(5,t171924)])
theorem t136605_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,9,6,7,5] [] [] t136605 = true := by
  dsimp only [t136605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171922_ok,t171923_ok,t171924_ok]
  decide +kernel
def t136604 : CertTree := (.advance 4 6 t171921)
theorem t136604_ok : checkTreeNode 11 72 11 [3,1,0,8,2,9,0,6,7,5] [] [] t136604 = true := by
  dsimp only [t136604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171921_ok]
  decide +kernel
def t136603 : CertTree := (.branch false t171918 [(2,t171919),(5,t171920)])
theorem t136603_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,7,6,9,5] [] [] t136603 = true := by
  dsimp only [t136603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171918_ok,t171919_ok,t171920_ok]
  decide +kernel
def t136602 : CertTree := (.branch false t171915 [(3,t171916),(5,t171917)])
theorem t136602_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,7,6,10,5] [] [] t136602 = true := by
  dsimp only [t136602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171915_ok,t171916_ok,t171917_ok]
  decide +kernel
def t136601 : CertTree := (.conflictDup 0 3 4 6)
theorem t136601_ok : checkTreeNode 11 72 11 [3,1,8,0,2,10,7,6,0,5] [] [] t136601 = true := by
  decide +kernel
def t136600 : CertTree := (.conflictDup 0 3 3 5)
theorem t136600_ok : checkTreeNode 11 72 11 [3,1,8,10,2,0,7,6,0,5] [] [] t136600 = true := by
  decide +kernel
def t136599 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136599_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,7,6,0,5] [10] [] t136599 = true := by
  decide +kernel
def t136598 : CertTree := (.conflictDup 4 7 7 10)
theorem t136598_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,10,6,8,5] [] [] t136598 = true := by
  decide +kernel
def t136597 : CertTree := (.conflictDup 3 6 7 10)
theorem t136597_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,0,6,8,5] [] [] t136597 = true := by
  decide +kernel
def t136596 : CertTree := (.conflictDup 0 3 7 9)
theorem t136596_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,0,6,8,5] [] [] t136596 = true := by
  decide +kernel
def t136595 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136595_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,0,6,8,5] [10] [] t136595 = true := by
  decide +kernel
def t136594 : CertTree := (.conflictDup 5 7 8 10)
theorem t136594_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,8,6,10,5] [] [] t136594 = true := by
  decide +kernel
def t136593 : CertTree := (.dual 12 [(1,p 0x15292814938a498524a34618830c2)] [])
theorem t136593_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,8,6,0,5] [] [] t136593 = true := by
  decide +kernel
def t136592 : CertTree := (.conflictDup 0 3 6 8)
theorem t136592_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,8,6,0,5] [] [] t136592 = true := by
  decide +kernel
def t136591 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t136591_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,8,6,0,5] [10] [] t136591 = true := by
  decide +kernel
def t136590 : CertTree := (.branch false t171912 [(2,t171913),(5,t171914)])
theorem t136590_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,10,6,8,5] [] [] t136590 = true := by
  dsimp only [t136590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171912_ok,t171913_ok,t171914_ok]
  decide +kernel
def t136589 : CertTree := (.conflictDup 3 6 7 10)
theorem t136589_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,0,6,8,5] [] [] t136589 = true := by
  decide +kernel
def t136588 : CertTree := (.conflictDup 2 5 7 10)
theorem t136588_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,0,6,8,5] [] [] t136588 = true := by
  decide +kernel
def t136587 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136587_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,0,6,8,5] [10] [] t136587 = true := by
  decide +kernel
def t136586 : CertTree := (.branch false t171909 [(2,t171910),(5,t171911)])
theorem t136586_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,8,6,10,5] [] [] t136586 = true := by
  dsimp only [t136586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171909_ok,t171910_ok,t171911_ok]
  decide +kernel
def t136585 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t136585_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,8,6,0,5] [] [] t136585 = true := by
  decide +kernel
def t136584 : CertTree := (.conflictDup 0 3 6 8)
theorem t136584_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,8,6,0,5] [] [] t136584 = true := by
  decide +kernel
def t136583 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136583_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,8,6,0,5] [10] [] t136583 = true := by
  decide +kernel
def t136582 : CertTree := (.advance 0 3 t171908)
theorem t136582_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,10,6,9,5] [] [] t136582 = true := by
  dsimp only [t136582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171908_ok]
  decide +kernel
def t136581 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t136581_ok : checkTreeNode 11 72 11 [3,1,7,0,2,10,0,6,9,5] [] [] t136581 = true := by
  decide +kernel
def t136580 : CertTree := (.conflictDup 1 5 7 10)
theorem t136580_ok : checkTreeNode 11 72 11 [3,1,7,10,2,0,0,6,9,5] [] [] t136580 = true := by
  decide +kernel
def t136579 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t136579_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,0,6,9,5] [10] [] t136579 = true := by
  decide +kernel
def t136578 : CertTree := (.conflictDup 6 8 8 10)
theorem t136578_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,9,6,10,5] [] [] t136578 = true := by
  decide +kernel
def t136577 : CertTree := (.dual 9 [(1,p 0xa94940a49c68a41852082902),(3,p 0x4a52)] [])
theorem t136577_ok : checkTreeNode 11 72 11 [3,1,7,0,2,10,9,6,0,5] [] [] t136577 = true := by
  decide +kernel
def t136576 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136576_ok : checkTreeNode 11 72 11 [3,1,7,10,2,0,9,6,0,5] [] [] t136576 = true := by
  decide +kernel
def t136575 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136575_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,9,6,0,5] [10] [] t136575 = true := by
  decide +kernel
def t97851 : CertTree := (.branch false t136738 [(3,t136739),(5,t136740),(6,t136741)])
theorem t97851_ok : checkTreeNode 11 72 10 [4,1,6,0,2,0,0,8,9,3] [] [] t97851 = true := by
  dsimp only [t97851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136738_ok,t136739_ok,t136740_ok,t136741_ok]
  decide +kernel
def t97850 : CertTree := (.branch false t136734 [(3,t136735),(5,t136736),(8,t136737)])
theorem t97850_ok : checkTreeNode 11 72 10 [4,1,6,0,2,0,9,8,0,3] [] [] t97850 = true := by
  dsimp only [t97850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136734_ok,t136735_ok,t136736_ok,t136737_ok]
  decide +kernel
def t97849 : CertTree := (.conflictDup 0 3 4 6)
theorem t97849_ok : checkTreeNode 11 72 10 [4,1,6,0,2,9,0,8,0,3] [] [] t97849 = true := by
  decide +kernel
def t97848 : CertTree := (.conflictDup 0 3 3 5)
theorem t97848_ok : checkTreeNode 11 72 10 [4,1,6,9,2,0,0,8,0,3] [] [] t97848 = true := by
  decide +kernel
def t97847 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t97847_ok : checkTreeNode 11 72 10 [4,1,6,0,2,0,0,8,0,3] [9] [] t97847 = true := by
  decide +kernel
def t97846 : CertTree := (.branch false t136730 [(3,t136731),(5,t136732),(7,t136733)])
theorem t97846_ok : checkTreeNode 11 72 10 [4,1,6,0,2,0,8,0,9,3] [] [] t97846 = true := by
  dsimp only [t97846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136730_ok,t136731_ok,t136732_ok,t136733_ok]
  decide +kernel
def t97845 : CertTree := (.branch false t136726 [(3,t136727),(5,t136728),(8,t136729)])
theorem t97845_ok : checkTreeNode 11 72 10 [4,1,6,0,2,0,8,9,0,3] [] [] t97845 = true := by
  dsimp only [t97845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136726_ok,t136727_ok,t136728_ok,t136729_ok]
  decide +kernel
def t97844 : CertTree := (.conflictDup 0 3 4 6)
theorem t97844_ok : checkTreeNode 11 72 10 [4,1,6,0,2,9,8,0,0,3] [] [] t97844 = true := by
  decide +kernel
def t97843 : CertTree := (.conflictDup 0 3 3 5)
theorem t97843_ok : checkTreeNode 11 72 10 [4,1,6,9,2,0,8,0,0,3] [] [] t97843 = true := by
  decide +kernel
def t97842 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t97842_ok : checkTreeNode 11 72 10 [4,1,6,0,2,0,8,0,0,3] [9] [] t97842 = true := by
  decide +kernel
def t97760 : CertTree := (.conflictDup 4 6 8 10)
theorem t97760_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,8,7,6,5] [] [] t97760 = true := by
  decide +kernel
def t97759 : CertTree := (.conflictDup 3 5 8 10)
theorem t97759_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,8,7,6,5] [] [] t97759 = true := by
  decide +kernel
def t97758 : CertTree := (.conflictDup 0 3 7 9)
theorem t97758_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,8,7,6,5] [] [] t97758 = true := by
  decide +kernel
def t97757 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97757_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,8,7,6,5] [9] [] t97757 = true := by
  decide +kernel
def t97756 : CertTree := (.advance 4 6 t136639)
theorem t97756_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,9,7,6,5] [] [] t97756 = true := by
  dsimp only [t97756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136639_ok]
  decide +kernel
def t97755 : CertTree := (.conflictDup 3 5 8 10)
theorem t97755_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,0,7,6,5] [] [] t97755 = true := by
  decide +kernel
def t97754 : CertTree := (.conflictDup 0 3 7 9)
theorem t97754_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,0,7,6,5] [] [] t97754 = true := by
  decide +kernel
def t97753 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97753_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,0,7,6,5] [9] [] t97753 = true := by
  decide +kernel
def t97752 : CertTree := (.advance 3 5 t136638)
theorem t97752_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,9,7,6,5] [] [] t97752 = true := by
  dsimp only [t97752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136638_ok]
  decide +kernel
def t97751 : CertTree := (.conflictDup 4 6 8 10)
theorem t97751_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,0,7,6,5] [] [] t97751 = true := by
  decide +kernel
def t97750 : CertTree := (.conflictDup 1 4 7 10)
theorem t97750_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,0,7,6,5] [] [] t97750 = true := by
  decide +kernel
def t97749 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97749_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,0,7,6,5] [9] [] t97749 = true := by
  decide +kernel
def t97748 : CertTree := (.conflictDup 4 6 8 10)
theorem t97748_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,7,8,6,5] [] [] t97748 = true := by
  decide +kernel
def t97747 : CertTree := (.conflictDup 3 5 8 10)
theorem t97747_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,7,8,6,5] [] [] t97747 = true := by
  decide +kernel
def t97746 : CertTree := (.advance 1 3 t136637)
theorem t97746_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,7,8,6,5] [] [] t97746 = true := by
  dsimp only [t97746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136637_ok]
  decide +kernel
def t97745 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97745_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,7,8,6,5] [9] [] t97745 = true := by
  decide +kernel
def t97744 : CertTree := (.conflictDup 5 7 7 9)
theorem t97744_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,7,9,6,5] [] [] t97744 = true := by
  decide +kernel
def t97743 : CertTree := (.conflictDup 3 5 8 10)
theorem t97743_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,7,0,6,5] [] [] t97743 = true := by
  decide +kernel
def t97742 : CertTree := (.conflictDup 1 3 4 6)
theorem t97742_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,7,0,6,5] [] [] t97742 = true := by
  decide +kernel
def t97741 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t97741_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,7,0,6,5] [9] [] t97741 = true := by
  decide +kernel
def t97740 : CertTree := (.advance 3 5 t136636)
theorem t97740_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,7,9,6,5] [] [] t97740 = true := by
  dsimp only [t97740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136636_ok]
  decide +kernel
def t97739 : CertTree := (.conflictDup 4 6 8 10)
theorem t97739_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,7,0,6,5] [] [] t97739 = true := by
  decide +kernel
def t97738 : CertTree := (.conflictDup 1 3 3 5)
theorem t97738_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,7,0,6,5] [] [] t97738 = true := by
  decide +kernel
def t97737 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t97737_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,7,0,6,5] [9] [] t97737 = true := by
  decide +kernel
def t97736 : CertTree := (.branch false t136632 [(3,t136633),(5,t136634),(7,t136635)])
theorem t97736_ok : checkTreeNode 11 72 10 [3,1,8,0,2,0,7,0,6,5] [] [] t97736 = true := by
  dsimp only [t97736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136632_ok,t136633_ok,t136634_ok,t136635_ok]
  decide +kernel
def t97735 : CertTree := (.branch false t136628 [(2,t136629),(3,t136630),(6,t136631)])
theorem t97735_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,0,8,6,5] [] [] t97735 = true := by
  dsimp only [t97735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136628_ok,t136629_ok,t136630_ok,t136631_ok]
  decide +kernel
def t97734 : CertTree := (.branch false t136624 [(2,t136625),(3,t136626),(7,t136627)])
theorem t97734_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,8,0,6,5] [] [] t97734 = true := by
  dsimp only [t97734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136624_ok,t136625_ok,t136626_ok,t136627_ok]
  decide +kernel
def t97733 : CertTree := (.advance 3 5 t136623)
theorem t97733_ok : checkTreeNode 11 72 10 [3,1,0,8,2,7,0,0,6,5] [] [] t97733 = true := by
  dsimp only [t97733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136623_ok]
  decide +kernel
def t97732 : CertTree := (.branch false t136619 [(2,t136620),(5,t136621),(6,t136622)])
theorem t97732_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,0,8,6,5] [] [] t97732 = true := by
  dsimp only [t97732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136619_ok,t136620_ok,t136621_ok,t136622_ok]
  decide +kernel
def t97731 : CertTree := (.branch false t136615 [(2,t136616),(5,t136617),(7,t136618)])
theorem t97731_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,8,0,6,5] [] [] t97731 = true := by
  dsimp only [t97731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136615_ok,t136616_ok,t136617_ok,t136618_ok]
  decide +kernel
def t97730 : CertTree := (.advance 4 6 t136614)
theorem t97730_ok : checkTreeNode 11 72 10 [3,1,0,7,2,8,0,0,6,5] [] [] t97730 = true := by
  dsimp only [t97730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136614_ok]
  decide +kernel
def t97729 : CertTree := (.branch false t136611 [(2,t136612),(3,t136613)])
theorem t97729_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,8,6,7,5] [] [] t97729 = true := by
  dsimp only [t97729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136611_ok,t136612_ok,t136613_ok]
  decide +kernel
def t97728 : CertTree := (.branch false t136608 [(2,t136609),(5,t136610)])
theorem t97728_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,8,6,7,5] [] [] t97728 = true := by
  dsimp only [t97728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136608_ok,t136609_ok,t136610_ok]
  decide +kernel
def t97727 : CertTree := (.conflictDup 0 3 7 9)
theorem t97727_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,8,6,7,5] [] [] t97727 = true := by
  decide +kernel
def t97726 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97726_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,8,6,7,5] [9] [] t97726 = true := by
  decide +kernel
def t97725 : CertTree := (.advance 4 6 t136607)
theorem t97725_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,9,6,7,5] [] [] t97725 = true := by
  dsimp only [t97725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136607_ok]
  decide +kernel
def t97724 : CertTree := (.advance 4 6 t136606)
theorem t97724_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,0,6,7,5] [] [] t97724 = true := by
  dsimp only [t97724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136606_ok]
  decide +kernel
def t97723 : CertTree := (.conflictDup 0 3 7 9)
theorem t97723_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,0,6,7,5] [] [] t97723 = true := by
  decide +kernel
def t97722 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97722_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,0,6,7,5] [9] [] t97722 = true := by
  decide +kernel
def t97721 : CertTree := (.advance 3 5 t136605)
theorem t97721_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,9,6,7,5] [] [] t97721 = true := by
  dsimp only [t97721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136605_ok]
  decide +kernel
def t97720 : CertTree := (.advance 3 5 t136604)
theorem t97720_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,0,6,7,5] [] [] t97720 = true := by
  dsimp only [t97720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136604_ok]
  decide +kernel
def t97719 : CertTree := (.conflictDup 1 4 7 10)
theorem t97719_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,0,6,7,5] [] [] t97719 = true := by
  decide +kernel
def t97718 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97718_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,0,6,7,5] [9] [] t97718 = true := by
  decide +kernel
def t97717 : CertTree := (.conflictDup 5 7 7 9)
theorem t97717_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,7,6,9,5] [] [] t97717 = true := by
  decide +kernel
def t97716 : CertTree := (.dual 20 [(1,p 0xa94940a49c4a4c34518828c2),(1,p 0x54a4a0524e34518828c2),(7,p 0x4a52)] [])
theorem t97716_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,7,6,0,5] [] [] t97716 = true := by
  decide +kernel
def t97715 : CertTree := (.conflictDup 0 3 6 8)
theorem t97715_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,7,6,0,5] [] [] t97715 = true := by
  decide +kernel
def t97714 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t97714_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,7,6,0,5] [9] [] t97714 = true := by
  decide +kernel
def t97713 : CertTree := (.advance 3 5 t136603)
theorem t97713_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,7,6,9,5] [] [] t97713 = true := by
  dsimp only [t97713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136603_ok]
  decide +kernel
def t97712 : CertTree := (.dual 20 [(1,p 0xa94940a49c4a4c34518828c2),(1,p 0x54a4a0524e34518828c2),(7,p 0x4a52)] [])
theorem t97712_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,7,6,0,5] [] [] t97712 = true := by
  decide +kernel
def t97711 : CertTree := (.conflictDup 0 3 6 8)
theorem t97711_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,7,6,0,5] [] [] t97711 = true := by
  decide +kernel
def t97710 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97710_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,7,6,0,5] [9] [] t97710 = true := by
  decide +kernel
def t97709 : CertTree := (.branch false t136599 [(3,t136600),(5,t136601),(8,t136602)])
theorem t97709_ok : checkTreeNode 11 72 10 [3,1,8,0,2,0,7,6,0,5] [] [] t97709 = true := by
  dsimp only [t97709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136599_ok,t136600_ok,t136601_ok,t136602_ok]
  decide +kernel
def t97708 : CertTree := (.branch false t136595 [(2,t136596),(3,t136597),(6,t136598)])
theorem t97708_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,0,6,8,5] [] [] t97708 = true := by
  dsimp only [t97708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136595_ok,t136596_ok,t136597_ok,t136598_ok]
  decide +kernel
def t97707 : CertTree := (.branch false t136591 [(2,t136592),(3,t136593),(8,t136594)])
theorem t97707_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,8,6,0,5] [] [] t97707 = true := by
  dsimp only [t97707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136591_ok,t136592_ok,t136593_ok,t136594_ok]
  decide +kernel
def t97706 : CertTree := (.branch false t136587 [(2,t136588),(5,t136589),(6,t136590)])
theorem t97706_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,0,6,8,5] [] [] t97706 = true := by
  dsimp only [t97706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136587_ok,t136588_ok,t136589_ok,t136590_ok]
  decide +kernel
def t97705 : CertTree := (.branch false t136583 [(2,t136584),(5,t136585),(8,t136586)])
theorem t97705_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,8,6,0,5] [] [] t97705 = true := by
  dsimp only [t97705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136583_ok,t136584_ok,t136585_ok,t136586_ok]
  decide +kernel
def t97704 : CertTree := (.branch false t136579 [(3,t136580),(5,t136581),(6,t136582)])
theorem t97704_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,0,6,9,5] [] [] t97704 = true := by
  dsimp only [t97704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136579_ok,t136580_ok,t136581_ok,t136582_ok]
  decide +kernel
def t97703 : CertTree := (.branch false t136575 [(3,t136576),(5,t136577),(8,t136578)])
theorem t97703_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,9,6,0,5] [] [] t97703 = true := by
  dsimp only [t97703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136575_ok,t136576_ok,t136577_ok,t136578_ok]
  decide +kernel
def t97702 : CertTree := (.conflictDup 0 3 4 6)
theorem t97702_ok : checkTreeNode 11 72 10 [3,1,7,0,2,9,0,6,0,5] [] [] t97702 = true := by
  decide +kernel
def t97701 : CertTree := (.conflictDup 0 3 3 5)
theorem t97701_ok : checkTreeNode 11 72 10 [3,1,7,9,2,0,0,6,0,5] [] [] t97701 = true := by
  decide +kernel
def t97700 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t97700_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,0,6,0,5] [9] [] t97700 = true := by
  decide +kernel
def t60027 : CertTree := (.conflictDup 0 3 8 10)
theorem t60027_ok : checkTreeNode 11 72 9 [4,1,6,0,2,0,0,0,8,3] [] [] t60027 = true := by
  decide +kernel
def t60026 : CertTree := (.branch false t97847 [(3,t97848),(5,t97849),(6,t97850),(8,t97851)])
theorem t60026_ok : checkTreeNode 11 72 9 [4,1,6,0,2,0,0,8,0,3] [] [] t60026 = true := by
  dsimp only [t60026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97847_ok,t97848_ok,t97849_ok,t97850_ok,t97851_ok]
  decide +kernel
def t60025 : CertTree := (.branch false t97842 [(3,t97843),(5,t97844),(7,t97845),(8,t97846)])
theorem t60025_ok : checkTreeNode 11 72 9 [4,1,6,0,2,0,8,0,0,3] [] [] t60025 = true := by
  dsimp only [t60025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97842_ok,t97843_ok,t97844_ok,t97845_ok,t97846_ok]
  decide +kernel
def t60024 : CertTree := (.dual 10000 [(588,p 0xaaa990730839468c41862082902),(3530,p 0x1544739c2108),(2353,p 0x2239ce)] [])
theorem t60024_ok : checkTreeNode 11 72 9 [4,1,6,0,2,8,0,0,0,3] [] [] t60024 = true := by
  decide +kernel
def t60023 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t60023_ok : checkTreeNode 11 72 9 [4,1,6,8,2,0,0,0,0,3] [] [] t60023 = true := by
  decide +kernel
def t60022 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t60022_ok : checkTreeNode 11 72 9 [4,1,6,0,2,0,0,0,0,3] [8] [] t60022 = true := by
  decide +kernel
def t59920 : CertTree := (.branch false t97757 [(2,t97758),(3,t97759),(5,t97760)])
theorem t59920_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,8,7,6,5] [] [] t59920 = true := by
  dsimp only [t59920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97757_ok,t97758_ok,t97759_ok,t97760_ok]
  decide +kernel
def t59919 : CertTree := (.branch false t97753 [(2,t97754),(3,t97755),(6,t97756)])
theorem t59919_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,0,7,6,5] [] [] t59919 = true := by
  dsimp only [t59919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97753_ok,t97754_ok,t97755_ok,t97756_ok]
  decide +kernel
def t59918 : CertTree := (.branch false t97749 [(2,t97750),(5,t97751),(6,t97752)])
theorem t59918_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,0,7,6,5] [] [] t59918 = true := by
  dsimp only [t59918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97749_ok,t97750_ok,t97751_ok,t97752_ok]
  decide +kernel
def t59917 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t59917_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,0,7,6,5] [] [] t59917 = true := by
  decide +kernel
def t59916 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59916_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,0,7,6,5] [8] [] t59916 = true := by
  decide +kernel
def t59915 : CertTree := (.branch false t97745 [(2,t97746),(3,t97747),(5,t97748)])
theorem t59915_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,8,6,5] [] [] t59915 = true := by
  dsimp only [t59915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97745_ok,t97746_ok,t97747_ok,t97748_ok]
  decide +kernel
def t59914 : CertTree := (.branch false t97741 [(2,t97742),(3,t97743),(7,t97744)])
theorem t59914_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,7,0,6,5] [] [] t59914 = true := by
  dsimp only [t59914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97741_ok,t97742_ok,t97743_ok,t97744_ok]
  decide +kernel
def t59913 : CertTree := (.branch false t97737 [(2,t97738),(5,t97739),(7,t97740)])
theorem t59913_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,7,0,6,5] [] [] t59913 = true := by
  dsimp only [t59913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97737_ok,t97738_ok,t97739_ok,t97740_ok]
  decide +kernel
def t59912 : CertTree := (.advance 1 3 t97736)
theorem t59912_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,7,0,6,5] [] [] t59912 = true := by
  dsimp only [t59912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97736_ok]
  decide +kernel
def t59911 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59911_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,0,6,5] [8] [] t59911 = true := by
  decide +kernel
def t59910 : CertTree := (.advance 4 6 t97735)
theorem t59910_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,8,6,5] [] [] t59910 = true := by
  dsimp only [t59910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97735_ok]
  decide +kernel
def t59909 : CertTree := (.advance 4 6 t97734)
theorem t59909_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,8,0,6,5] [] [] t59909 = true := by
  dsimp only [t59909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97734_ok]
  decide +kernel
def t59908 : CertTree := (.advance 4 6 t97733)
theorem t59908_ok : checkTreeNode 11 72 9 [3,1,0,8,2,7,0,0,6,5] [] [] t59908 = true := by
  dsimp only [t59908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97733_ok]
  decide +kernel
def t59907 : CertTree := (.conflictDup 1 3 4 6)
theorem t59907_ok : checkTreeNode 11 72 9 [3,1,8,0,2,7,0,0,6,5] [] [] t59907 = true := by
  decide +kernel
def t59906 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t59906_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,0,6,5] [8] [] t59906 = true := by
  decide +kernel
def t59905 : CertTree := (.advance 3 5 t97732)
theorem t59905_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,8,6,5] [] [] t59905 = true := by
  dsimp only [t59905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97732_ok]
  decide +kernel
def t59904 : CertTree := (.advance 3 5 t97731)
theorem t59904_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,8,0,6,5] [] [] t59904 = true := by
  dsimp only [t59904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97731_ok]
  decide +kernel
def t59903 : CertTree := (.advance 3 5 t97730)
theorem t59903_ok : checkTreeNode 11 72 9 [3,1,0,7,2,8,0,0,6,5] [] [] t59903 = true := by
  dsimp only [t59903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97730_ok]
  decide +kernel
def t59902 : CertTree := (.conflictDup 1 3 3 5)
theorem t59902_ok : checkTreeNode 11 72 9 [3,1,8,7,2,0,0,0,6,5] [] [] t59902 = true := by
  decide +kernel
def t59901 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t59901_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,0,6,5] [8] [] t59901 = true := by
  decide +kernel
def t59900 : CertTree := (.branch false t97726 [(2,t97727),(3,t97728),(5,t97729)])
theorem t59900_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,8,6,7,5] [] [] t59900 = true := by
  dsimp only [t59900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97726_ok,t97727_ok,t97728_ok,t97729_ok]
  decide +kernel
def t59899 : CertTree := (.branch false t97722 [(2,t97723),(3,t97724),(6,t97725)])
theorem t59899_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,0,6,7,5] [] [] t59899 = true := by
  dsimp only [t59899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97722_ok,t97723_ok,t97724_ok,t97725_ok]
  decide +kernel
def t59898 : CertTree := (.branch false t97718 [(2,t97719),(5,t97720),(6,t97721)])
theorem t59898_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,0,6,7,5] [] [] t59898 = true := by
  dsimp only [t59898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97718_ok,t97719_ok,t97720_ok,t97721_ok]
  decide +kernel
def t59897 : CertTree := (.conflictDup 0 3 8 10)
theorem t59897_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,0,6,7,5] [] [] t59897 = true := by
  decide +kernel
def t59896 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59896_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,0,6,7,5] [8] [] t59896 = true := by
  decide +kernel
def t59895 : CertTree := (.conflictDup 6 8 8 10)
theorem t59895_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,6,8,5] [] [] t59895 = true := by
  decide +kernel
def t59894 : CertTree := (.branch false t97714 [(2,t97715),(3,t97716),(8,t97717)])
theorem t59894_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,7,6,0,5] [] [] t59894 = true := by
  dsimp only [t59894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97714_ok,t97715_ok,t97716_ok,t97717_ok]
  decide +kernel
def t59893 : CertTree := (.branch false t97710 [(2,t97711),(5,t97712),(8,t97713)])
theorem t59893_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,7,6,0,5] [] [] t59893 = true := by
  dsimp only [t59893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97710_ok,t97711_ok,t97712_ok,t97713_ok]
  decide +kernel
def t59892 : CertTree := (.advance 1 3 t97709)
theorem t59892_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,7,6,0,5] [] [] t59892 = true := by
  dsimp only [t59892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97709_ok]
  decide +kernel
def t59891 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59891_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,7,6,0,5] [8] [] t59891 = true := by
  decide +kernel
def t59890 : CertTree := (.advance 4 6 t97708)
theorem t59890_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,6,8,5] [] [] t59890 = true := by
  dsimp only [t59890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97708_ok]
  decide +kernel
def t59889 : CertTree := (.advance 4 6 t97707)
theorem t59889_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,8,6,0,5] [] [] t59889 = true := by
  dsimp only [t59889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97707_ok]
  decide +kernel
def t59888 : CertTree := (.dual 9999 [(417,p 0x54a4a0a94730939441c834618830c2),(416,p 0x54a4a0a92730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t59888_ok : checkTreeNode 11 72 9 [3,1,0,8,2,7,0,6,0,5] [] [] t59888 = true := by
  decide +kernel
def t59887 : CertTree := (.conflictDup 1 3 4 6)
theorem t59887_ok : checkTreeNode 11 72 9 [3,1,8,0,2,7,0,6,0,5] [] [] t59887 = true := by
  decide +kernel
def t59886 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t59886_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,0,6,0,5] [8] [] t59886 = true := by
  decide +kernel
def t59885 : CertTree := (.advance 3 5 t97706)
theorem t59885_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,6,8,5] [] [] t59885 = true := by
  dsimp only [t59885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97706_ok]
  decide +kernel
def t59884 : CertTree := (.advance 3 5 t97705)
theorem t59884_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,8,6,0,5] [] [] t59884 = true := by
  dsimp only [t59884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97705_ok]
  decide +kernel
def t59883 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t59883_ok : checkTreeNode 11 72 9 [3,1,0,7,2,8,0,6,0,5] [] [] t59883 = true := by
  decide +kernel
def t59882 : CertTree := (.conflictDup 1 3 3 5)
theorem t59882_ok : checkTreeNode 11 72 9 [3,1,8,7,2,0,0,6,0,5] [] [] t59882 = true := by
  decide +kernel
def t59881 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59881_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,0,6,0,5] [8] [] t59881 = true := by
  decide +kernel
def t59880 : CertTree := (.branch false t97700 [(3,t97701),(5,t97702),(6,t97703),(8,t97704)])
theorem t59880_ok : checkTreeNode 11 72 9 [3,1,7,0,2,0,0,6,0,5] [] [] t59880 = true := by
  dsimp only [t59880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97700_ok,t97701_ok,t97702_ok,t97703_ok,t97704_ok]
  decide +kernel
def t30560 : CertTree := (.branch false t60022 [(3,t60023),(5,t60024),(6,t60025),(7,t60026),(8,t60027)])
theorem t30560_ok : checkTreeNode 11 72 8 [4,1,6,0,2,0,0,0,0,3] [] [] t30560 = true := by
  dsimp only [t30560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60022_ok,t60023_ok,t60024_ok,t60025_ok,t60026_ok,t60027_ok]
  decide +kernel
def t30489 : CertTree := (.branch false t59916 [(2,t59917),(3,t59918),(5,t59919),(6,t59920)])
theorem t30489_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,7,6,5] [] [] t30489 = true := by
  dsimp only [t30489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59916_ok,t59917_ok,t59918_ok,t59919_ok,t59920_ok]
  decide +kernel
def t30488 : CertTree := (.branch false t59911 [(2,t59912),(3,t59913),(5,t59914),(7,t59915)])
theorem t30488_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,7,0,6,5] [] [] t30488 = true := by
  dsimp only [t30488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59911_ok,t59912_ok,t59913_ok,t59914_ok,t59915_ok]
  decide +kernel
def t30487 : CertTree := (.branch false t59906 [(2,t59907),(3,t59908),(6,t59909),(7,t59910)])
theorem t30487_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,0,0,6,5] [] [] t30487 = true := by
  dsimp only [t30487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59906_ok,t59907_ok,t59908_ok,t59909_ok,t59910_ok]
  decide +kernel
def t30486 : CertTree := (.branch false t59901 [(2,t59902),(5,t59903),(6,t59904),(7,t59905)])
theorem t30486_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,0,0,6,5] [] [] t30486 = true := by
  dsimp only [t30486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59901_ok,t59902_ok,t59903_ok,t59904_ok,t59905_ok]
  decide +kernel
def t30485 : CertTree := (.conflictDup 0 3 8 10)
theorem t30485_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,0,0,6,5] [] [] t30485 = true := by
  decide +kernel
def t30484 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t30484_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,0,6,5] [7] [] t30484 = true := by
  decide +kernel
def t30483 : CertTree := (.branch false t59896 [(2,t59897),(3,t59898),(5,t59899),(6,t59900)])
theorem t30483_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,6,7,5] [] [] t30483 = true := by
  dsimp only [t30483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59896_ok,t59897_ok,t59898_ok,t59899_ok,t59900_ok]
  decide +kernel
def t30482 : CertTree := (.branch false t59891 [(2,t59892),(3,t59893),(5,t59894),(8,t59895)])
theorem t30482_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,7,6,0,5] [] [] t30482 = true := by
  dsimp only [t30482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59891_ok,t59892_ok,t59893_ok,t59894_ok,t59895_ok]
  decide +kernel
def t30481 : CertTree := (.branch false t59886 [(2,t59887),(3,t59888),(6,t59889),(8,t59890)])
theorem t30481_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,0,6,0,5] [] [] t30481 = true := by
  dsimp only [t30481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59886_ok,t59887_ok,t59888_ok,t59889_ok,t59890_ok]
  decide +kernel
def t30480 : CertTree := (.branch false t59881 [(2,t59882),(5,t59883),(6,t59884),(8,t59885)])
theorem t30480_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,0,6,0,5] [] [] t30480 = true := by
  dsimp only [t30480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59881_ok,t59882_ok,t59883_ok,t59884_ok,t59885_ok]
  decide +kernel
def t30479 : CertTree := (.advance 1 3 t59880)
theorem t30479_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,0,6,0,5] [] [] t30479 = true := by
  dsimp only [t30479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59880_ok]
  decide +kernel
def t30478 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t30478_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,0,6,0,5] [7] [] t30478 = true := by
  decide +kernel
def t12666 : CertTree := (.advance 1 3 t30560)
theorem t12666_ok : checkTreeNode 11 72 7 [4,1,6,0,2,0,0,0,0,3] [] [] t12666 = true := by
  dsimp only [t12666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30560_ok]
  decide +kernel
def t12665 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t12665_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,0,0,0,3] [6] [] t12665 = true := by
  decide +kernel
def t12609 : CertTree := (.branch false t30484 [(2,t30485),(3,t30486),(5,t30487),(6,t30488),(7,t30489)])
theorem t12609_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,0,0,6,5] [] [] t12609 = true := by
  dsimp only [t12609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30484_ok,t30485_ok,t30486_ok,t30487_ok,t30488_ok,t30489_ok]
  decide +kernel
def t12608 : CertTree := (.branch false t30478 [(2,t30479),(3,t30480),(5,t30481),(6,t30482),(8,t30483)])
theorem t12608_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,0,6,0,5] [] [] t12608 = true := by
  dsimp only [t12608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30478_ok,t30479_ok,t30480_ok,t30481_ok,t30482_ok,t30483_ok]
  decide +kernel
end Pure11L72
