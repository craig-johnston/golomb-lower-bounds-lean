import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227573 : CertTree := (.conflictDup 3 6 7 10)
theorem t227573_ok : checkTreeNode 11 72 16 [3,1,7,15,2,10,6,13,9,5] [] [] t227573 = true := by
  decide +kernel
def t227572 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227572_ok : checkTreeNode 11 72 16 [3,1,7,0,2,10,6,13,9,5] [15] [] t227572 = true := by
  decide +kernel
def t224086 : CertTree := (.branch false t227572 [(3,t227573)])
theorem t224086_ok : checkTreeNode 11 72 15 [3,1,7,0,2,10,6,13,9,5] [] [] t224086 = true := by
  dsimp only [t224086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227572_ok,t227573_ok]
  decide +kernel
def t224085 : CertTree := (.conflictDup 2 5 7 10)
theorem t224085_ok : checkTreeNode 11 72 15 [3,1,14,9,2,6,10,13,7,5] [] [] t224085 = true := by
  decide +kernel
def t224084 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224084_ok : checkTreeNode 11 72 15 [3,1,0,9,2,6,10,13,7,5] [14] [] t224084 = true := by
  decide +kernel
def t224083 : CertTree := (.conflictDup 2 4 7 9)
theorem t224083_ok : checkTreeNode 11 72 15 [3,1,14,6,2,9,10,13,7,5] [] [] t224083 = true := by
  decide +kernel
def t224082 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224082_ok : checkTreeNode 11 72 15 [3,1,0,6,2,9,10,13,7,5] [14] [] t224082 = true := by
  decide +kernel
def t215830 : CertTree := (.conflictDup 3 7 7 10)
theorem t215830_ok : checkTreeNode 11 72 14 [3,1,0,9,2,8,6,13,7,5] [] [] t215830 = true := by
  decide +kernel
def t215829 : CertTree := (.conflictDup 1 3 5 7)
theorem t215829_ok : checkTreeNode 11 72 14 [3,1,13,9,2,8,6,0,7,5] [] [] t215829 = true := by
  decide +kernel
def t215828 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215828_ok : checkTreeNode 11 72 14 [3,1,0,9,2,8,6,0,7,5] [13] [] t215828 = true := by
  decide +kernel
def t215827 : CertTree := (.conflictDup 3 7 7 10)
theorem t215827_ok : checkTreeNode 11 72 14 [3,1,0,8,2,9,6,13,7,5] [] [] t215827 = true := by
  decide +kernel
def t215826 : CertTree := (.conflictDup 0 3 4 7)
theorem t215826_ok : checkTreeNode 11 72 14 [3,1,13,8,2,9,6,0,7,5] [] [] t215826 = true := by
  decide +kernel
def t215825 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215825_ok : checkTreeNode 11 72 14 [3,1,0,8,2,9,6,0,7,5] [13] [] t215825 = true := by
  decide +kernel
def t215824 : CertTree := (.advance 8 10 t224086)
theorem t215824_ok : checkTreeNode 11 72 14 [3,1,7,0,2,10,6,13,9,5] [] [] t215824 = true := by
  dsimp only [t215824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224086_ok]
  decide +kernel
def t215823 : CertTree := (.dual 5 [(1,p 0x2a4a0e)] [])
theorem t215823_ok : checkTreeNode 11 72 14 [3,1,7,13,2,10,6,0,9,5] [] [] t215823 = true := by
  decide +kernel
def t215822 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215822_ok : checkTreeNode 11 72 14 [3,1,7,0,2,10,6,0,9,5] [13] [] t215822 = true := by
  decide +kernel
def t215821 : CertTree := (.conflictDup 4 7 7 10)
theorem t215821_ok : checkTreeNode 11 72 14 [3,1,10,0,2,6,13,9,7,5] [] [] t215821 = true := by
  decide +kernel
def t215820 : CertTree := (.conflictDup 3 6 7 10)
theorem t215820_ok : checkTreeNode 11 72 14 [3,1,10,13,2,6,0,9,7,5] [] [] t215820 = true := by
  decide +kernel
def t215819 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t215819_ok : checkTreeNode 11 72 14 [3,1,10,0,2,6,0,9,7,5] [13] [] t215819 = true := by
  decide +kernel
def t215818 : CertTree := (.branch false t224084 [(2,t224085)])
theorem t215818_ok : checkTreeNode 11 72 14 [3,1,0,9,2,6,10,13,7,5] [] [] t215818 = true := by
  dsimp only [t215818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224084_ok,t224085_ok]
  decide +kernel
def t215817 : CertTree := (.conflictDup 0 3 3 6)
theorem t215817_ok : checkTreeNode 11 72 14 [3,1,13,9,2,6,10,0,7,5] [] [] t215817 = true := by
  decide +kernel
def t215816 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215816_ok : checkTreeNode 11 72 14 [3,1,0,9,2,6,10,0,7,5] [13] [] t215816 = true := by
  decide +kernel
def t215815 : CertTree := (.branch false t224082 [(2,t224083)])
theorem t215815_ok : checkTreeNode 11 72 14 [3,1,0,6,2,9,10,13,7,5] [] [] t215815 = true := by
  dsimp only [t215815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224082_ok,t224083_ok]
  decide +kernel
def t215814 : CertTree := (.conflictDup 2 4 5 7)
theorem t215814_ok : checkTreeNode 11 72 14 [3,1,13,6,2,9,10,0,7,5] [] [] t215814 = true := by
  decide +kernel
def t215813 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215813_ok : checkTreeNode 11 72 14 [3,1,0,6,2,9,10,0,7,5] [13] [] t215813 = true := by
  decide +kernel
def t199167 : CertTree := (.branch false t215828 [(2,t215829),(7,t215830)])
theorem t199167_ok : checkTreeNode 11 72 13 [3,1,0,9,2,8,6,0,7,5] [] [] t199167 = true := by
  dsimp only [t199167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215828_ok,t215829_ok,t215830_ok]
  decide +kernel
def t199166 : CertTree := (.branch false t215825 [(2,t215826),(7,t215827)])
theorem t199166_ok : checkTreeNode 11 72 13 [3,1,0,8,2,9,6,0,7,5] [] [] t199166 = true := by
  dsimp only [t199166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215825_ok,t215826_ok,t215827_ok]
  decide +kernel
def t199165 : CertTree := (.conflictDup 0 4 7 10)
theorem t199165_ok : checkTreeNode 11 72 13 [3,1,12,7,2,11,6,8,10,5] [] [] t199165 = true := by
  decide +kernel
def t199164 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t199164_ok : checkTreeNode 11 72 13 [3,1,0,7,2,11,6,8,10,5] [12] [] t199164 = true := by
  decide +kernel
def t199163 : CertTree := (.conflictDup 4 6 8 10)
theorem t199163_ok : checkTreeNode 11 72 13 [3,1,7,0,2,12,6,10,9,5] [] [] t199163 = true := by
  decide +kernel
def t199162 : CertTree := (.conflictDup 3 5 8 10)
theorem t199162_ok : checkTreeNode 11 72 13 [3,1,7,12,2,0,6,10,9,5] [] [] t199162 = true := by
  decide +kernel
def t199161 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199161_ok : checkTreeNode 11 72 13 [3,1,7,0,2,0,6,10,9,5] [12] [] t199161 = true := by
  decide +kernel
def t199160 : CertTree := (.branch false t215822 [(3,t215823),(7,t215824)])
theorem t199160_ok : checkTreeNode 11 72 13 [3,1,7,0,2,10,6,0,9,5] [] [] t199160 = true := by
  dsimp only [t199160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215822_ok,t215823_ok,t215824_ok]
  decide +kernel
def t199159 : CertTree := (.branch false t215819 [(3,t215820),(6,t215821)])
theorem t199159_ok : checkTreeNode 11 72 13 [3,1,10,0,2,6,0,9,7,5] [] [] t199159 = true := by
  dsimp only [t199159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215819_ok,t215820_ok,t215821_ok]
  decide +kernel
def t199158 : CertTree := (.branch false t215816 [(2,t215817),(7,t215818)])
theorem t199158_ok : checkTreeNode 11 72 13 [3,1,0,9,2,6,10,0,7,5] [] [] t199158 = true := by
  dsimp only [t199158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215816_ok,t215817_ok,t215818_ok]
  decide +kernel
def t199157 : CertTree := (.conflictDup 4 7 8 10)
theorem t199157_ok : checkTreeNode 11 72 13 [3,1,10,0,2,6,9,7,12,5] [] [] t199157 = true := by
  decide +kernel
def t199156 : CertTree := (.conflictDup 2 4 5 8)
theorem t199156_ok : checkTreeNode 11 72 13 [3,1,10,12,2,6,9,7,0,5] [] [] t199156 = true := by
  decide +kernel
def t199155 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t199155_ok : checkTreeNode 11 72 13 [3,1,10,0,2,6,9,7,0,5] [12] [] t199155 = true := by
  decide +kernel
def t199154 : CertTree := (.conflictDup 5 7 7 9)
theorem t199154_ok : checkTreeNode 11 72 13 [3,1,9,0,2,6,12,7,11,5] [] [] t199154 = true := by
  decide +kernel
def t199153 : CertTree := (.conflictDup 2 5 7 10)
theorem t199153_ok : checkTreeNode 11 72 13 [3,1,9,12,2,6,0,7,11,5] [] [] t199153 = true := by
  decide +kernel
def t199152 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t199152_ok : checkTreeNode 11 72 13 [3,1,9,0,2,6,0,7,11,5] [12] [] t199152 = true := by
  decide +kernel
def t199151 : CertTree := (.conflictDup 5 7 8 10)
theorem t199151_ok : checkTreeNode 11 72 13 [3,1,9,0,2,6,11,7,12,5] [] [] t199151 = true := by
  decide +kernel
def t199150 : CertTree := (.conflictDup 1 5 5 8)
theorem t199150_ok : checkTreeNode 11 72 13 [3,1,9,12,2,6,11,7,0,5] [] [] t199150 = true := by
  decide +kernel
def t199149 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t199149_ok : checkTreeNode 11 72 13 [3,1,9,0,2,6,11,7,0,5] [12] [] t199149 = true := by
  decide +kernel
def t199148 : CertTree := (.branch false t215813 [(2,t215814),(7,t215815)])
theorem t199148_ok : checkTreeNode 11 72 13 [3,1,0,6,2,9,10,0,7,5] [] [] t199148 = true := by
  dsimp only [t199148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215813_ok,t215814_ok,t215815_ok]
  decide +kernel
def t171907 : CertTree := (.conflictDup 0 3 4 6)
theorem t171907_ok : checkTreeNode 11 72 12 [3,1,9,0,2,11,6,8,7,5] [] [] t171907 = true := by
  decide +kernel
def t171906 : CertTree := (.conflictDup 2 4 7 10)
theorem t171906_ok : checkTreeNode 11 72 12 [3,1,9,11,2,0,6,8,7,5] [] [] t171906 = true := by
  decide +kernel
def t171905 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t171905_ok : checkTreeNode 11 72 12 [3,1,9,0,2,0,6,8,7,5] [11] [] t171905 = true := by
  decide +kernel
def t171904 : CertTree := (.advance 8 10 t199167)
theorem t171904_ok : checkTreeNode 11 72 12 [3,1,0,9,2,8,6,0,7,5] [] [] t171904 = true := by
  dsimp only [t171904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199167_ok]
  decide +kernel
def t171903 : CertTree := (.conflictDup 3 6 7 10)
theorem t171903_ok : checkTreeNode 11 72 12 [3,1,0,8,2,11,6,9,7,5] [] [] t171903 = true := by
  decide +kernel
def t171902 : CertTree := (.conflictDup 1 3 8 10)
theorem t171902_ok : checkTreeNode 11 72 12 [3,1,11,8,2,0,6,9,7,5] [] [] t171902 = true := by
  decide +kernel
def t171901 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171901_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,6,9,7,5] [11] [] t171901 = true := by
  decide +kernel
def t171900 : CertTree := (.advance 8 10 t199166)
theorem t171900_ok : checkTreeNode 11 72 12 [3,1,0,8,2,9,6,0,7,5] [] [] t171900 = true := by
  dsimp only [t171900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199166_ok]
  decide +kernel
def t171899 : CertTree := (.conflictDup 3 6 7 10)
theorem t171899_ok : checkTreeNode 11 72 12 [3,1,0,8,2,11,6,7,9,5] [] [] t171899 = true := by
  decide +kernel
def t171898 : CertTree := (.conflictDup 2 5 7 10)
theorem t171898_ok : checkTreeNode 11 72 12 [3,1,11,8,2,0,6,7,9,5] [] [] t171898 = true := by
  decide +kernel
def t171897 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171897_ok : checkTreeNode 11 72 12 [3,1,0,8,2,0,6,7,9,5] [11] [] t171897 = true := by
  decide +kernel
def t171896 : CertTree := (.conflictDup 5 7 7 9)
theorem t171896_ok : checkTreeNode 11 72 12 [3,1,8,0,2,11,6,7,10,5] [] [] t171896 = true := by
  decide +kernel
def t171895 : CertTree := (.conflictDup 1 5 7 10)
theorem t171895_ok : checkTreeNode 11 72 12 [3,1,8,11,2,0,6,7,10,5] [] [] t171895 = true := by
  decide +kernel
def t171894 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t171894_ok : checkTreeNode 11 72 12 [3,1,8,0,2,0,6,7,10,5] [11] [] t171894 = true := by
  decide +kernel
def t171893 : CertTree := (.conflictDup 4 6 8 10)
theorem t171893_ok : checkTreeNode 11 72 12 [3,1,0,7,2,11,6,10,8,5] [] [] t171893 = true := by
  decide +kernel
def t171892 : CertTree := (.conflictDup 2 4 7 9)
theorem t171892_ok : checkTreeNode 11 72 12 [3,1,11,7,2,0,6,10,8,5] [] [] t171892 = true := by
  decide +kernel
def t171891 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171891_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,6,10,8,5] [11] [] t171891 = true := by
  decide +kernel
def t171890 : CertTree := (.conflictDup 3 6 7 9)
theorem t171890_ok : checkTreeNode 11 72 12 [3,1,0,7,2,10,6,11,8,5] [] [] t171890 = true := by
  decide +kernel
def t171889 : CertTree := (.conflictDup 2 4 4 7)
theorem t171889_ok : checkTreeNode 11 72 12 [3,1,11,7,2,10,6,0,8,5] [] [] t171889 = true := by
  decide +kernel
def t171888 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171888_ok : checkTreeNode 11 72 12 [3,1,0,7,2,10,6,0,8,5] [11] [] t171888 = true := by
  decide +kernel
def t171887 : CertTree := (.branch false t199164 [(2,t199165)])
theorem t171887_ok : checkTreeNode 11 72 12 [3,1,0,7,2,11,6,8,10,5] [] [] t171887 = true := by
  dsimp only [t171887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199164_ok,t199165_ok]
  decide +kernel
def t171886 : CertTree := (.conflictDup 0 3 8 10)
theorem t171886_ok : checkTreeNode 11 72 12 [3,1,11,7,2,0,6,8,10,5] [] [] t171886 = true := by
  decide +kernel
def t171885 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171885_ok : checkTreeNode 11 72 12 [3,1,0,7,2,0,6,8,10,5] [11] [] t171885 = true := by
  decide +kernel
def t171884 : CertTree := (.branch false t199161 [(3,t199162),(5,t199163)])
theorem t171884_ok : checkTreeNode 11 72 12 [3,1,7,0,2,0,6,10,9,5] [] [] t171884 = true := by
  dsimp only [t171884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199161_ok,t199162_ok,t199163_ok]
  decide +kernel
def t171883 : CertTree := (.advance 4 6 t199160)
theorem t171883_ok : checkTreeNode 11 72 12 [3,1,7,0,2,10,6,0,9,5] [] [] t171883 = true := by
  dsimp only [t171883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199160_ok]
  decide +kernel
def t171882 : CertTree := (.advance 8 10 t199159)
theorem t171882_ok : checkTreeNode 11 72 12 [3,1,10,0,2,6,0,9,7,5] [] [] t171882 = true := by
  dsimp only [t171882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199159_ok]
  decide +kernel
def t171881 : CertTree := (.advance 8 10 t199158)
theorem t171881_ok : checkTreeNode 11 72 12 [3,1,0,9,2,6,10,0,7,5] [] [] t171881 = true := by
  dsimp only [t171881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199158_ok]
  decide +kernel
def t171880 : CertTree := (.conflictDup 3 6 6 8)
theorem t171880_ok : checkTreeNode 11 72 12 [3,1,0,10,2,6,11,7,9,5] [] [] t171880 = true := by
  decide +kernel
def t171879 : CertTree := (.conflictDup 2 4 7 10)
theorem t171879_ok : checkTreeNode 11 72 12 [3,1,11,10,2,6,0,7,9,5] [] [] t171879 = true := by
  decide +kernel
def t171878 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171878_ok : checkTreeNode 11 72 12 [3,1,0,10,2,6,0,7,9,5] [11] [] t171878 = true := by
  decide +kernel
def t171877 : CertTree := (.branch false t199155 [(3,t199156),(8,t199157)])
theorem t171877_ok : checkTreeNode 11 72 12 [3,1,10,0,2,6,9,7,0,5] [] [] t171877 = true := by
  dsimp only [t171877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199155_ok,t199156_ok,t199157_ok]
  decide +kernel
def t171876 : CertTree := (.branch false t199152 [(3,t199153),(6,t199154)])
theorem t171876_ok : checkTreeNode 11 72 12 [3,1,9,0,2,6,0,7,11,5] [] [] t171876 = true := by
  dsimp only [t171876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199152_ok,t199153_ok,t199154_ok]
  decide +kernel
def t171875 : CertTree := (.branch false t199149 [(3,t199150),(8,t199151)])
theorem t171875_ok : checkTreeNode 11 72 12 [3,1,9,0,2,6,11,7,0,5] [] [] t171875 = true := by
  dsimp only [t171875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199149_ok,t199150_ok,t199151_ok]
  decide +kernel
def t171874 : CertTree := (.conflictDup 0 3 3 5)
theorem t171874_ok : checkTreeNode 11 72 12 [3,1,9,11,2,6,0,7,0,5] [] [] t171874 = true := by
  decide +kernel
def t171873 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t171873_ok : checkTreeNode 11 72 12 [3,1,9,0,2,6,0,7,0,5] [11] [] t171873 = true := by
  decide +kernel
def t171872 : CertTree := (.conflictDup 3 6 7 9)
theorem t171872_ok : checkTreeNode 11 72 12 [3,1,0,11,2,6,7,10,9,5] [] [] t171872 = true := by
  decide +kernel
def t171871 : CertTree := (.conflictDup 0 3 4 7)
theorem t171871_ok : checkTreeNode 11 72 12 [3,1,11,0,2,6,7,10,9,5] [] [] t171871 = true := by
  decide +kernel
def t171870 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171870_ok : checkTreeNode 11 72 12 [3,1,0,0,2,6,7,10,9,5] [11] [] t171870 = true := by
  decide +kernel
def t171869 : CertTree := (.conflictDup 3 7 7 10)
theorem t171869_ok : checkTreeNode 11 72 12 [3,1,0,10,2,6,7,11,9,5] [] [] t171869 = true := by
  decide +kernel
def t171868 : CertTree := (.conflictDup 0 3 4 7)
theorem t171868_ok : checkTreeNode 11 72 12 [3,1,11,10,2,6,7,0,9,5] [] [] t171868 = true := by
  decide +kernel
def t171867 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171867_ok : checkTreeNode 11 72 12 [3,1,0,10,2,6,7,0,9,5] [11] [] t171867 = true := by
  decide +kernel
def t171866 : CertTree := (.conflictDup 5 7 7 10)
theorem t171866_ok : checkTreeNode 11 72 12 [3,1,0,6,2,11,10,9,7,5] [] [] t171866 = true := by
  decide +kernel
def t171865 : CertTree := (.conflictDup 1 3 8 10)
theorem t171865_ok : checkTreeNode 11 72 12 [3,1,11,6,2,0,10,9,7,5] [] [] t171865 = true := by
  decide +kernel
def t171864 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171864_ok : checkTreeNode 11 72 12 [3,1,0,6,2,0,10,9,7,5] [11] [] t171864 = true := by
  decide +kernel
def t171863 : CertTree := (.conflictDup 4 7 7 10)
theorem t171863_ok : checkTreeNode 11 72 12 [3,1,0,6,2,11,9,10,7,5] [] [] t171863 = true := by
  decide +kernel
def t171862 : CertTree := (.conflictDup 1 3 8 10)
theorem t171862_ok : checkTreeNode 11 72 12 [3,1,11,6,2,0,9,10,7,5] [] [] t171862 = true := by
  decide +kernel
def t171861 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171861_ok : checkTreeNode 11 72 12 [3,1,0,6,2,0,9,10,7,5] [11] [] t171861 = true := by
  decide +kernel
def t171860 : CertTree := (.advance 8 10 t199148)
theorem t171860_ok : checkTreeNode 11 72 12 [3,1,0,6,2,9,10,0,7,5] [] [] t171860 = true := by
  dsimp only [t171860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199148_ok]
  decide +kernel
def t171859 : CertTree := (.conflictDup 5 7 7 10)
theorem t171859_ok : checkTreeNode 11 72 12 [3,1,0,6,2,11,10,7,9,5] [] [] t171859 = true := by
  decide +kernel
def t171858 : CertTree := (.conflictDup 0 4 7 10)
theorem t171858_ok : checkTreeNode 11 72 12 [3,1,11,6,2,0,10,7,9,5] [] [] t171858 = true := by
  decide +kernel
def t171857 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171857_ok : checkTreeNode 11 72 12 [3,1,0,6,2,0,10,7,9,5] [11] [] t171857 = true := by
  decide +kernel
def t171856 : CertTree := (.conflictDup 5 7 7 10)
theorem t171856_ok : checkTreeNode 11 72 12 [3,1,0,6,2,10,11,7,9,5] [] [] t171856 = true := by
  decide +kernel
def t171855 : CertTree := (.conflictDup 0 4 7 10)
theorem t171855_ok : checkTreeNode 11 72 12 [3,1,11,6,2,10,0,7,9,5] [] [] t171855 = true := by
  decide +kernel
def t171854 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171854_ok : checkTreeNode 11 72 12 [3,1,0,6,2,10,0,7,9,5] [11] [] t171854 = true := by
  decide +kernel
def t171853 : CertTree := (.conflictDup 4 7 7 10)
theorem t171853_ok : checkTreeNode 11 72 12 [3,1,0,6,2,11,9,7,10,5] [] [] t171853 = true := by
  decide +kernel
def t171852 : CertTree := (.conflictDup 0 3 8 10)
theorem t171852_ok : checkTreeNode 11 72 12 [3,1,11,6,2,0,9,7,10,5] [] [] t171852 = true := by
  decide +kernel
def t171851 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171851_ok : checkTreeNode 11 72 12 [3,1,0,6,2,0,9,7,10,5] [11] [] t171851 = true := by
  decide +kernel
def t171850 : CertTree := (.conflictDup 3 6 7 9)
theorem t171850_ok : checkTreeNode 11 72 12 [3,1,0,6,2,11,7,10,9,5] [] [] t171850 = true := by
  decide +kernel
def t171849 : CertTree := (.conflictDup 2 5 7 9)
theorem t171849_ok : checkTreeNode 11 72 12 [3,1,11,6,2,0,7,10,9,5] [] [] t171849 = true := by
  decide +kernel
def t171848 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171848_ok : checkTreeNode 11 72 12 [3,1,0,6,2,0,7,10,9,5] [11] [] t171848 = true := by
  decide +kernel
def t171847 : CertTree := (.conflictDup 3 7 7 10)
theorem t171847_ok : checkTreeNode 11 72 12 [3,1,0,6,2,10,7,11,9,5] [] [] t171847 = true := by
  decide +kernel
def t171846 : CertTree := (.conflictDup 2 4 5 7)
theorem t171846_ok : checkTreeNode 11 72 12 [3,1,11,6,2,10,7,0,9,5] [] [] t171846 = true := by
  decide +kernel
def t171845 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t171845_ok : checkTreeNode 11 72 12 [3,1,0,6,2,10,7,0,9,5] [11] [] t171845 = true := by
  decide +kernel
def t136574 : CertTree := (.conflictDup 4 6 8 10)
theorem t136574_ok : checkTreeNode 11 72 11 [3,1,0,9,2,10,6,8,7,5] [] [] t136574 = true := by
  decide +kernel
def t136573 : CertTree := (.conflictDup 1 4 7 10)
theorem t136573_ok : checkTreeNode 11 72 11 [3,1,10,9,2,0,6,8,7,5] [] [] t136573 = true := by
  decide +kernel
def t136572 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t136572_ok : checkTreeNode 11 72 11 [3,1,0,9,2,0,6,8,7,5] [10] [] t136572 = true := by
  decide +kernel
def t136571 : CertTree := (.branch false t171905 [(3,t171906),(5,t171907)])
theorem t136571_ok : checkTreeNode 11 72 11 [3,1,9,0,2,0,6,8,7,5] [] [] t136571 = true := by
  dsimp only [t136571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171905_ok,t171906_ok,t171907_ok]
  decide +kernel
def t136570 : CertTree := (.advance 3 5 t171904)
theorem t136570_ok : checkTreeNode 11 72 11 [3,1,0,9,2,8,6,0,7,5] [] [] t136570 = true := by
  dsimp only [t136570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171904_ok]
  decide +kernel
def t136569 : CertTree := (.branch false t171901 [(2,t171902),(5,t171903)])
theorem t136569_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,6,9,7,5] [] [] t136569 = true := by
  dsimp only [t136569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171901_ok,t171902_ok,t171903_ok]
  decide +kernel
def t136568 : CertTree := (.advance 4 6 t171900)
theorem t136568_ok : checkTreeNode 11 72 11 [3,1,0,8,2,9,6,0,7,5] [] [] t136568 = true := by
  dsimp only [t136568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171900_ok]
  decide +kernel
def t136567 : CertTree := (.branch false t171897 [(2,t171898),(5,t171899)])
theorem t136567_ok : checkTreeNode 11 72 11 [3,1,0,8,2,0,6,7,9,5] [] [] t136567 = true := by
  dsimp only [t136567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171897_ok,t171898_ok,t171899_ok]
  decide +kernel
def t136566 : CertTree := (.branch false t171894 [(3,t171895),(5,t171896)])
theorem t136566_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,6,7,10,5] [] [] t136566 = true := by
  dsimp only [t136566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171894_ok,t171895_ok,t171896_ok]
  decide +kernel
def t136565 : CertTree := (.conflictDup 0 3 4 6)
theorem t136565_ok : checkTreeNode 11 72 11 [3,1,8,0,2,10,6,7,0,5] [] [] t136565 = true := by
  decide +kernel
def t136564 : CertTree := (.conflictDup 0 3 3 5)
theorem t136564_ok : checkTreeNode 11 72 11 [3,1,8,10,2,0,6,7,0,5] [] [] t136564 = true := by
  decide +kernel
def t136563 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136563_ok : checkTreeNode 11 72 11 [3,1,8,0,2,0,6,7,0,5] [10] [] t136563 = true := by
  decide +kernel
def t136562 : CertTree := (.conflictDup 4 7 8 10)
theorem t136562_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,6,8,10,5] [] [] t136562 = true := by
  decide +kernel
def t136561 : CertTree := (.dual 12 [(1,p 0x15292814938a498524a34618830c2)] [])
theorem t136561_ok : checkTreeNode 11 72 11 [3,1,0,10,2,7,6,8,0,5] [] [] t136561 = true := by
  decide +kernel
def t136560 : CertTree := (.conflictDup 0 3 6 8)
theorem t136560_ok : checkTreeNode 11 72 11 [3,1,10,0,2,7,6,8,0,5] [] [] t136560 = true := by
  decide +kernel
def t136559 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t136559_ok : checkTreeNode 11 72 11 [3,1,0,0,2,7,6,8,0,5] [10] [] t136559 = true := by
  decide +kernel
def t136558 : CertTree := (.branch false t171891 [(2,t171892),(5,t171893)])
theorem t136558_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,6,10,8,5] [] [] t136558 = true := by
  dsimp only [t136558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171891_ok,t171892_ok,t171893_ok]
  decide +kernel
def t136557 : CertTree := (.branch false t171888 [(2,t171889),(7,t171890)])
theorem t136557_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,6,0,8,5] [] [] t136557 = true := by
  dsimp only [t136557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171888_ok,t171889_ok,t171890_ok]
  decide +kernel
def t136556 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t136556_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,6,0,8,5] [] [] t136556 = true := by
  decide +kernel
def t136555 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136555_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,6,0,8,5] [10] [] t136555 = true := by
  decide +kernel
def t136554 : CertTree := (.branch false t171885 [(2,t171886),(5,t171887)])
theorem t136554_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,6,8,10,5] [] [] t136554 = true := by
  dsimp only [t136554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171885_ok,t171886_ok,t171887_ok]
  decide +kernel
def t136553 : CertTree := (.dual 11 [(1,p 0xa94940a49c4a4c34618828c2)] [])
theorem t136553_ok : checkTreeNode 11 72 11 [3,1,0,7,2,10,6,8,0,5] [] [] t136553 = true := by
  decide +kernel
def t136552 : CertTree := (.conflictDup 0 3 6 8)
theorem t136552_ok : checkTreeNode 11 72 11 [3,1,10,7,2,0,6,8,0,5] [] [] t136552 = true := by
  decide +kernel
def t136551 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136551_ok : checkTreeNode 11 72 11 [3,1,0,7,2,0,6,8,0,5] [10] [] t136551 = true := by
  decide +kernel
def t136550 : CertTree := (.advance 0 3 t171884)
theorem t136550_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,6,10,9,5] [] [] t136550 = true := by
  dsimp only [t136550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171884_ok]
  decide +kernel
def t136549 : CertTree := (.advance 0 3 t171883)
theorem t136549_ok : checkTreeNode 11 72 11 [3,1,7,0,2,10,6,0,9,5] [] [] t136549 = true := by
  dsimp only [t136549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171883_ok]
  decide +kernel
def t136548 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t136548_ok : checkTreeNode 11 72 11 [3,1,7,10,2,0,6,0,9,5] [] [] t136548 = true := by
  decide +kernel
def t136547 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t136547_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,6,0,9,5] [10] [] t136547 = true := by
  decide +kernel
def t136546 : CertTree := (.conflictDup 6 8 8 10)
theorem t136546_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,6,9,10,5] [] [] t136546 = true := by
  decide +kernel
def t136545 : CertTree := (.dual 9 [(1,p 0xa94940a49c68a41852082902),(3,p 0x4a52)] [])
theorem t136545_ok : checkTreeNode 11 72 11 [3,1,7,0,2,10,6,9,0,5] [] [] t136545 = true := by
  decide +kernel
def t136544 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136544_ok : checkTreeNode 11 72 11 [3,1,7,10,2,0,6,9,0,5] [] [] t136544 = true := by
  decide +kernel
def t136543 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136543_ok : checkTreeNode 11 72 11 [3,1,7,0,2,0,6,9,0,5] [10] [] t136543 = true := by
  decide +kernel
def t136542 : CertTree := (.conflictDup 5 7 7 9)
theorem t136542_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,10,9,7,5] [] [] t136542 = true := by
  decide +kernel
def t136541 : CertTree := (.conflictDup 3 5 8 10)
theorem t136541_ok : checkTreeNode 11 72 11 [3,1,0,10,2,6,0,9,7,5] [] [] t136541 = true := by
  decide +kernel
def t136540 : CertTree := (.advance 1 3 t171882)
theorem t136540_ok : checkTreeNode 11 72 11 [3,1,10,0,2,6,0,9,7,5] [] [] t136540 = true := by
  dsimp only [t136540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171882_ok]
  decide +kernel
def t136539 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136539_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,0,9,7,5] [10] [] t136539 = true := by
  decide +kernel
def t136538 : CertTree := (.conflictDup 4 7 7 9)
theorem t136538_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,9,10,7,5] [] [] t136538 = true := by
  decide +kernel
def t136537 : CertTree := (.conflictDup 3 5 8 10)
theorem t136537_ok : checkTreeNode 11 72 11 [3,1,0,10,2,6,9,0,7,5] [] [] t136537 = true := by
  decide +kernel
def t136536 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t136536_ok : checkTreeNode 11 72 11 [3,1,10,0,2,6,9,0,7,5] [] [] t136536 = true := by
  decide +kernel
def t136535 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136535_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,9,0,7,5] [10] [] t136535 = true := by
  decide +kernel
def t136534 : CertTree := (.conflictDup 3 6 7 9)
theorem t136534_ok : checkTreeNode 11 72 11 [3,1,0,9,2,6,0,10,7,5] [] [] t136534 = true := by
  decide +kernel
def t136533 : CertTree := (.advance 3 5 t171881)
theorem t136533_ok : checkTreeNode 11 72 11 [3,1,0,9,2,6,10,0,7,5] [] [] t136533 = true := by
  dsimp only [t136533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171881_ok]
  decide +kernel
def t136532 : CertTree := (.conflictDup 1 3 3 5)
theorem t136532_ok : checkTreeNode 11 72 11 [3,1,10,9,2,6,0,0,7,5] [] [] t136532 = true := by
  decide +kernel
def t136531 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136531_ok : checkTreeNode 11 72 11 [3,1,0,9,2,6,0,0,7,5] [10] [] t136531 = true := by
  decide +kernel
def t136530 : CertTree := (.conflictDup 5 7 7 9)
theorem t136530_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,10,7,9,5] [] [] t136530 = true := by
  decide +kernel
def t136529 : CertTree := (.branch false t171878 [(2,t171879),(6,t171880)])
theorem t136529_ok : checkTreeNode 11 72 11 [3,1,0,10,2,6,0,7,9,5] [] [] t136529 = true := by
  dsimp only [t136529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171878_ok,t171879_ok,t171880_ok]
  decide +kernel
def t136528 : CertTree := (.conflictDup 0 3 8 10)
theorem t136528_ok : checkTreeNode 11 72 11 [3,1,10,0,2,6,0,7,9,5] [] [] t136528 = true := by
  decide +kernel
def t136527 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136527_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,0,7,9,5] [10] [] t136527 = true := by
  decide +kernel
def t136526 : CertTree := (.conflictDup 5 7 8 10)
theorem t136526_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,9,7,10,5] [] [] t136526 = true := by
  decide +kernel
def t136525 : CertTree := (.dual 12 [(1,p 0x15292814938a498524a34618830c2)] [])
theorem t136525_ok : checkTreeNode 11 72 11 [3,1,0,10,2,6,9,7,0,5] [] [] t136525 = true := by
  decide +kernel
def t136524 : CertTree := (.advance 1 3 t171877)
theorem t136524_ok : checkTreeNode 11 72 11 [3,1,10,0,2,6,9,7,0,5] [] [] t136524 = true := by
  dsimp only [t136524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171877_ok]
  decide +kernel
def t136523 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t136523_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,9,7,0,5] [10] [] t136523 = true := by
  decide +kernel
def t136522 : CertTree := (.conflictDup 3 6 7 9)
theorem t136522_ok : checkTreeNode 11 72 11 [3,1,0,9,2,6,0,7,10,5] [] [] t136522 = true := by
  decide +kernel
def t136521 : CertTree := (.conflictDup 3 6 6 8)
theorem t136521_ok : checkTreeNode 11 72 11 [3,1,0,9,2,6,10,7,0,5] [] [] t136521 = true := by
  decide +kernel
def t136520 : CertTree := (.conflictDup 1 3 3 5)
theorem t136520_ok : checkTreeNode 11 72 11 [3,1,10,9,2,6,0,7,0,5] [] [] t136520 = true := by
  decide +kernel
def t136519 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t136519_ok : checkTreeNode 11 72 11 [3,1,0,9,2,6,0,7,0,5] [10] [] t136519 = true := by
  decide +kernel
def t136518 : CertTree := (.branch false t171873 [(3,t171874),(6,t171875),(8,t171876)])
theorem t136518_ok : checkTreeNode 11 72 11 [3,1,9,0,2,6,0,7,0,5] [] [] t136518 = true := by
  dsimp only [t136518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171873_ok,t171874_ok,t171875_ok,t171876_ok]
  decide +kernel
def t136517 : CertTree := (.branch false t171870 [(2,t171871),(3,t171872)])
theorem t136517_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,7,10,9,5] [] [] t136517 = true := by
  dsimp only [t136517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171870_ok,t171871_ok,t171872_ok]
  decide +kernel
def t136516 : CertTree := (.branch false t171867 [(2,t171868),(7,t171869)])
theorem t136516_ok : checkTreeNode 11 72 11 [3,1,0,10,2,6,7,0,9,5] [] [] t136516 = true := by
  dsimp only [t136516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171867_ok,t171868_ok,t171869_ok]
  decide +kernel
def t136515 : CertTree := (.conflictDup 0 3 8 10)
theorem t136515_ok : checkTreeNode 11 72 11 [3,1,10,0,2,6,7,0,9,5] [] [] t136515 = true := by
  decide +kernel
def t136514 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136514_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,7,0,9,5] [10] [] t136514 = true := by
  decide +kernel
def t136513 : CertTree := (.conflictDup 4 7 8 10)
theorem t136513_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,7,9,10,5] [] [] t136513 = true := by
  decide +kernel
def t136512 : CertTree := (.dual 14 [(1,p 0x15292814938a4984a4a3c718830c2)] [])
theorem t136512_ok : checkTreeNode 11 72 11 [3,1,0,10,2,6,7,9,0,5] [] [] t136512 = true := by
  decide +kernel
def t136511 : CertTree := (.dual 20 [(1,p 0x2a5250292714930a49488e41862083102),(5,p 0xa4a42108)] [])
theorem t136511_ok : checkTreeNode 11 72 11 [3,1,10,0,2,6,7,9,0,5] [] [] t136511 = true := by
  decide +kernel
def t136510 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t136510_ok : checkTreeNode 11 72 11 [3,1,0,0,2,6,7,9,0,5] [10] [] t136510 = true := by
  decide +kernel
def t136509 : CertTree := (.branch false t171864 [(2,t171865),(5,t171866)])
theorem t136509_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,10,9,7,5] [] [] t136509 = true := by
  dsimp only [t136509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171864_ok,t171865_ok,t171866_ok]
  decide +kernel
def t136508 : CertTree := (.conflictDup 4 6 8 10)
theorem t136508_ok : checkTreeNode 11 72 11 [3,1,0,6,2,10,0,9,7,5] [] [] t136508 = true := by
  decide +kernel
def t136507 : CertTree := (.conflictDup 2 4 7 9)
theorem t136507_ok : checkTreeNode 11 72 11 [3,1,10,6,2,0,0,9,7,5] [] [] t136507 = true := by
  decide +kernel
def t136506 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136506_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,0,9,7,5] [10] [] t136506 = true := by
  decide +kernel
def t136505 : CertTree := (.branch false t171861 [(2,t171862),(5,t171863)])
theorem t136505_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,9,10,7,5] [] [] t136505 = true := by
  dsimp only [t136505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171861_ok,t171862_ok,t171863_ok]
  decide +kernel
def t136504 : CertTree := (.conflictDup 4 6 8 10)
theorem t136504_ok : checkTreeNode 11 72 11 [3,1,0,6,2,10,9,0,7,5] [] [] t136504 = true := by
  decide +kernel
def t136503 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t136503_ok : checkTreeNode 11 72 11 [3,1,10,6,2,0,9,0,7,5] [] [] t136503 = true := by
  decide +kernel
def t136502 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136502_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,9,0,7,5] [10] [] t136502 = true := by
  decide +kernel
def t136501 : CertTree := (.conflictDup 3 6 7 9)
theorem t136501_ok : checkTreeNode 11 72 11 [3,1,0,6,2,9,0,10,7,5] [] [] t136501 = true := by
  decide +kernel
def t136500 : CertTree := (.advance 4 6 t171860)
theorem t136500_ok : checkTreeNode 11 72 11 [3,1,0,6,2,9,10,0,7,5] [] [] t136500 = true := by
  dsimp only [t136500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171860_ok]
  decide +kernel
def t136499 : CertTree := (.conflictDup 1 3 4 6)
theorem t136499_ok : checkTreeNode 11 72 11 [3,1,10,6,2,9,0,0,7,5] [] [] t136499 = true := by
  decide +kernel
def t136498 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t136498_ok : checkTreeNode 11 72 11 [3,1,0,6,2,9,0,0,7,5] [10] [] t136498 = true := by
  decide +kernel
def t136497 : CertTree := (.branch false t171857 [(2,t171858),(5,t171859)])
theorem t136497_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,10,7,9,5] [] [] t136497 = true := by
  dsimp only [t136497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171857_ok,t171858_ok,t171859_ok]
  decide +kernel
def t136496 : CertTree := (.branch false t171854 [(2,t171855),(6,t171856)])
theorem t136496_ok : checkTreeNode 11 72 11 [3,1,0,6,2,10,0,7,9,5] [] [] t136496 = true := by
  dsimp only [t136496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171854_ok,t171855_ok,t171856_ok]
  decide +kernel
def t136495 : CertTree := (.conflictDup 0 3 8 10)
theorem t136495_ok : checkTreeNode 11 72 11 [3,1,10,6,2,0,0,7,9,5] [] [] t136495 = true := by
  decide +kernel
def t136494 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136494_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,0,7,9,5] [10] [] t136494 = true := by
  decide +kernel
def t136493 : CertTree := (.branch false t171851 [(2,t171852),(5,t171853)])
theorem t136493_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,9,7,10,5] [] [] t136493 = true := by
  dsimp only [t136493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171851_ok,t171852_ok,t171853_ok]
  decide +kernel
def t136492 : CertTree := (.dual 11 [(1,p 0xa94940a49c4a4c34618828c2)] [])
theorem t136492_ok : checkTreeNode 11 72 11 [3,1,0,6,2,10,9,7,0,5] [] [] t136492 = true := by
  decide +kernel
def t136491 : CertTree := (.conflictDup 2 4 6 8)
theorem t136491_ok : checkTreeNode 11 72 11 [3,1,10,6,2,0,9,7,0,5] [] [] t136491 = true := by
  decide +kernel
def t136490 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136490_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,9,7,0,5] [10] [] t136490 = true := by
  decide +kernel
def t136489 : CertTree := (.conflictDup 3 6 7 9)
theorem t136489_ok : checkTreeNode 11 72 11 [3,1,0,6,2,9,0,7,10,5] [] [] t136489 = true := by
  decide +kernel
def t136488 : CertTree := (.conflictDup 3 6 6 8)
theorem t136488_ok : checkTreeNode 11 72 11 [3,1,0,6,2,9,10,7,0,5] [] [] t136488 = true := by
  decide +kernel
def t136487 : CertTree := (.conflictDup 1 3 4 6)
theorem t136487_ok : checkTreeNode 11 72 11 [3,1,10,6,2,9,0,7,0,5] [] [] t136487 = true := by
  decide +kernel
def t136486 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t136486_ok : checkTreeNode 11 72 11 [3,1,0,6,2,9,0,7,0,5] [10] [] t136486 = true := by
  decide +kernel
def t136485 : CertTree := (.branch false t171848 [(2,t171849),(5,t171850)])
theorem t136485_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,7,10,9,5] [] [] t136485 = true := by
  dsimp only [t136485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171848_ok,t171849_ok,t171850_ok]
  decide +kernel
def t136484 : CertTree := (.branch false t171845 [(2,t171846),(7,t171847)])
theorem t136484_ok : checkTreeNode 11 72 11 [3,1,0,6,2,10,7,0,9,5] [] [] t136484 = true := by
  dsimp only [t136484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171845_ok,t171846_ok,t171847_ok]
  decide +kernel
def t136483 : CertTree := (.conflictDup 0 3 8 10)
theorem t136483_ok : checkTreeNode 11 72 11 [3,1,10,6,2,0,7,0,9,5] [] [] t136483 = true := by
  decide +kernel
def t136482 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136482_ok : checkTreeNode 11 72 11 [3,1,0,6,2,0,7,0,9,5] [10] [] t136482 = true := by
  decide +kernel
def t97699 : CertTree := (.conflictDup 5 7 7 9)
theorem t97699_ok : checkTreeNode 11 72 10 [3,1,0,0,2,9,6,8,7,5] [] [] t97699 = true := by
  decide +kernel
def t97698 : CertTree := (.branch false t136572 [(2,t136573),(5,t136574)])
theorem t97698_ok : checkTreeNode 11 72 10 [3,1,0,9,2,0,6,8,7,5] [] [] t97698 = true := by
  dsimp only [t97698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136572_ok,t136573_ok,t136574_ok]
  decide +kernel
def t97697 : CertTree := (.advance 1 3 t136571)
theorem t97697_ok : checkTreeNode 11 72 10 [3,1,9,0,2,0,6,8,7,5] [] [] t97697 = true := by
  dsimp only [t97697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136571_ok]
  decide +kernel
def t97696 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97696_ok : checkTreeNode 11 72 10 [3,1,0,0,2,0,6,8,7,5] [9] [] t97696 = true := by
  decide +kernel
def t97695 : CertTree := (.conflictDup 4 7 7 9)
theorem t97695_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,6,9,7,5] [] [] t97695 = true := by
  decide +kernel
def t97694 : CertTree := (.advance 4 6 t136570)
theorem t97694_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,6,0,7,5] [] [] t97694 = true := by
  dsimp only [t97694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136570_ok]
  decide +kernel
def t97693 : CertTree := (.conflictDup 1 3 4 6)
theorem t97693_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,6,0,7,5] [] [] t97693 = true := by
  decide +kernel
def t97692 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t97692_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,6,0,7,5] [9] [] t97692 = true := by
  decide +kernel
def t97691 : CertTree := (.advance 3 5 t136569)
theorem t97691_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,6,9,7,5] [] [] t97691 = true := by
  dsimp only [t97691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136569_ok]
  decide +kernel
def t97690 : CertTree := (.advance 3 5 t136568)
theorem t97690_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,6,0,7,5] [] [] t97690 = true := by
  dsimp only [t97690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136568_ok]
  decide +kernel
def t97689 : CertTree := (.conflictDup 1 3 3 5)
theorem t97689_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,6,0,7,5] [] [] t97689 = true := by
  decide +kernel
def t97688 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t97688_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,6,0,7,5] [9] [] t97688 = true := by
  decide +kernel
def t97687 : CertTree := (.conflictDup 5 7 8 10)
theorem t97687_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,6,7,9,5] [] [] t97687 = true := by
  decide +kernel
def t97686 : CertTree := (.dual 20 [(1,p 0xa94940a49c4a4c34518828c2),(1,p 0x54a4a0524e34518828c2),(7,p 0x4a52)] [])
theorem t97686_ok : checkTreeNode 11 72 10 [3,1,0,9,2,8,6,7,0,5] [] [] t97686 = true := by
  decide +kernel
def t97685 : CertTree := (.conflictDup 0 3 6 8)
theorem t97685_ok : checkTreeNode 11 72 10 [3,1,9,0,2,8,6,7,0,5] [] [] t97685 = true := by
  decide +kernel
def t97684 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t97684_ok : checkTreeNode 11 72 10 [3,1,0,0,2,8,6,7,0,5] [9] [] t97684 = true := by
  decide +kernel
def t97683 : CertTree := (.advance 3 5 t136567)
theorem t97683_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,6,7,9,5] [] [] t97683 = true := by
  dsimp only [t97683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136567_ok]
  decide +kernel
def t97682 : CertTree := (.dual 20 [(1,p 0xa94940a49c4a4c34518828c2),(1,p 0x54a4a0524e34518828c2),(7,p 0x4a52)] [])
theorem t97682_ok : checkTreeNode 11 72 10 [3,1,0,8,2,9,6,7,0,5] [] [] t97682 = true := by
  decide +kernel
def t97681 : CertTree := (.conflictDup 0 3 6 8)
theorem t97681_ok : checkTreeNode 11 72 10 [3,1,9,8,2,0,6,7,0,5] [] [] t97681 = true := by
  decide +kernel
def t97680 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97680_ok : checkTreeNode 11 72 10 [3,1,0,8,2,0,6,7,0,5] [9] [] t97680 = true := by
  decide +kernel
def t97679 : CertTree := (.branch false t136563 [(3,t136564),(5,t136565),(8,t136566)])
theorem t97679_ok : checkTreeNode 11 72 10 [3,1,8,0,2,0,6,7,0,5] [] [] t97679 = true := by
  dsimp only [t97679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136563_ok,t136564_ok,t136565_ok,t136566_ok]
  decide +kernel
def t97678 : CertTree := (.branch false t136559 [(2,t136560),(3,t136561),(8,t136562)])
theorem t97678_ok : checkTreeNode 11 72 10 [3,1,0,0,2,7,6,8,0,5] [] [] t97678 = true := by
  dsimp only [t97678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136559_ok,t136560_ok,t136561_ok,t136562_ok]
  decide +kernel
def t97677 : CertTree := (.branch false t136555 [(2,t136556),(5,t136557),(7,t136558)])
theorem t97677_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,6,0,8,5] [] [] t97677 = true := by
  dsimp only [t97677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136555_ok,t136556_ok,t136557_ok,t136558_ok]
  decide +kernel
def t97676 : CertTree := (.branch false t136551 [(2,t136552),(5,t136553),(8,t136554)])
theorem t97676_ok : checkTreeNode 11 72 10 [3,1,0,7,2,0,6,8,0,5] [] [] t97676 = true := by
  dsimp only [t97676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136551_ok,t136552_ok,t136553_ok,t136554_ok]
  decide +kernel
def t97675 : CertTree := (.branch false t136547 [(3,t136548),(5,t136549),(7,t136550)])
theorem t97675_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,6,0,9,5] [] [] t97675 = true := by
  dsimp only [t97675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136547_ok,t136548_ok,t136549_ok,t136550_ok]
  decide +kernel
def t97674 : CertTree := (.branch false t136543 [(3,t136544),(5,t136545),(8,t136546)])
theorem t97674_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,6,9,0,5] [] [] t97674 = true := by
  dsimp only [t97674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136543_ok,t136544_ok,t136545_ok,t136546_ok]
  decide +kernel
def t97673 : CertTree := (.conflictDup 0 3 4 6)
theorem t97673_ok : checkTreeNode 11 72 10 [3,1,7,0,2,9,6,0,0,5] [] [] t97673 = true := by
  decide +kernel
def t97672 : CertTree := (.conflictDup 0 3 3 5)
theorem t97672_ok : checkTreeNode 11 72 10 [3,1,7,9,2,0,6,0,0,5] [] [] t97672 = true := by
  decide +kernel
def t97671 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t97671_ok : checkTreeNode 11 72 10 [3,1,7,0,2,0,6,0,0,5] [9] [] t97671 = true := by
  decide +kernel
def t97670 : CertTree := (.branch false t136539 [(2,t136540),(3,t136541),(6,t136542)])
theorem t97670_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,0,9,7,5] [] [] t97670 = true := by
  dsimp only [t97670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136539_ok,t136540_ok,t136541_ok,t136542_ok]
  decide +kernel
def t97669 : CertTree := (.branch false t136535 [(2,t136536),(3,t136537),(7,t136538)])
theorem t97669_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,9,0,7,5] [] [] t97669 = true := by
  dsimp only [t97669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136535_ok,t136536_ok,t136537_ok,t136538_ok]
  decide +kernel
def t97668 : CertTree := (.branch false t136531 [(2,t136532),(6,t136533),(7,t136534)])
theorem t97668_ok : checkTreeNode 11 72 10 [3,1,0,9,2,6,0,0,7,5] [] [] t97668 = true := by
  dsimp only [t97668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136531_ok,t136532_ok,t136533_ok,t136534_ok]
  decide +kernel
def t97667 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t97667_ok : checkTreeNode 11 72 10 [3,1,9,0,2,6,0,0,7,5] [] [] t97667 = true := by
  decide +kernel
def t97666 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97666_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,0,0,7,5] [9] [] t97666 = true := by
  decide +kernel
def t97665 : CertTree := (.branch false t136527 [(2,t136528),(3,t136529),(6,t136530)])
theorem t97665_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,0,7,9,5] [] [] t97665 = true := by
  dsimp only [t97665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136527_ok,t136528_ok,t136529_ok,t136530_ok]
  decide +kernel
def t97664 : CertTree := (.branch false t136523 [(2,t136524),(3,t136525),(8,t136526)])
theorem t97664_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,9,7,0,5] [] [] t97664 = true := by
  dsimp only [t97664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136523_ok,t136524_ok,t136525_ok,t136526_ok]
  decide +kernel
def t97663 : CertTree := (.branch false t136519 [(2,t136520),(6,t136521),(8,t136522)])
theorem t97663_ok : checkTreeNode 11 72 10 [3,1,0,9,2,6,0,7,0,5] [] [] t97663 = true := by
  dsimp only [t97663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136519_ok,t136520_ok,t136521_ok,t136522_ok]
  decide +kernel
def t97662 : CertTree := (.advance 1 3 t136518)
theorem t97662_ok : checkTreeNode 11 72 10 [3,1,9,0,2,6,0,7,0,5] [] [] t97662 = true := by
  dsimp only [t97662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136518_ok]
  decide +kernel
def t97661 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t97661_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,0,7,0,5] [9] [] t97661 = true := by
  decide +kernel
def t97660 : CertTree := (.branch false t136514 [(2,t136515),(3,t136516),(7,t136517)])
theorem t97660_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,7,0,9,5] [] [] t97660 = true := by
  dsimp only [t97660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136514_ok,t136515_ok,t136516_ok,t136517_ok]
  decide +kernel
def t97659 : CertTree := (.branch false t136510 [(2,t136511),(3,t136512),(8,t136513)])
theorem t97659_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,7,9,0,5] [] [] t97659 = true := by
  dsimp only [t97659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136510_ok,t136511_ok,t136512_ok,t136513_ok]
  decide +kernel
def t97658 : CertTree := (.dual 9997 [(833,p 0x5552907128308414420834618830c2),(1667,p 0x264210)] [])
theorem t97658_ok : checkTreeNode 11 72 10 [3,1,0,9,2,6,7,0,0,5] [] [] t97658 = true := by
  decide +kernel
def t97657 : CertTree := (.conflictDup 0 3 5 7)
theorem t97657_ok : checkTreeNode 11 72 10 [3,1,9,0,2,6,7,0,0,5] [] [] t97657 = true := by
  decide +kernel
def t97656 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t97656_ok : checkTreeNode 11 72 10 [3,1,0,0,2,6,7,0,0,5] [9] [] t97656 = true := by
  decide +kernel
def t97655 : CertTree := (.branch false t136506 [(2,t136507),(5,t136508),(6,t136509)])
theorem t97655_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,0,9,7,5] [] [] t97655 = true := by
  dsimp only [t97655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136506_ok,t136507_ok,t136508_ok,t136509_ok]
  decide +kernel
def t97654 : CertTree := (.branch false t136502 [(2,t136503),(5,t136504),(7,t136505)])
theorem t97654_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,9,0,7,5] [] [] t97654 = true := by
  dsimp only [t97654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136502_ok,t136503_ok,t136504_ok,t136505_ok]
  decide +kernel
def t97653 : CertTree := (.branch false t136498 [(2,t136499),(6,t136500),(7,t136501)])
theorem t97653_ok : checkTreeNode 11 72 10 [3,1,0,6,2,9,0,0,7,5] [] [] t97653 = true := by
  dsimp only [t97653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136498_ok,t136499_ok,t136500_ok,t136501_ok]
  decide +kernel
def t97652 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t97652_ok : checkTreeNode 11 72 10 [3,1,9,6,2,0,0,0,7,5] [] [] t97652 = true := by
  decide +kernel
def t97651 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97651_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,0,0,7,5] [9] [] t97651 = true := by
  decide +kernel
def t97650 : CertTree := (.branch false t136494 [(2,t136495),(5,t136496),(6,t136497)])
theorem t97650_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,0,7,9,5] [] [] t97650 = true := by
  dsimp only [t97650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136494_ok,t136495_ok,t136496_ok,t136497_ok]
  decide +kernel
def t97649 : CertTree := (.branch false t136490 [(2,t136491),(5,t136492),(8,t136493)])
theorem t97649_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,9,7,0,5] [] [] t97649 = true := by
  dsimp only [t97649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136490_ok,t136491_ok,t136492_ok,t136493_ok]
  decide +kernel
def t97648 : CertTree := (.branch false t136486 [(2,t136487),(6,t136488),(8,t136489)])
theorem t97648_ok : checkTreeNode 11 72 10 [3,1,0,6,2,9,0,7,0,5] [] [] t97648 = true := by
  dsimp only [t97648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136486_ok,t136487_ok,t136488_ok,t136489_ok]
  decide +kernel
def t97647 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t97647_ok : checkTreeNode 11 72 10 [3,1,9,6,2,0,0,7,0,5] [] [] t97647 = true := by
  decide +kernel
def t97646 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t97646_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,0,7,0,5] [9] [] t97646 = true := by
  decide +kernel
def t97645 : CertTree := (.branch false t136482 [(2,t136483),(5,t136484),(7,t136485)])
theorem t97645_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,7,0,9,5] [] [] t97645 = true := by
  dsimp only [t97645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136482_ok,t136483_ok,t136484_ok,t136485_ok]
  decide +kernel
def t97644 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t97644_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,7,9,0,5] [] [] t97644 = true := by
  decide +kernel
def t97643 : CertTree := (.dual 9997 [(833,p 0x5552907128308414420834618830c2),(1667,p 0x264210)] [])
theorem t97643_ok : checkTreeNode 11 72 10 [3,1,0,6,2,9,7,0,0,5] [] [] t97643 = true := by
  decide +kernel
def t97642 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t97642_ok : checkTreeNode 11 72 10 [3,1,9,6,2,0,7,0,0,5] [] [] t97642 = true := by
  decide +kernel
def t97641 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97641_ok : checkTreeNode 11 72 10 [3,1,0,6,2,0,7,0,0,5] [9] [] t97641 = true := by
  decide +kernel
def t59879 : CertTree := (.branch false t97696 [(2,t97697),(3,t97698),(5,t97699)])
theorem t59879_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,8,7,5] [] [] t59879 = true := by
  dsimp only [t59879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97696_ok,t97697_ok,t97698_ok,t97699_ok]
  decide +kernel
def t59878 : CertTree := (.branch false t97692 [(2,t97693),(3,t97694),(7,t97695)])
theorem t59878_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,6,0,7,5] [] [] t59878 = true := by
  dsimp only [t59878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97692_ok,t97693_ok,t97694_ok,t97695_ok]
  decide +kernel
def t59877 : CertTree := (.branch false t97688 [(2,t97689),(5,t97690),(7,t97691)])
theorem t59877_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,6,0,7,5] [] [] t59877 = true := by
  dsimp only [t59877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97688_ok,t97689_ok,t97690_ok,t97691_ok]
  decide +kernel
def t59876 : CertTree := (.conflictDup 0 3 8 10)
theorem t59876_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,6,0,7,5] [] [] t59876 = true := by
  decide +kernel
def t59875 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59875_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,0,7,5] [8] [] t59875 = true := by
  decide +kernel
def t59874 : CertTree := (.conflictDup 6 8 8 10)
theorem t59874_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,7,8,5] [] [] t59874 = true := by
  decide +kernel
def t59873 : CertTree := (.branch false t97684 [(2,t97685),(3,t97686),(8,t97687)])
theorem t59873_ok : checkTreeNode 11 72 9 [3,1,0,0,2,8,6,7,0,5] [] [] t59873 = true := by
  dsimp only [t59873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97684_ok,t97685_ok,t97686_ok,t97687_ok]
  decide +kernel
def t59872 : CertTree := (.branch false t97680 [(2,t97681),(5,t97682),(8,t97683)])
theorem t59872_ok : checkTreeNode 11 72 9 [3,1,0,8,2,0,6,7,0,5] [] [] t59872 = true := by
  dsimp only [t59872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97680_ok,t97681_ok,t97682_ok,t97683_ok]
  decide +kernel
def t59871 : CertTree := (.advance 1 3 t97679)
theorem t59871_ok : checkTreeNode 11 72 9 [3,1,8,0,2,0,6,7,0,5] [] [] t59871 = true := by
  dsimp only [t59871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97679_ok]
  decide +kernel
def t59870 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t59870_ok : checkTreeNode 11 72 9 [3,1,0,0,2,0,6,7,0,5] [8] [] t59870 = true := by
  decide +kernel
def t59869 : CertTree := (.conflictDup 5 7 8 10)
theorem t59869_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,6,0,8,5] [] [] t59869 = true := by
  decide +kernel
def t59868 : CertTree := (.advance 4 6 t97678)
theorem t59868_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,6,8,0,5] [] [] t59868 = true := by
  dsimp only [t59868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97678_ok]
  decide +kernel
def t59867 : CertTree := (.dual 11 [(1,p 0x5552907148308414420834618828c2),(3,p 0x4a52)] [])
theorem t59867_ok : checkTreeNode 11 72 9 [3,1,0,8,2,7,6,0,0,5] [] [] t59867 = true := by
  decide +kernel
def t59866 : CertTree := (.conflictDup 1 3 4 6)
theorem t59866_ok : checkTreeNode 11 72 9 [3,1,8,0,2,7,6,0,0,5] [] [] t59866 = true := by
  decide +kernel
def t59865 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t59865_ok : checkTreeNode 11 72 9 [3,1,0,0,2,7,6,0,0,5] [8] [] t59865 = true := by
  decide +kernel
def t59864 : CertTree := (.advance 3 5 t97677)
theorem t59864_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,6,0,8,5] [] [] t59864 = true := by
  dsimp only [t59864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97677_ok]
  decide +kernel
def t59863 : CertTree := (.advance 3 5 t97676)
theorem t59863_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,6,8,0,5] [] [] t59863 = true := by
  dsimp only [t59863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97676_ok]
  decide +kernel
def t59862 : CertTree := (.dual 11 [(1,p 0x5552907148308414420834618828c2),(3,p 0x4a52)] [])
theorem t59862_ok : checkTreeNode 11 72 9 [3,1,0,7,2,8,6,0,0,5] [] [] t59862 = true := by
  decide +kernel
def t59861 : CertTree := (.conflictDup 1 3 3 5)
theorem t59861_ok : checkTreeNode 11 72 9 [3,1,8,7,2,0,6,0,0,5] [] [] t59861 = true := by
  decide +kernel
def t59860 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t59860_ok : checkTreeNode 11 72 9 [3,1,0,7,2,0,6,0,0,5] [8] [] t59860 = true := by
  decide +kernel
def t59859 : CertTree := (.branch false t97671 [(3,t97672),(5,t97673),(7,t97674),(8,t97675)])
theorem t59859_ok : checkTreeNode 11 72 9 [3,1,7,0,2,0,6,0,0,5] [] [] t59859 = true := by
  dsimp only [t59859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97671_ok,t97672_ok,t97673_ok,t97674_ok,t97675_ok]
  decide +kernel
def t59858 : CertTree := (.branch false t97666 [(2,t97667),(3,t97668),(6,t97669),(7,t97670)])
theorem t59858_ok : checkTreeNode 11 72 9 [3,1,0,0,2,6,0,0,7,5] [] [] t59858 = true := by
  dsimp only [t59858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97666_ok,t97667_ok,t97668_ok,t97669_ok,t97670_ok]
  decide +kernel
def t59857 : CertTree := (.branch false t97661 [(2,t97662),(3,t97663),(6,t97664),(8,t97665)])
theorem t59857_ok : checkTreeNode 11 72 9 [3,1,0,0,2,6,0,7,0,5] [] [] t59857 = true := by
  dsimp only [t59857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97661_ok,t97662_ok,t97663_ok,t97664_ok,t97665_ok]
  decide +kernel
def t59856 : CertTree := (.branch false t97656 [(2,t97657),(3,t97658),(7,t97659),(8,t97660)])
theorem t59856_ok : checkTreeNode 11 72 9 [3,1,0,0,2,6,7,0,0,5] [] [] t59856 = true := by
  dsimp only [t59856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97656_ok,t97657_ok,t97658_ok,t97659_ok,t97660_ok]
  decide +kernel
def t59855 : CertTree := (.branch false t97651 [(2,t97652),(5,t97653),(6,t97654),(7,t97655)])
theorem t59855_ok : checkTreeNode 11 72 9 [3,1,0,6,2,0,0,0,7,5] [] [] t59855 = true := by
  dsimp only [t59855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97651_ok,t97652_ok,t97653_ok,t97654_ok,t97655_ok]
  decide +kernel
def t59854 : CertTree := (.branch false t97646 [(2,t97647),(5,t97648),(6,t97649),(8,t97650)])
theorem t59854_ok : checkTreeNode 11 72 9 [3,1,0,6,2,0,0,7,0,5] [] [] t59854 = true := by
  dsimp only [t59854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97646_ok,t97647_ok,t97648_ok,t97649_ok,t97650_ok]
  decide +kernel
def t59853 : CertTree := (.branch false t97641 [(2,t97642),(5,t97643),(7,t97644),(8,t97645)])
theorem t59853_ok : checkTreeNode 11 72 9 [3,1,0,6,2,0,7,0,0,5] [] [] t59853 = true := by
  dsimp only [t59853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97641_ok,t97642_ok,t97643_ok,t97644_ok,t97645_ok]
  decide +kernel
def t30477 : CertTree := (.branch false t59875 [(2,t59876),(3,t59877),(5,t59878),(7,t59879)])
theorem t30477_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,6,0,7,5] [] [] t30477 = true := by
  dsimp only [t30477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59875_ok,t59876_ok,t59877_ok,t59878_ok,t59879_ok]
  decide +kernel
def t30476 : CertTree := (.branch false t59870 [(2,t59871),(3,t59872),(5,t59873),(8,t59874)])
theorem t30476_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,6,7,0,5] [] [] t30476 = true := by
  dsimp only [t30476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59870_ok,t59871_ok,t59872_ok,t59873_ok,t59874_ok]
  decide +kernel
def t30475 : CertTree := (.branch false t59865 [(2,t59866),(3,t59867),(7,t59868),(8,t59869)])
theorem t30475_ok : checkTreeNode 11 72 8 [3,1,0,0,2,7,6,0,0,5] [] [] t30475 = true := by
  dsimp only [t30475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59865_ok,t59866_ok,t59867_ok,t59868_ok,t59869_ok]
  decide +kernel
def t30474 : CertTree := (.branch false t59860 [(2,t59861),(5,t59862),(7,t59863),(8,t59864)])
theorem t30474_ok : checkTreeNode 11 72 8 [3,1,0,7,2,0,6,0,0,5] [] [] t30474 = true := by
  dsimp only [t30474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59860_ok,t59861_ok,t59862_ok,t59863_ok,t59864_ok]
  decide +kernel
def t30473 : CertTree := (.advance 1 3 t59859)
theorem t30473_ok : checkTreeNode 11 72 8 [3,1,7,0,2,0,6,0,0,5] [] [] t30473 = true := by
  dsimp only [t30473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59859_ok]
  decide +kernel
def t30472 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t30472_ok : checkTreeNode 11 72 8 [3,1,0,0,2,0,6,0,0,5] [7] [] t30472 = true := by
  decide +kernel
def t30471 : CertTree := (.advance 4 6 t59858)
theorem t30471_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,0,0,7,5] [] [] t30471 = true := by
  dsimp only [t30471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59858_ok]
  decide +kernel
def t30470 : CertTree := (.advance 4 6 t59857)
theorem t30470_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,0,7,0,5] [] [] t30470 = true := by
  dsimp only [t30470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59857_ok]
  decide +kernel
def t30469 : CertTree := (.advance 4 6 t59856)
theorem t30469_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,7,0,0,5] [] [] t30469 = true := by
  dsimp only [t30469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59856_ok]
  decide +kernel
def t30468 : CertTree := (.dual 9998 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0x9a239ce),(833,p 0x264210),(2500,p 0x4a52)] [])
theorem t30468_ok : checkTreeNode 11 72 8 [3,1,0,7,2,6,0,0,0,5] [] [] t30468 = true := by
  decide +kernel
def t30467 : CertTree := (.conflictDup 1 3 4 6)
theorem t30467_ok : checkTreeNode 11 72 8 [3,1,7,0,2,6,0,0,0,5] [] [] t30467 = true := by
  decide +kernel
def t30466 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t30466_ok : checkTreeNode 11 72 8 [3,1,0,0,2,6,0,0,0,5] [7] [] t30466 = true := by
  decide +kernel
def t30465 : CertTree := (.advance 3 5 t59855)
theorem t30465_ok : checkTreeNode 11 72 8 [3,1,0,6,2,0,0,0,7,5] [] [] t30465 = true := by
  dsimp only [t30465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59855_ok]
  decide +kernel
def t30464 : CertTree := (.advance 3 5 t59854)
theorem t30464_ok : checkTreeNode 11 72 8 [3,1,0,6,2,0,0,7,0,5] [] [] t30464 = true := by
  dsimp only [t30464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59854_ok]
  decide +kernel
def t30463 : CertTree := (.advance 3 5 t59853)
theorem t30463_ok : checkTreeNode 11 72 8 [3,1,0,6,2,0,7,0,0,5] [] [] t30463 = true := by
  dsimp only [t30463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59853_ok]
  decide +kernel
def t30462 : CertTree := (.dual 9998 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0x9a239ce),(833,p 0x264210),(2500,p 0x4a52)] [])
theorem t30462_ok : checkTreeNode 11 72 8 [3,1,0,6,2,7,0,0,0,5] [] [] t30462 = true := by
  decide +kernel
def t30461 : CertTree := (.conflictDup 1 3 3 5)
theorem t30461_ok : checkTreeNode 11 72 8 [3,1,7,6,2,0,0,0,0,5] [] [] t30461 = true := by
  decide +kernel
def t30460 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t30460_ok : checkTreeNode 11 72 8 [3,1,0,6,2,0,0,0,0,5] [7] [] t30460 = true := by
  decide +kernel
def t12607 : CertTree := (.branch false t30472 [(2,t30473),(3,t30474),(5,t30475),(7,t30476),(8,t30477)])
theorem t12607_ok : checkTreeNode 11 72 7 [3,1,0,0,2,0,6,0,0,5] [] [] t12607 = true := by
  dsimp only [t12607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30472_ok,t30473_ok,t30474_ok,t30475_ok,t30476_ok,t30477_ok]
  decide +kernel
def t12606 : CertTree := (.branch false t30466 [(2,t30467),(3,t30468),(6,t30469),(7,t30470),(8,t30471)])
theorem t12606_ok : checkTreeNode 11 72 7 [3,1,0,0,2,6,0,0,0,5] [] [] t12606 = true := by
  dsimp only [t12606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30466_ok,t30467_ok,t30468_ok,t30469_ok,t30470_ok,t30471_ok]
  decide +kernel
def t12605 : CertTree := (.branch false t30460 [(2,t30461),(5,t30462),(6,t30463),(7,t30464),(8,t30465)])
theorem t12605_ok : checkTreeNode 11 72 7 [3,1,0,6,2,0,0,0,0,5] [] [] t12605 = true := by
  dsimp only [t12605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30460_ok,t30461_ok,t30462_ok,t30463_ok,t30464_ok,t30465_ok]
  decide +kernel
end Pure11L72
