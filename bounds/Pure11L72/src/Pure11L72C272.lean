import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224972 : CertTree := (.conflictDup 4 7 7 10)
theorem t224972_ok : checkTreeNode 11 72 15 [7,4,1,0,9,10,3,14,6,2] [] [] t224972 = true := by
  decide +kernel
def t224971 : CertTree := (.conflictDup 1 4 4 6)
theorem t224971_ok : checkTreeNode 11 72 15 [7,4,1,14,9,10,3,0,6,2] [] [] t224971 = true := by
  decide +kernel
def t224970 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t224970_ok : checkTreeNode 11 72 15 [7,4,1,0,9,10,3,0,6,2] [14] [] t224970 = true := by
  decide +kernel
def t224969 : CertTree := (.conflictDup 1 4 7 9)
theorem t224969_ok : checkTreeNode 11 72 15 [4,8,1,10,6,0,3,14,5,2] [] [] t224969 = true := by
  decide +kernel
def t224968 : CertTree := (.conflictDup 2 5 5 7)
theorem t224968_ok : checkTreeNode 11 72 15 [4,8,1,10,6,14,3,0,5,2] [] [] t224968 = true := by
  decide +kernel
def t224967 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t224967_ok : checkTreeNode 11 72 15 [4,8,1,10,6,0,3,0,5,2] [14] [] t224967 = true := by
  decide +kernel
def t218138 : CertTree := (.branch false t224970 [(3,t224971),(7,t224972)])
theorem t218138_ok : checkTreeNode 11 72 14 [7,4,1,0,9,10,3,0,6,2] [] [] t218138 = true := by
  dsimp only [t218138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224970_ok,t224971_ok,t224972_ok]
  decide +kernel
def t218137 : CertTree := (.conflictDup 4 6 7 9)
theorem t218137_ok : checkTreeNode 11 72 14 [6,4,1,0,8,12,3,13,7,2] [] [] t218137 = true := by
  decide +kernel
def t218136 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t218136_ok : checkTreeNode 11 72 14 [6,4,1,13,8,12,3,0,7,2] [] [] t218136 = true := by
  decide +kernel
def t218135 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t218135_ok : checkTreeNode 11 72 14 [6,4,1,0,8,12,3,0,7,2] [13] [] t218135 = true := by
  decide +kernel
def t218134 : CertTree := (.branch false t224967 [(5,t224968),(7,t224969)])
theorem t218134_ok : checkTreeNode 11 72 14 [4,8,1,10,6,0,3,0,5,2] [] [] t218134 = true := by
  dsimp only [t218134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224967_ok,t224968_ok,t224969_ok]
  decide +kernel
def t218133 : CertTree := (.conflictDup 4 6 7 9)
theorem t218133_ok : checkTreeNode 11 72 14 [4,5,1,0,7,13,3,8,12,2] [] [] t218133 = true := by
  decide +kernel
def t218132 : CertTree := (.conflictDup 2 4 8 10)
theorem t218132_ok : checkTreeNode 11 72 14 [4,5,1,13,7,0,3,8,12,2] [] [] t218132 = true := by
  decide +kernel
def t218131 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t218131_ok : checkTreeNode 11 72 14 [4,5,1,0,7,0,3,8,12,2] [13] [] t218131 = true := by
  decide +kernel
def t218130 : CertTree := (.conflictDup 5 7 8 10)
theorem t218130_ok : checkTreeNode 11 72 14 [4,5,1,0,7,12,3,8,13,2] [] [] t218130 = true := by
  decide +kernel
def t218129 : CertTree := (.conflictDup 0 4 5 8)
theorem t218129_ok : checkTreeNode 11 72 14 [4,5,1,13,7,12,3,8,0,2] [] [] t218129 = true := by
  decide +kernel
def t218128 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t218128_ok : checkTreeNode 11 72 14 [4,5,1,0,7,12,3,8,0,2] [13] [] t218128 = true := by
  decide +kernel
def t203815 : CertTree := (.advance 5 7 t218138)
theorem t203815_ok : checkTreeNode 11 72 13 [7,4,1,0,9,10,3,0,6,2] [] [] t203815 = true := by
  dsimp only [t203815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218138_ok]
  decide +kernel
def t203814 : CertTree := (.dual 7 [(1,p 0x44731458a41852082102)] [])
theorem t203814_ok : checkTreeNode 11 72 13 [6,4,1,0,8,0,3,12,7,2] [] [] t203814 = true := by
  decide +kernel
def t203813 : CertTree := (.branch false t218135 [(3,t218136),(7,t218137)])
theorem t203813_ok : checkTreeNode 11 72 13 [6,4,1,0,8,12,3,0,7,2] [] [] t203813 = true := by
  dsimp only [t203813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218135_ok,t218136_ok,t218137_ok]
  decide +kernel
def t203812 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t203812_ok : checkTreeNode 11 72 13 [6,4,1,12,8,0,3,0,7,2] [] [] t203812 = true := by
  decide +kernel
def t203811 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t203811_ok : checkTreeNode 11 72 13 [6,4,1,0,8,0,3,0,7,2] [12] [] t203811 = true := by
  decide +kernel
def t203810 : CertTree := (.advance 0 3 t218134)
theorem t203810_ok : checkTreeNode 11 72 13 [4,8,1,10,6,0,3,0,5,2] [] [] t203810 = true := by
  dsimp only [t203810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218134_ok]
  decide +kernel
def t203809 : CertTree := (.branch false t218131 [(3,t218132),(5,t218133)])
theorem t203809_ok : checkTreeNode 11 72 13 [4,5,1,0,7,0,3,8,12,2] [] [] t203809 = true := by
  dsimp only [t203809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218131_ok,t218132_ok,t218133_ok]
  decide +kernel
def t203808 : CertTree := (.branch false t218128 [(3,t218129),(8,t218130)])
theorem t203808_ok : checkTreeNode 11 72 13 [4,5,1,0,7,12,3,8,0,2] [] [] t203808 = true := by
  dsimp only [t203808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218128_ok,t218129_ok,t218130_ok]
  decide +kernel
def t203807 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t203807_ok : checkTreeNode 11 72 13 [4,5,1,12,7,0,3,8,0,2] [] [] t203807 = true := by
  decide +kernel
def t203806 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t203806_ok : checkTreeNode 11 72 13 [4,5,1,0,7,0,3,8,0,2] [12] [] t203806 = true := by
  decide +kernel
def t177936 : CertTree := (.advance 0 3 t203815)
theorem t177936_ok : checkTreeNode 11 72 12 [7,4,1,0,9,10,3,0,6,2] [] [] t177936 = true := by
  dsimp only [t177936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203815_ok]
  decide +kernel
def t177935 : CertTree := (.branch false t203811 [(3,t203812),(5,t203813),(7,t203814)])
theorem t177935_ok : checkTreeNode 11 72 12 [6,4,1,0,8,0,3,0,7,2] [] [] t177935 = true := by
  dsimp only [t177935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203811_ok,t203812_ok,t203813_ok,t203814_ok]
  decide +kernel
def t177934 : CertTree := (.advance 0 2 t203810)
theorem t177934_ok : checkTreeNode 11 72 12 [4,8,1,10,6,0,3,0,5,2] [] [] t177934 = true := by
  dsimp only [t177934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203810_ok]
  decide +kernel
def t177933 : CertTree := (.branch false t203806 [(3,t203807),(5,t203808),(8,t203809)])
theorem t177933_ok : checkTreeNode 11 72 12 [4,5,1,0,7,0,3,8,0,2] [] [] t177933 = true := by
  dsimp only [t177933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203806_ok,t203807_ok,t203808_ok,t203809_ok]
  decide +kernel
def t143925 : CertTree := (.dual 2 [(1,p 0x18c6122106),(1,p 0x318c)] [])
theorem t143925_ok : checkTreeNode 11 72 11 [7,4,1,0,9,0,3,10,6,2] [] [] t143925 = true := by
  decide +kernel
def t143924 : CertTree := (.advance 0 2 t177936)
theorem t143924_ok : checkTreeNode 11 72 11 [7,4,1,0,9,10,3,0,6,2] [] [] t143924 = true := by
  dsimp only [t143924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177936_ok]
  decide +kernel
def t143923 : CertTree := (.conflictDup 0 2 2 4)
theorem t143923_ok : checkTreeNode 11 72 11 [7,4,1,10,9,0,3,0,6,2] [] [] t143923 = true := by
  decide +kernel
def t143922 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143922_ok : checkTreeNode 11 72 11 [7,4,1,0,9,0,3,0,6,2] [10] [] t143922 = true := by
  decide +kernel
def t143921 : CertTree := (.conflictDup 0 3 6 8)
theorem t143921_ok : checkTreeNode 11 72 11 [8,4,1,0,6,0,3,10,7,2] [] [] t143921 = true := by
  decide +kernel
def t143920 : CertTree := (.conflictDup 0 3 5 7)
theorem t143920_ok : checkTreeNode 11 72 11 [8,4,1,0,6,10,3,0,7,2] [] [] t143920 = true := by
  decide +kernel
def t143919 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t143919_ok : checkTreeNode 11 72 11 [8,4,1,10,6,0,3,0,7,2] [] [] t143919 = true := by
  decide +kernel
def t143918 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143918_ok : checkTreeNode 11 72 11 [8,4,1,0,6,0,3,0,7,2] [10] [] t143918 = true := by
  decide +kernel
def t143917 : CertTree := (.advance 0 3 t177935)
theorem t143917_ok : checkTreeNode 11 72 11 [6,4,1,0,8,0,3,0,7,2] [] [] t143917 = true := by
  dsimp only [t143917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177935_ok]
  decide +kernel
def t143916 : CertTree := (.conflictDup 4 7 7 10)
theorem t143916_ok : checkTreeNode 11 72 11 [4,0,1,0,8,6,3,10,5,2] [] [] t143916 = true := by
  decide +kernel
def t143915 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143915_ok : checkTreeNode 11 72 11 [4,0,1,10,8,6,3,0,5,2] [] [] t143915 = true := by
  decide +kernel
def t143914 : CertTree := (.conflictDup 0 2 4 6)
theorem t143914_ok : checkTreeNode 11 72 11 [4,10,1,0,8,6,3,0,5,2] [] [] t143914 = true := by
  decide +kernel
def t143913 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143913_ok : checkTreeNode 11 72 11 [4,0,1,0,8,6,3,0,5,2] [10] [] t143913 = true := by
  decide +kernel
def t143912 : CertTree := (.conflictDup 2 5 7 9)
theorem t143912_ok : checkTreeNode 11 72 11 [4,0,1,8,6,0,3,10,5,2] [] [] t143912 = true := by
  decide +kernel
def t143911 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143911_ok : checkTreeNode 11 72 11 [4,0,1,8,6,10,3,0,5,2] [] [] t143911 = true := by
  decide +kernel
def t143910 : CertTree := (.conflictDup 0 2 3 5)
theorem t143910_ok : checkTreeNode 11 72 11 [4,10,1,8,6,0,3,0,5,2] [] [] t143910 = true := by
  decide +kernel
def t143909 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143909_ok : checkTreeNode 11 72 11 [4,0,1,8,6,0,3,0,5,2] [10] [] t143909 = true := by
  decide +kernel
def t143908 : CertTree := (.conflictDup 0 3 6 8)
theorem t143908_ok : checkTreeNode 11 72 11 [4,8,1,0,6,0,3,10,5,2] [] [] t143908 = true := by
  decide +kernel
def t143907 : CertTree := (.conflictDup 0 3 5 7)
theorem t143907_ok : checkTreeNode 11 72 11 [4,8,1,0,6,10,3,0,5,2] [] [] t143907 = true := by
  decide +kernel
def t143906 : CertTree := (.advance 2 4 t177934)
theorem t143906_ok : checkTreeNode 11 72 11 [4,8,1,10,6,0,3,0,5,2] [] [] t143906 = true := by
  dsimp only [t143906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177934_ok]
  decide +kernel
def t143905 : CertTree := (.dual 10000 [(294,p 0x2a520e3c731458a41852082102),(1471,p 0x1521071e398a2c420c2104),(588,p 0x29081e318a24420c2104),(294,p 0x1284063182108),(882,p 0x318c)] [])
theorem t143905_ok : checkTreeNode 11 72 11 [4,8,1,0,6,0,3,0,5,2] [10] [] t143905 = true := by
  decide +kernel
def t143904 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t143904_ok : checkTreeNode 11 72 11 [4,0,1,0,6,5,3,10,7,2] [] [] t143904 = true := by
  decide +kernel
def t143903 : CertTree := (.conflictDup 2 4 4 6)
theorem t143903_ok : checkTreeNode 11 72 11 [4,0,1,10,6,5,3,0,7,2] [] [] t143903 = true := by
  decide +kernel
def t143902 : CertTree := (.conflictDup 0 2 4 7)
theorem t143902_ok : checkTreeNode 11 72 11 [4,10,1,0,6,5,3,0,7,2] [] [] t143902 = true := by
  decide +kernel
def t143901 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143901_ok : checkTreeNode 11 72 11 [4,0,1,0,6,5,3,0,7,2] [10] [] t143901 = true := by
  decide +kernel
def t143900 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t143900_ok : checkTreeNode 11 72 11 [4,0,1,5,0,8,3,10,7,2] [] [] t143900 = true := by
  decide +kernel
def t143899 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t143899_ok : checkTreeNode 11 72 11 [4,0,1,5,10,8,3,0,7,2] [] [] t143899 = true := by
  decide +kernel
def t143898 : CertTree := (.conflictDup 1 3 5 7)
theorem t143898_ok : checkTreeNode 11 72 11 [4,10,1,5,0,8,3,0,7,2] [] [] t143898 = true := by
  decide +kernel
def t143897 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143897_ok : checkTreeNode 11 72 11 [4,0,1,5,0,8,3,0,7,2] [10] [] t143897 = true := by
  decide +kernel
def t143896 : CertTree := (.advance 6 8 t177933)
theorem t143896_ok : checkTreeNode 11 72 11 [4,5,1,0,7,0,3,8,0,2] [] [] t143896 = true := by
  dsimp only [t143896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177933_ok]
  decide +kernel
def t104520 : CertTree := (.conflictDup 0 3 6 8)
theorem t104520_ok : checkTreeNode 11 72 10 [7,4,1,0,0,0,3,9,6,2] [] [] t104520 = true := by
  decide +kernel
def t104519 : CertTree := (.conflictDup 0 3 5 7)
theorem t104519_ok : checkTreeNode 11 72 10 [7,4,1,0,0,9,3,0,6,2] [] [] t104519 = true := by
  decide +kernel
def t104518 : CertTree := (.branch false t143922 [(3,t143923),(5,t143924),(7,t143925)])
theorem t104518_ok : checkTreeNode 11 72 10 [7,4,1,0,9,0,3,0,6,2] [] [] t104518 = true := by
  dsimp only [t104518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143922_ok,t143923_ok,t143924_ok,t143925_ok]
  decide +kernel
def t104517 : CertTree := (.dual 5 [(1,p 0xa92838f3452902946),(1,p 0x1a294a),(1,p 0x318c)] [])
theorem t104517_ok : checkTreeNode 11 72 10 [7,4,1,9,0,0,3,0,6,2] [] [] t104517 = true := by
  decide +kernel
def t104516 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t104516_ok : checkTreeNode 11 72 10 [7,4,1,0,0,0,3,0,6,2] [9] [] t104516 = true := by
  decide +kernel
def t104515 : CertTree := (.branch false t143918 [(3,t143919),(5,t143920),(7,t143921)])
theorem t104515_ok : checkTreeNode 11 72 10 [8,4,1,0,6,0,3,0,7,2] [] [] t104515 = true := by
  dsimp only [t104515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143918_ok,t143919_ok,t143920_ok,t143921_ok]
  decide +kernel
def t104514 : CertTree := (.conflictDup 0 3 6 8)
theorem t104514_ok : checkTreeNode 11 72 10 [7,4,1,0,6,0,3,9,8,2] [] [] t104514 = true := by
  decide +kernel
def t104513 : CertTree := (.conflictDup 0 3 5 7)
theorem t104513_ok : checkTreeNode 11 72 10 [7,4,1,0,6,9,3,0,8,2] [] [] t104513 = true := by
  decide +kernel
def t104512 : CertTree := (.conflictDup 2 4 8 10)
theorem t104512_ok : checkTreeNode 11 72 10 [7,4,1,9,6,0,3,0,8,2] [] [] t104512 = true := by
  decide +kernel
def t104511 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t104511_ok : checkTreeNode 11 72 10 [7,4,1,0,6,0,3,0,8,2] [9] [] t104511 = true := by
  decide +kernel
def t104510 : CertTree := (.advance 0 2 t143917)
theorem t104510_ok : checkTreeNode 11 72 10 [6,4,1,0,8,0,3,0,7,2] [] [] t104510 = true := by
  dsimp only [t104510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143917_ok]
  decide +kernel
def t104509 : CertTree := (.branch false t143913 [(1,t143914),(3,t143915),(7,t143916)])
theorem t104509_ok : checkTreeNode 11 72 10 [4,0,1,0,8,6,3,0,5,2] [] [] t104509 = true := by
  dsimp only [t104509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143913_ok,t143914_ok,t143915_ok,t143916_ok]
  decide +kernel
def t104508 : CertTree := (.conflictDup 4 6 7 9)
theorem t104508_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,3,9,5,2] [] [] t104508 = true := by
  decide +kernel
def t104507 : CertTree := (.dual 25 [(1,p 0x2a520e2106162082),(2,p 0x2a520e2106122082),(1,p 0x152107122082)] [])
theorem t104507_ok : checkTreeNode 11 72 10 [4,0,1,9,6,8,3,0,5,2] [] [] t104507 = true := by
  decide +kernel
def t104506 : CertTree := (.conflictDup 0 3 4 6)
theorem t104506_ok : checkTreeNode 11 72 10 [4,9,1,0,6,8,3,0,5,2] [] [] t104506 = true := by
  decide +kernel
def t104505 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104505_ok : checkTreeNode 11 72 10 [4,0,1,0,6,8,3,0,5,2] [9] [] t104505 = true := by
  decide +kernel
def t104504 : CertTree := (.branch false t143909 [(1,t143910),(5,t143911),(7,t143912)])
theorem t104504_ok : checkTreeNode 11 72 10 [4,0,1,8,6,0,3,0,5,2] [] [] t104504 = true := by
  dsimp only [t104504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143909_ok,t143910_ok,t143911_ok,t143912_ok]
  decide +kernel
def t104503 : CertTree := (.branch false t143905 [(3,t143906),(5,t143907),(7,t143908)])
theorem t104503_ok : checkTreeNode 11 72 10 [4,8,1,0,6,0,3,0,5,2] [] [] t104503 = true := by
  dsimp only [t104503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143905_ok,t143906_ok,t143907_ok,t143908_ok]
  decide +kernel
def t104502 : CertTree := (.branch false t143901 [(1,t143902),(3,t143903),(7,t143904)])
theorem t104502_ok : checkTreeNode 11 72 10 [4,0,1,0,6,5,3,0,7,2] [] [] t104502 = true := by
  dsimp only [t104502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143901_ok,t143902_ok,t143903_ok,t143904_ok]
  decide +kernel
def t104501 : CertTree := (.conflictDup 4 7 7 9)
theorem t104501_ok : checkTreeNode 11 72 10 [4,0,1,0,5,7,3,9,6,2] [] [] t104501 = true := by
  decide +kernel
def t104500 : CertTree := (.conflictDup 2 4 5 7)
theorem t104500_ok : checkTreeNode 11 72 10 [4,0,1,9,5,7,3,0,6,2] [] [] t104500 = true := by
  decide +kernel
def t104499 : CertTree := (.conflictDup 1 3 5 7)
theorem t104499_ok : checkTreeNode 11 72 10 [4,9,1,0,5,7,3,0,6,2] [] [] t104499 = true := by
  decide +kernel
def t104498 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104498_ok : checkTreeNode 11 72 10 [4,0,1,0,5,7,3,0,6,2] [9] [] t104498 = true := by
  decide +kernel
def t104497 : CertTree := (.branch false t143897 [(1,t143898),(4,t143899),(7,t143900)])
theorem t104497_ok : checkTreeNode 11 72 10 [4,0,1,5,0,8,3,0,7,2] [] [] t104497 = true := by
  dsimp only [t104497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143897_ok,t143898_ok,t143899_ok,t143900_ok]
  decide +kernel
def t104496 : CertTree := (.advance 0 3 t143896)
theorem t104496_ok : checkTreeNode 11 72 10 [4,5,1,0,7,0,3,8,0,2] [] [] t104496 = true := by
  dsimp only [t104496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143896_ok]
  decide +kernel
def t65646 : CertTree := (.branch false t104516 [(3,t104517),(4,t104518),(5,t104519),(7,t104520)])
theorem t65646_ok : checkTreeNode 11 72 9 [7,4,1,0,0,0,3,0,6,2] [] [] t65646 = true := by
  dsimp only [t65646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104516_ok,t104517_ok,t104518_ok,t104519_ok,t104520_ok]
  decide +kernel
def t65645 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t65645_ok : checkTreeNode 11 72 9 [0,4,1,0,6,0,3,8,7,2] [] [] t65645 = true := by
  decide +kernel
def t65644 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t65644_ok : checkTreeNode 11 72 9 [0,4,1,0,6,8,3,0,7,2] [] [] t65644 = true := by
  decide +kernel
def t65643 : CertTree := (.conflictDup 2 4 8 10)
theorem t65643_ok : checkTreeNode 11 72 9 [0,4,1,8,6,0,3,0,7,2] [] [] t65643 = true := by
  decide +kernel
def t65642 : CertTree := (.advance 8 10 t104515)
theorem t65642_ok : checkTreeNode 11 72 9 [8,4,1,0,6,0,3,0,7,2] [] [] t65642 = true := by
  dsimp only [t65642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104515_ok]
  decide +kernel
def t65641 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t65641_ok : checkTreeNode 11 72 9 [0,4,1,0,6,0,3,0,7,2] [8] [] t65641 = true := by
  decide +kernel
def t65640 : CertTree := (.branch false t104511 [(3,t104512),(5,t104513),(7,t104514)])
theorem t65640_ok : checkTreeNode 11 72 9 [7,4,1,0,6,0,3,0,8,2] [] [] t65640 = true := by
  dsimp only [t65640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104511_ok,t104512_ok,t104513_ok,t104514_ok]
  decide +kernel
def t65639 : CertTree := (.conflictDup 0 2 6 8)
theorem t65639_ok : checkTreeNode 11 72 9 [7,4,1,0,6,0,3,8,0,2] [] [] t65639 = true := by
  decide +kernel
def t65638 : CertTree := (.conflictDup 0 2 5 7)
theorem t65638_ok : checkTreeNode 11 72 9 [7,4,1,0,6,8,3,0,0,2] [] [] t65638 = true := by
  decide +kernel
def t65637 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t65637_ok : checkTreeNode 11 72 9 [7,4,1,8,6,0,3,0,0,2] [] [] t65637 = true := by
  decide +kernel
def t65636 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65636_ok : checkTreeNode 11 72 9 [7,4,1,0,6,0,3,0,0,2] [8] [] t65636 = true := by
  decide +kernel
def t65635 : CertTree := (.conflictDup 0 3 6 8)
theorem t65635_ok : checkTreeNode 11 72 9 [6,4,1,0,0,0,3,8,7,2] [] [] t65635 = true := by
  decide +kernel
def t65634 : CertTree := (.conflictDup 0 3 5 7)
theorem t65634_ok : checkTreeNode 11 72 9 [6,4,1,0,0,8,3,0,7,2] [] [] t65634 = true := by
  decide +kernel
def t65633 : CertTree := (.advance 8 10 t104510)
theorem t65633_ok : checkTreeNode 11 72 9 [6,4,1,0,8,0,3,0,7,2] [] [] t65633 = true := by
  dsimp only [t65633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104510_ok]
  decide +kernel
def t65632 : CertTree := (.conflictDup 2 4 8 10)
theorem t65632_ok : checkTreeNode 11 72 9 [6,4,1,8,0,0,3,0,7,2] [] [] t65632 = true := by
  decide +kernel
def t65631 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t65631_ok : checkTreeNode 11 72 9 [6,4,1,0,0,0,3,0,7,2] [8] [] t65631 = true := by
  decide +kernel
def t65630 : CertTree := (.conflictDup 0 2 8 10)
theorem t65630_ok : checkTreeNode 11 72 9 [6,4,1,0,7,0,3,0,8,2] [] [] t65630 = true := by
  decide +kernel
def t65629 : CertTree := (.conflictDup 0 3 6 8)
theorem t65629_ok : checkTreeNode 11 72 9 [6,4,1,0,7,0,3,8,0,2] [] [] t65629 = true := by
  decide +kernel
def t65628 : CertTree := (.conflictDup 0 3 5 7)
theorem t65628_ok : checkTreeNode 11 72 9 [6,4,1,0,7,8,3,0,0,2] [] [] t65628 = true := by
  decide +kernel
def t65627 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t65627_ok : checkTreeNode 11 72 9 [6,4,1,8,7,0,3,0,0,2] [] [] t65627 = true := by
  decide +kernel
def t65626 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65626_ok : checkTreeNode 11 72 9 [6,4,1,0,7,0,3,0,0,2] [8] [] t65626 = true := by
  decide +kernel
def t65625 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t65625_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,3,8,5,2] [] [] t65625 = true := by
  decide +kernel
def t65624 : CertTree := (.advance 5 7 t104509)
theorem t65624_ok : checkTreeNode 11 72 9 [4,0,1,0,8,6,3,0,5,2] [] [] t65624 = true := by
  dsimp only [t65624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104509_ok]
  decide +kernel
def t65623 : CertTree := (.conflictDup 2 4 5 7)
theorem t65623_ok : checkTreeNode 11 72 9 [4,0,1,8,0,6,3,0,5,2] [] [] t65623 = true := by
  decide +kernel
def t65622 : CertTree := (.conflictDup 1 3 5 7)
theorem t65622_ok : checkTreeNode 11 72 9 [4,8,1,0,0,6,3,0,5,2] [] [] t65622 = true := by
  decide +kernel
def t65621 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65621_ok : checkTreeNode 11 72 9 [4,0,1,0,0,6,3,0,5,2] [8] [] t65621 = true := by
  decide +kernel
def t65620 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65620_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,3,8,5,2] [] [] t65620 = true := by
  decide +kernel
def t65619 : CertTree := (.branch false t104505 [(1,t104506),(3,t104507),(7,t104508)])
theorem t65619_ok : checkTreeNode 11 72 9 [4,0,1,0,6,8,3,0,5,2] [] [] t65619 = true := by
  dsimp only [t65619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104505_ok,t104506_ok,t104507_ok,t104508_ok]
  decide +kernel
def t65618 : CertTree := (.advance 2 4 t104504)
theorem t65618_ok : checkTreeNode 11 72 9 [4,0,1,8,6,0,3,0,5,2] [] [] t65618 = true := by
  dsimp only [t65618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104504_ok]
  decide +kernel
def t65617 : CertTree := (.advance 1 3 t104503)
theorem t65617_ok : checkTreeNode 11 72 9 [4,8,1,0,6,0,3,0,5,2] [] [] t65617 = true := by
  dsimp only [t65617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104503_ok]
  decide +kernel
def t65616 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65616_ok : checkTreeNode 11 72 9 [4,0,1,0,6,0,3,0,5,2] [8] [] t65616 = true := by
  decide +kernel
def t65615 : CertTree := (.advance 8 10 t104502)
theorem t65615_ok : checkTreeNode 11 72 9 [4,0,1,0,6,5,3,0,7,2] [] [] t65615 = true := by
  dsimp only [t65615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104502_ok]
  decide +kernel
def t65614 : CertTree := (.branch false t104498 [(1,t104499),(3,t104500),(7,t104501)])
theorem t65614_ok : checkTreeNode 11 72 9 [4,0,1,0,5,7,3,0,6,2] [] [] t65614 = true := by
  dsimp only [t65614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104498_ok,t104499_ok,t104500_ok,t104501_ok]
  decide +kernel
def t65613 : CertTree := (.conflictDup 0 2 8 10)
theorem t65613_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,3,0,8,2] [] [] t65613 = true := by
  decide +kernel
def t65612 : CertTree := (.conflictDup 0 3 6 8)
theorem t65612_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,3,8,0,2] [] [] t65612 = true := by
  decide +kernel
def t65611 : CertTree := (.conflictDup 0 3 5 7)
theorem t65611_ok : checkTreeNode 11 72 9 [4,6,1,0,5,8,3,0,0,2] [] [] t65611 = true := by
  decide +kernel
def t65610 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t65610_ok : checkTreeNode 11 72 9 [4,6,1,8,5,0,3,0,0,2] [] [] t65610 = true := by
  decide +kernel
def t65609 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65609_ok : checkTreeNode 11 72 9 [4,6,1,0,5,0,3,0,0,2] [8] [] t65609 = true := by
  decide +kernel
def t65608 : CertTree := (.dual 10002 [(1111,p 0x89e314818a3122082),(556,p 0x89a294814a3122082)] [])
theorem t65608_ok : checkTreeNode 11 72 9 [4,0,1,5,0,0,3,8,7,2] [] [] t65608 = true := by
  decide +kernel
def t65607 : CertTree := (.advance 8 10 t104497)
theorem t65607_ok : checkTreeNode 11 72 9 [4,0,1,5,0,8,3,0,7,2] [] [] t65607 = true := by
  dsimp only [t65607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104497_ok]
  decide +kernel
def t65606 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65606_ok : checkTreeNode 11 72 9 [4,0,1,5,8,0,3,0,7,2] [] [] t65606 = true := by
  decide +kernel
def t65605 : CertTree := (.conflictDup 1 3 8 10)
theorem t65605_ok : checkTreeNode 11 72 9 [4,8,1,5,0,0,3,0,7,2] [] [] t65605 = true := by
  decide +kernel
def t65604 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65604_ok : checkTreeNode 11 72 9 [4,0,1,5,0,0,3,0,7,2] [8] [] t65604 = true := by
  decide +kernel
def t65603 : CertTree := (.conflictDup 5 7 8 10)
theorem t65603_ok : checkTreeNode 11 72 9 [4,0,1,5,0,7,3,0,8,2] [] [] t65603 = true := by
  decide +kernel
def t65602 : CertTree := (.dual 10003 [(102,p 0x54a4a0524e292622394818a3162882),(1225,p 0x54a4a0524e25261e314818a3122082),(306,p 0x525214a5122082)] [])
theorem t65602_ok : checkTreeNode 11 72 9 [4,0,1,5,0,7,3,8,0,2] [] [] t65602 = true := by
  decide +kernel
def t65601 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t65601_ok : checkTreeNode 11 72 9 [4,0,1,5,8,7,3,0,0,2] [] [] t65601 = true := by
  decide +kernel
def t65600 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t65600_ok : checkTreeNode 11 72 9 [4,8,1,5,0,7,3,0,0,2] [] [] t65600 = true := by
  decide +kernel
def t65599 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t65599_ok : checkTreeNode 11 72 9 [4,0,1,5,0,7,3,0,0,2] [8] [] t65599 = true := by
  decide +kernel
def t65598 : CertTree := (.conflictDup 0 3 8 10)
theorem t65598_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,3,0,8,2] [] [] t65598 = true := by
  decide +kernel
def t65597 : CertTree := (.advance 0 2 t104496)
theorem t65597_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,3,8,0,2] [] [] t65597 = true := by
  dsimp only [t65597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104496_ok]
  decide +kernel
def t65596 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(1667,p 0xaa2420e)] [])
theorem t65596_ok : checkTreeNode 11 72 9 [4,5,1,0,7,8,3,0,0,2] [] [] t65596 = true := by
  decide +kernel
def t65595 : CertTree := (.conflictDup 0 2 2 4)
theorem t65595_ok : checkTreeNode 11 72 9 [4,5,1,8,7,0,3,0,0,2] [] [] t65595 = true := by
  decide +kernel
def t65594 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65594_ok : checkTreeNode 11 72 9 [4,5,1,0,7,0,3,0,0,2] [8] [] t65594 = true := by
  decide +kernel
def t34657 : CertTree := (.dual 30 [(1,p 0x1544f18830a410b),(2,p 0x113cd1483084109),(2,p 0x1e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t34657_ok : checkTreeNode 11 72 8 [0,4,1,0,0,0,3,7,6,2] [] [] t34657 = true := by
  decide +kernel
def t34656 : CertTree := (.dual 10000 [(833,p 0x54a41c420c3cb14830a4109),(834,p 0x2a420e3c91083084107),(833,p 0x2108164884187),(1667,p 0xa5283)] [])
theorem t34656_ok : checkTreeNode 11 72 8 [0,4,1,0,0,7,3,0,6,2] [] [] t34656 = true := by
  decide +kernel
def t34655 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34655_ok : checkTreeNode 11 72 8 [0,4,1,0,7,0,3,0,6,2] [] [] t34655 = true := by
  decide +kernel
def t34654 : CertTree := (.conflictDup 2 4 8 10)
theorem t34654_ok : checkTreeNode 11 72 8 [0,4,1,7,0,0,3,0,6,2] [] [] t34654 = true := by
  decide +kernel
def t34653 : CertTree := (.advance 8 10 t65646)
theorem t34653_ok : checkTreeNode 11 72 8 [7,4,1,0,0,0,3,0,6,2] [] [] t34653 = true := by
  dsimp only [t34653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65646_ok]
  decide +kernel
def t34652 : CertTree := (.dual 30 [(1,p 0xa94839544f18830a410b),(2,p 0xa9483913cd1483084109),(2,p 0x29081e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t34652_ok : checkTreeNode 11 72 8 [0,4,1,0,0,0,3,0,6,2] [7] [] t34652 = true := by
  decide +kernel
def t34651 : CertTree := (.branch false t65641 [(0,t65642),(3,t65643),(5,t65644),(7,t65645)])
theorem t34651_ok : checkTreeNode 11 72 8 [0,4,1,0,6,0,3,0,7,2] [] [] t34651 = true := by
  dsimp only [t34651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65641_ok,t65642_ok,t65643_ok,t65644_ok,t65645_ok]
  decide +kernel
def t34650 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628d1483084109),(834,p 0xa94940a49c88e628b1483084107)] [])
theorem t34650_ok : checkTreeNode 11 72 8 [0,4,1,0,6,0,3,7,0,2] [] [] t34650 = true := by
  decide +kernel
def t34649 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t34649_ok : checkTreeNode 11 72 8 [0,4,1,0,6,7,3,0,0,2] [] [] t34649 = true := by
  decide +kernel
def t34648 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t34648_ok : checkTreeNode 11 72 8 [0,4,1,7,6,0,3,0,0,2] [] [] t34648 = true := by
  decide +kernel
def t34647 : CertTree := (.branch false t65636 [(3,t65637),(5,t65638),(7,t65639),(8,t65640)])
theorem t34647_ok : checkTreeNode 11 72 8 [7,4,1,0,6,0,3,0,0,2] [] [] t34647 = true := by
  dsimp only [t34647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65636_ok,t65637_ok,t65638_ok,t65639_ok,t65640_ok]
  decide +kernel
def t34646 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t34646_ok : checkTreeNode 11 72 8 [0,4,1,0,6,0,3,0,0,2] [7] [] t34646 = true := by
  decide +kernel
def t34645 : CertTree := (.branch false t65631 [(3,t65632),(4,t65633),(5,t65634),(7,t65635)])
theorem t34645_ok : checkTreeNode 11 72 8 [6,4,1,0,0,0,3,0,7,2] [] [] t34645 = true := by
  dsimp only [t34645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65631_ok,t65632_ok,t65633_ok,t65634_ok,t65635_ok]
  decide +kernel
def t34644 : CertTree := (.conflictDup 0 2 6 8)
theorem t34644_ok : checkTreeNode 11 72 8 [6,4,1,0,0,0,3,7,0,2] [] [] t34644 = true := by
  decide +kernel
def t34643 : CertTree := (.conflictDup 0 2 5 7)
theorem t34643_ok : checkTreeNode 11 72 8 [6,4,1,0,0,7,3,0,0,2] [] [] t34643 = true := by
  decide +kernel
def t34642 : CertTree := (.branch false t65626 [(3,t65627),(5,t65628),(7,t65629),(8,t65630)])
theorem t34642_ok : checkTreeNode 11 72 8 [6,4,1,0,7,0,3,0,0,2] [] [] t34642 = true := by
  dsimp only [t34642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65626_ok,t65627_ok,t65628_ok,t65629_ok,t65630_ok]
  decide +kernel
def t34641 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t34641_ok : checkTreeNode 11 72 8 [6,4,1,7,0,0,3,0,0,2] [] [] t34641 = true := by
  decide +kernel
def t34640 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t34640_ok : checkTreeNode 11 72 8 [6,4,1,0,0,0,3,0,0,2] [7] [] t34640 = true := by
  decide +kernel
def t34639 : CertTree := (.branch false t65621 [(1,t65622),(3,t65623),(4,t65624),(7,t65625)])
theorem t34639_ok : checkTreeNode 11 72 8 [4,0,1,0,0,6,3,0,5,2] [] [] t34639 = true := by
  dsimp only [t34639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65621_ok,t65622_ok,t65623_ok,t65624_ok,t65625_ok]
  decide +kernel
def t34638 : CertTree := (.branch false t65616 [(1,t65617),(3,t65618),(5,t65619),(7,t65620)])
theorem t34638_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,3,0,5,2] [] [] t34638 = true := by
  dsimp only [t34638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65616_ok,t65617_ok,t65618_ok,t65619_ok,t65620_ok]
  decide +kernel
def t34637 : CertTree := (.advance 5 7 t65615)
theorem t34637_ok : checkTreeNode 11 72 8 [4,0,1,0,6,5,3,0,7,2] [] [] t34637 = true := by
  dsimp only [t34637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65615_ok]
  decide +kernel
def t34636 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34636_ok : checkTreeNode 11 72 8 [4,0,1,0,6,5,3,7,0,2] [] [] t34636 = true := by
  decide +kernel
def t34635 : CertTree := (.conflictDup 2 4 5 7)
theorem t34635_ok : checkTreeNode 11 72 8 [4,0,1,7,6,5,3,0,0,2] [] [] t34635 = true := by
  decide +kernel
def t34634 : CertTree := (.conflictDup 1 3 5 7)
theorem t34634_ok : checkTreeNode 11 72 8 [4,7,1,0,6,5,3,0,0,2] [] [] t34634 = true := by
  decide +kernel
def t34633 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34633_ok : checkTreeNode 11 72 8 [4,0,1,0,6,5,3,0,0,2] [7] [] t34633 = true := by
  decide +kernel
def t34632 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34632_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,3,7,6,2] [] [] t34632 = true := by
  decide +kernel
def t34631 : CertTree := (.advance 8 10 t65614)
theorem t34631_ok : checkTreeNode 11 72 8 [4,0,1,0,5,7,3,0,6,2] [] [] t34631 = true := by
  dsimp only [t34631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65614_ok]
  decide +kernel
def t34630 : CertTree := (.conflictDup 2 4 8 10)
theorem t34630_ok : checkTreeNode 11 72 8 [4,0,1,7,5,0,3,0,6,2] [] [] t34630 = true := by
  decide +kernel
def t34629 : CertTree := (.conflictDup 1 3 8 10)
theorem t34629_ok : checkTreeNode 11 72 8 [4,7,1,0,5,0,3,0,6,2] [] [] t34629 = true := by
  decide +kernel
def t34628 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34628_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,3,0,6,2] [7] [] t34628 = true := by
  decide +kernel
def t34627 : CertTree := (.conflictDup 5 7 8 10)
theorem t34627_ok : checkTreeNode 11 72 8 [4,0,1,0,5,6,3,0,7,2] [] [] t34627 = true := by
  decide +kernel
def t34626 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34626_ok : checkTreeNode 11 72 8 [4,0,1,0,5,6,3,7,0,2] [] [] t34626 = true := by
  decide +kernel
def t34625 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t34625_ok : checkTreeNode 11 72 8 [4,0,1,7,5,6,3,0,0,2] [] [] t34625 = true := by
  decide +kernel
def t34624 : CertTree := (.conflictDup 0 2 4 6)
theorem t34624_ok : checkTreeNode 11 72 8 [4,7,1,0,5,6,3,0,0,2] [] [] t34624 = true := by
  decide +kernel
def t34623 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34623_ok : checkTreeNode 11 72 8 [4,0,1,0,5,6,3,0,0,2] [7] [] t34623 = true := by
  decide +kernel
def t34622 : CertTree := (.branch false t65609 [(3,t65610),(5,t65611),(7,t65612),(8,t65613)])
theorem t34622_ok : checkTreeNode 11 72 8 [4,6,1,0,5,0,3,0,0,2] [] [] t34622 = true := by
  dsimp only [t34622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65609_ok,t65610_ok,t65611_ok,t65612_ok,t65613_ok]
  decide +kernel
def t34621 : CertTree := (.branch false t65604 [(1,t65605),(4,t65606),(5,t65607),(7,t65608)])
theorem t34621_ok : checkTreeNode 11 72 8 [4,0,1,5,0,0,3,0,7,2] [] [] t34621 = true := by
  dsimp only [t34621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65604_ok,t65605_ok,t65606_ok,t65607_ok,t65608_ok]
  decide +kernel
def t34620 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t34620_ok : checkTreeNode 11 72 8 [4,0,1,5,0,0,3,7,0,2] [] [] t34620 = true := by
  decide +kernel
def t34619 : CertTree := (.branch false t65599 [(1,t65600),(4,t65601),(7,t65602),(8,t65603)])
theorem t34619_ok : checkTreeNode 11 72 8 [4,0,1,5,0,7,3,0,0,2] [] [] t34619 = true := by
  dsimp only [t34619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65599_ok,t65600_ok,t65601_ok,t65602_ok,t65603_ok]
  decide +kernel
def t34618 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t34618_ok : checkTreeNode 11 72 8 [4,0,1,5,7,0,3,0,0,2] [] [] t34618 = true := by
  decide +kernel
def t34617 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t34617_ok : checkTreeNode 11 72 8 [4,7,1,5,0,0,3,0,0,2] [] [] t34617 = true := by
  decide +kernel
def t34616 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t34616_ok : checkTreeNode 11 72 8 [4,0,1,5,0,0,3,0,0,2] [7] [] t34616 = true := by
  decide +kernel
def t34615 : CertTree := (.conflictDup 0 2 8 10)
theorem t34615_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,3,0,7,2] [] [] t34615 = true := by
  decide +kernel
def t34614 : CertTree := (.conflictDup 0 3 6 8)
theorem t34614_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,3,7,0,2] [] [] t34614 = true := by
  decide +kernel
def t34613 : CertTree := (.conflictDup 0 3 5 7)
theorem t34613_ok : checkTreeNode 11 72 8 [4,5,1,0,0,7,3,0,0,2] [] [] t34613 = true := by
  decide +kernel
def t34612 : CertTree := (.branch false t65594 [(3,t65595),(5,t65596),(7,t65597),(8,t65598)])
theorem t34612_ok : checkTreeNode 11 72 8 [4,5,1,0,7,0,3,0,0,2] [] [] t34612 = true := by
  dsimp only [t34612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65594_ok,t65595_ok,t65596_ok,t65597_ok,t65598_ok]
  decide +kernel
def t34611 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t34611_ok : checkTreeNode 11 72 8 [4,5,1,7,0,0,3,0,0,2] [] [] t34611 = true := by
  decide +kernel
def t34610 : CertTree := (.dual 30 [(1,p 0x1554a41caa278c41852082902),(2,p 0x1554a41c89e68a41842082102),(2,p 0x54a42079a2908),(1,p 0xa4a46962108)] [])
theorem t34610_ok : checkTreeNode 11 72 8 [4,5,1,0,0,0,3,0,0,2] [7] [] t34610 = true := by
  decide +kernel
def t15413 : CertTree := (.branch false t34652 [(0,t34653),(3,t34654),(4,t34655),(5,t34656),(7,t34657)])
theorem t15413_ok : checkTreeNode 11 72 7 [0,4,1,0,0,0,3,0,6,2] [] [] t15413 = true := by
  dsimp only [t15413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34652_ok,t34653_ok,t34654_ok,t34655_ok,t34656_ok,t34657_ok]
  decide +kernel
def t15412 : CertTree := (.dual 7 [(1,p 0x15292814939344b14830a4109)] [])
theorem t15412_ok : checkTreeNode 11 72 7 [0,4,1,0,0,0,3,6,0,2] [] [] t15412 = true := by
  decide +kernel
def t15411 : CertTree := (.dual 10000 [(263,p 0x1554a41c520c44f1c830e410b),(526,p 0x1554841c420c3c91083084107),(2369,p 0x55121071a4884187)] [])
theorem t15411_ok : checkTreeNode 11 72 7 [0,4,1,0,0,6,3,0,0,2] [] [] t15411 = true := by
  decide +kernel
def t15410 : CertTree := (.branch false t34646 [(0,t34647),(3,t34648),(5,t34649),(7,t34650),(8,t34651)])
theorem t15410_ok : checkTreeNode 11 72 7 [0,4,1,0,6,0,3,0,0,2] [] [] t15410 = true := by
  dsimp only [t15410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34646_ok,t34647_ok,t34648_ok,t34649_ok,t34650_ok,t34651_ok]
  decide +kernel
def t15409 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a30a510b),(2,p 0xaaa520e44f18a40a5189),(2,p 0x1529081e68a5207),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t15409_ok : checkTreeNode 11 72 7 [0,4,1,6,0,0,3,0,0,2] [] [] t15409 = true := by
  decide +kernel
def t15408 : CertTree := (.branch false t34640 [(3,t34641),(4,t34642),(5,t34643),(7,t34644),(8,t34645)])
theorem t15408_ok : checkTreeNode 11 72 7 [6,4,1,0,0,0,3,0,0,2] [] [] t15408 = true := by
  dsimp only [t15408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34640_ok,t34641_ok,t34642_ok,t34643_ok,t34644_ok,t34645_ok]
  decide +kernel
def t15407 : CertTree := (.dual 30 [(1,p 0x2aa94839544f18830a410b),(2,p 0x2aa9483913cd1483084109),(2,p 0x1529081e68a4207),(1,p 0x29291a5884205),(9,p 0x3)] [])
theorem t15407_ok : checkTreeNode 11 72 7 [0,4,1,0,0,0,3,0,0,2] [6] [] t15407 = true := by
  decide +kernel
def t15406 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t15406_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,3,6,5,2] [] [] t15406 = true := by
  decide +kernel
def t15405 : CertTree := (.advance 8 10 t34639)
theorem t15405_ok : checkTreeNode 11 72 7 [4,0,1,0,0,6,3,0,5,2] [] [] t15405 = true := by
  dsimp only [t15405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34639_ok]
  decide +kernel
def t15404 : CertTree := (.advance 8 10 t34638)
theorem t15404_ok : checkTreeNode 11 72 7 [4,0,1,0,6,0,3,0,5,2] [] [] t15404 = true := by
  dsimp only [t15404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34638_ok]
  decide +kernel
def t15403 : CertTree := (.conflictDup 2 4 8 10)
theorem t15403_ok : checkTreeNode 11 72 7 [4,0,1,6,0,0,3,0,5,2] [] [] t15403 = true := by
  decide +kernel
def t15402 : CertTree := (.conflictDup 1 3 8 10)
theorem t15402_ok : checkTreeNode 11 72 7 [4,6,1,0,0,0,3,0,5,2] [] [] t15402 = true := by
  decide +kernel
def t15401 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t15401_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,3,0,5,2] [6] [] t15401 = true := by
  decide +kernel
def t15400 : CertTree := (.conflictDup 5 7 8 10)
theorem t15400_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,3,0,6,2] [] [] t15400 = true := by
  decide +kernel
def t15399 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c44d1883122082)] [])
theorem t15399_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,3,6,0,2] [] [] t15399 = true := by
  decide +kernel
def t15398 : CertTree := (.branch false t34633 [(1,t34634),(3,t34635),(7,t34636),(8,t34637)])
theorem t15398_ok : checkTreeNode 11 72 7 [4,0,1,0,6,5,3,0,0,2] [] [] t15398 = true := by
  dsimp only [t15398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34633_ok,t34634_ok,t34635_ok,t34636_ok,t34637_ok]
  decide +kernel
def t15397 : CertTree := (.dual 10004 [(385,p 0xaaa520e29061e39481ca3162882),(641,p 0xaaa520e29061e39481ca3122082),(769,p 0x1521080e1882),(256,p 0x4a52)] [])
theorem t15397_ok : checkTreeNode 11 72 7 [4,0,1,6,0,5,3,0,0,2] [] [] t15397 = true := by
  decide +kernel
def t15396 : CertTree := (.dual 2 [(1,p 0x1544841c6922106)] [])
theorem t15396_ok : checkTreeNode 11 72 7 [4,6,1,0,0,5,3,0,0,2] [] [] t15396 = true := by
  decide +kernel
def t15395 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t15395_ok : checkTreeNode 11 72 7 [4,0,1,0,0,5,3,0,0,2] [6] [] t15395 = true := by
  decide +kernel
def t15394 : CertTree := (.branch false t34628 [(1,t34629),(3,t34630),(5,t34631),(7,t34632)])
theorem t15394_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,3,0,6,2] [] [] t15394 = true := by
  dsimp only [t15394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34628_ok,t34629_ok,t34630_ok,t34631_ok,t34632_ok]
  decide +kernel
def t15393 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t15393_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,3,6,0,2] [] [] t15393 = true := by
  decide +kernel
def t15392 : CertTree := (.branch false t34623 [(1,t34624),(3,t34625),(7,t34626),(8,t34627)])
theorem t15392_ok : checkTreeNode 11 72 7 [4,0,1,0,5,6,3,0,0,2] [] [] t15392 = true := by
  dsimp only [t15392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34623_ok,t34624_ok,t34625_ok,t34626_ok,t34627_ok]
  decide +kernel
def t15391 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(1,p 0xaa2420e)] [])
theorem t15391_ok : checkTreeNode 11 72 7 [4,0,1,6,5,0,3,0,0,2] [] [] t15391 = true := by
  decide +kernel
def t15390 : CertTree := (.advance 1 3 t34622)
theorem t15390_ok : checkTreeNode 11 72 7 [4,6,1,0,5,0,3,0,0,2] [] [] t15390 = true := by
  dsimp only [t15390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34622_ok]
  decide +kernel
def t15389 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t15389_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,3,0,0,2] [6] [] t15389 = true := by
  decide +kernel
def t15388 : CertTree := (.branch false t34616 [(1,t34617),(4,t34618),(5,t34619),(7,t34620),(8,t34621)])
theorem t15388_ok : checkTreeNode 11 72 7 [4,0,1,5,0,0,3,0,0,2] [] [] t15388 = true := by
  dsimp only [t15388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34616_ok,t34617_ok,t34618_ok,t34619_ok,t34620_ok,t34621_ok]
  decide +kernel
def t15387 : CertTree := (.branch false t34610 [(3,t34611),(4,t34612),(5,t34613),(7,t34614),(8,t34615)])
theorem t15387_ok : checkTreeNode 11 72 7 [4,5,1,0,0,0,3,0,0,2] [] [] t15387 = true := by
  dsimp only [t15387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34610_ok,t34611_ok,t34612_ok,t34613_ok,t34614_ok,t34615_ok]
  decide +kernel
def t5259 : CertTree := (.branch false t15407 [(0,t15408),(3,t15409),(4,t15410),(5,t15411),(7,t15412),(8,t15413)])
theorem t5259_ok : checkTreeNode 11 72 6 [0,4,1,0,0,0,3,0,0,2] [] [] t5259 = true := by
  dsimp only [t5259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15407_ok,t15408_ok,t15409_ok,t15410_ok,t15411_ok,t15412_ok,t15413_ok]
  decide +kernel
def t5258 : CertTree := (.branch false t15401 [(1,t15402),(3,t15403),(4,t15404),(5,t15405),(7,t15406)])
theorem t5258_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,3,0,5,2] [] [] t5258 = true := by
  dsimp only [t5258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15401_ok,t15402_ok,t15403_ok,t15404_ok,t15405_ok,t15406_ok]
  decide +kernel
def t5257 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t5257_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,3,5,0,2] [] [] t5257 = true := by
  decide +kernel
def t5256 : CertTree := (.branch false t15395 [(1,t15396),(3,t15397),(4,t15398),(7,t15399),(8,t15400)])
theorem t5256_ok : checkTreeNode 11 72 6 [4,0,1,0,0,5,3,0,0,2] [] [] t5256 = true := by
  dsimp only [t5256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15395_ok,t15396_ok,t15397_ok,t15398_ok,t15399_ok,t15400_ok]
  decide +kernel
def t5255 : CertTree := (.branch false t15389 [(1,t15390),(3,t15391),(5,t15392),(7,t15393),(8,t15394)])
theorem t5255_ok : checkTreeNode 11 72 6 [4,0,1,0,5,0,3,0,0,2] [] [] t5255 = true := by
  dsimp only [t5255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15389_ok,t15390_ok,t15391_ok,t15392_ok,t15393_ok,t15394_ok]
  decide +kernel
def t5254 : CertTree := (.advance 2 4 t15388)
theorem t5254_ok : checkTreeNode 11 72 6 [4,0,1,5,0,0,3,0,0,2] [] [] t5254 = true := by
  dsimp only [t5254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15388_ok]
  decide +kernel
def t5253 : CertTree := (.advance 1 3 t15387)
theorem t5253_ok : checkTreeNode 11 72 6 [4,5,1,0,0,0,3,0,0,2] [] [] t5253 = true := by
  dsimp only [t5253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15387_ok]
  decide +kernel
def t5252 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t5252_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,3,0,0,2] [5] [] t5252 = true := by
  decide +kernel
def t1388 : CertTree := (.dual 9999 [(833,p 0x2aa9483933c629031462c9),(417,p 0x2aa9283913462903146249),(208,p 0x2aa90838f3452902946249),(209,p 0xa4a4318c1c3),(416,p 0x149483),(3542,p 0x3)] [])
theorem t1388_ok : checkTreeNode 11 72 5 [0,0,1,4,0,0,3,0,0,2] [] [] t1388 = true := by
  decide +kernel
def t1387 : CertTree := (.advance 1 3 t5259)
theorem t1387_ok : checkTreeNode 11 72 5 [0,4,1,0,0,0,3,0,0,2] [] [] t1387 = true := by
  dsimp only [t1387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5259_ok]
  decide +kernel
def t1386 : CertTree := (.branch false t5252 [(1,t5253),(3,t5254),(4,t5255),(5,t5256),(7,t5257),(8,t5258)])
theorem t1386_ok : checkTreeNode 11 72 5 [4,0,1,0,0,0,3,0,0,2] [] [] t1386 = true := by
  dsimp only [t1386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5252_ok,t5253_ok,t5254_ok,t5255_ok,t5256_ok,t5257_ok,t5258_ok]
  decide +kernel
end Pure11L72
