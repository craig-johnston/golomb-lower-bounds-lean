import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225582 : CertTree := (.conflictDup 1 3 6 8)
theorem t225582_ok : checkTreeNode 11 72 15 [4,8,14,6,1,10,9,13,2,3] [] [] t225582 = true := by
  decide +kernel
def t225581 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225581_ok : checkTreeNode 11 72 15 [4,8,0,6,1,10,9,13,2,3] [14] [] t225581 = true := by
  decide +kernel
def t225580 : CertTree := (.conflictDup 1 5 6 10)
theorem t225580_ok : checkTreeNode 11 72 15 [4,8,14,6,1,9,11,13,2,3] [] [] t225580 = true := by
  decide +kernel
def t225579 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225579_ok : checkTreeNode 11 72 15 [4,8,0,6,1,9,11,13,2,3] [14] [] t225579 = true := by
  decide +kernel
def t219849 : CertTree := (.conflictDup 4 6 7 10)
theorem t219849_ok : checkTreeNode 11 72 14 [4,8,0,6,1,13,10,9,2,3] [] [] t219849 = true := by
  decide +kernel
def t219848 : CertTree := (.conflictDup 1 3 6 9)
theorem t219848_ok : checkTreeNode 11 72 14 [4,8,13,6,1,0,10,9,2,3] [] [] t219848 = true := by
  decide +kernel
def t219847 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t219847_ok : checkTreeNode 11 72 14 [4,8,0,6,1,0,10,9,2,3] [13] [] t219847 = true := by
  decide +kernel
def t219846 : CertTree := (.branch false t225581 [(2,t225582)])
theorem t219846_ok : checkTreeNode 11 72 14 [4,8,0,6,1,10,9,13,2,3] [] [] t219846 = true := by
  dsimp only [t219846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225581_ok,t225582_ok]
  decide +kernel
def t219845 : CertTree := (.conflictDup 2 4 5 7)
theorem t219845_ok : checkTreeNode 11 72 14 [4,8,13,6,1,10,9,0,2,3] [] [] t219845 = true := by
  decide +kernel
def t219844 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219844_ok : checkTreeNode 11 72 14 [4,8,0,6,1,10,9,0,2,3] [13] [] t219844 = true := by
  decide +kernel
def t219843 : CertTree := (.branch false t225579 [(2,t225580)])
theorem t219843_ok : checkTreeNode 11 72 14 [4,8,0,6,1,9,11,13,2,3] [] [] t219843 = true := by
  dsimp only [t219843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225579_ok,t225580_ok]
  decide +kernel
def t219842 : CertTree := (.conflictDup 2 5 5 7)
theorem t219842_ok : checkTreeNode 11 72 14 [4,8,13,6,1,9,11,0,2,3] [] [] t219842 = true := by
  decide +kernel
def t219841 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219841_ok : checkTreeNode 11 72 14 [4,8,0,6,1,9,11,0,2,3] [13] [] t219841 = true := by
  decide +kernel
def t219840 : CertTree := (.conflictDup 2 5 7 10)
theorem t219840_ok : checkTreeNode 11 72 14 [4,8,11,6,1,9,0,13,2,3] [] [] t219840 = true := by
  decide +kernel
def t219839 : CertTree := (.conflictDup 0 3 4 7)
theorem t219839_ok : checkTreeNode 11 72 14 [4,8,11,6,1,9,13,0,2,3] [] [] t219839 = true := by
  decide +kernel
def t219838 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t219838_ok : checkTreeNode 11 72 14 [4,8,11,6,1,9,0,0,2,3] [13] [] t219838 = true := by
  decide +kernel
def t206864 : CertTree := (.conflictDup 4 6 7 10)
theorem t206864_ok : checkTreeNode 11 72 13 [4,11,0,6,1,12,9,8,2,3] [] [] t206864 = true := by
  decide +kernel
def t206863 : CertTree := (.conflictDup 2 5 6 9)
theorem t206863_ok : checkTreeNode 11 72 13 [4,11,12,6,1,0,9,8,2,3] [] [] t206863 = true := by
  decide +kernel
def t206862 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206862_ok : checkTreeNode 11 72 13 [4,11,0,6,1,0,9,8,2,3] [12] [] t206862 = true := by
  decide +kernel
def t206861 : CertTree := (.conflictDup 3 6 7 10)
theorem t206861_ok : checkTreeNode 11 72 13 [4,0,9,6,1,10,8,12,2,3] [] [] t206861 = true := by
  decide +kernel
def t206860 : CertTree := (.conflictDup 0 3 3 7)
theorem t206860_ok : checkTreeNode 11 72 13 [4,12,9,6,1,10,8,0,2,3] [] [] t206860 = true := by
  decide +kernel
def t206859 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t206859_ok : checkTreeNode 11 72 13 [4,0,9,6,1,10,8,0,2,3] [12] [] t206859 = true := by
  decide +kernel
def t206858 : CertTree := (.conflictDup 3 6 7 10)
theorem t206858_ok : checkTreeNode 11 72 13 [4,9,0,6,1,10,8,12,2,3] [] [] t206858 = true := by
  decide +kernel
def t206857 : CertTree := (.conflictDup 2 4 5 7)
theorem t206857_ok : checkTreeNode 11 72 13 [4,9,12,6,1,10,8,0,2,3] [] [] t206857 = true := by
  decide +kernel
def t206856 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206856_ok : checkTreeNode 11 72 13 [4,9,0,6,1,10,8,0,2,3] [12] [] t206856 = true := by
  decide +kernel
def t206855 : CertTree := (.conflictDup 0 2 7 9)
theorem t206855_ok : checkTreeNode 11 72 13 [4,10,0,6,1,8,11,12,2,3] [] [] t206855 = true := by
  decide +kernel
def t206854 : CertTree := (.conflictDup 2 5 5 7)
theorem t206854_ok : checkTreeNode 11 72 13 [4,10,12,6,1,8,11,0,2,3] [] [] t206854 = true := by
  decide +kernel
def t206853 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t206853_ok : checkTreeNode 11 72 13 [4,10,0,6,1,8,11,0,2,3] [12] [] t206853 = true := by
  decide +kernel
def t206852 : CertTree := (.conflictDup 2 4 7 10)
theorem t206852_ok : checkTreeNode 11 72 13 [4,10,11,6,1,8,0,12,2,3] [] [] t206852 = true := by
  decide +kernel
def t206851 : CertTree := (.conflictDup 1 3 4 7)
theorem t206851_ok : checkTreeNode 11 72 13 [4,10,11,6,1,8,12,0,2,3] [] [] t206851 = true := by
  decide +kernel
def t206850 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t206850_ok : checkTreeNode 11 72 13 [4,10,11,6,1,8,0,0,2,3] [12] [] t206850 = true := by
  decide +kernel
def t206849 : CertTree := (.branch false t219847 [(2,t219848),(5,t219849)])
theorem t206849_ok : checkTreeNode 11 72 13 [4,8,0,6,1,0,10,9,2,3] [] [] t206849 = true := by
  dsimp only [t206849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219847_ok,t219848_ok,t219849_ok]
  decide +kernel
def t206848 : CertTree := (.branch false t219844 [(2,t219845),(7,t219846)])
theorem t206848_ok : checkTreeNode 11 72 13 [4,8,0,6,1,10,9,0,2,3] [] [] t206848 = true := by
  dsimp only [t206848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219844_ok,t219845_ok,t219846_ok]
  decide +kernel
def t206847 : CertTree := (.branch false t219841 [(2,t219842),(7,t219843)])
theorem t206847_ok : checkTreeNode 11 72 13 [4,8,0,6,1,9,11,0,2,3] [] [] t206847 = true := by
  dsimp only [t206847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219841_ok,t219842_ok,t219843_ok]
  decide +kernel
def t206846 : CertTree := (.branch false t219838 [(6,t219839),(7,t219840)])
theorem t206846_ok : checkTreeNode 11 72 13 [4,8,11,6,1,9,0,0,2,3] [] [] t206846 = true := by
  dsimp only [t206846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219838_ok,t219839_ok,t219840_ok]
  decide +kernel
def t206845 : CertTree := (.conflictDup 0 3 7 10)
theorem t206845_ok : checkTreeNode 11 72 13 [4,7,6,0,1,8,10,12,2,3] [] [] t206845 = true := by
  decide +kernel
def t206844 : CertTree := (.conflictDup 2 4 5 7)
theorem t206844_ok : checkTreeNode 11 72 13 [4,7,6,12,1,8,10,0,2,3] [] [] t206844 = true := by
  decide +kernel
def t206843 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t206843_ok : checkTreeNode 11 72 13 [4,7,6,0,1,8,10,0,2,3] [12] [] t206843 = true := by
  decide +kernel
def t182272 : CertTree := (.dual 16 [(1,p 0x6962882),(2,p 0x38e1082),(1,p 0x38a1082),(1,p 0x18c6)] [])
theorem t182272_ok : checkTreeNode 11 72 12 [4,0,0,6,1,11,9,8,2,3] [] [] t182272 = true := by
  decide +kernel
def t182271 : CertTree := (.conflictDup 2 4 6 8)
theorem t182271_ok : checkTreeNode 11 72 12 [4,0,11,6,1,0,9,8,2,3] [] [] t182271 = true := by
  decide +kernel
def t182270 : CertTree := (.branch false t206862 [(2,t206863),(5,t206864)])
theorem t182270_ok : checkTreeNode 11 72 12 [4,11,0,6,1,0,9,8,2,3] [] [] t182270 = true := by
  dsimp only [t182270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206862_ok,t206863_ok,t206864_ok]
  decide +kernel
def t182269 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t182269_ok : checkTreeNode 11 72 12 [4,0,0,6,1,0,9,8,2,3] [11] [] t182269 = true := by
  decide +kernel
def t182268 : CertTree := (.branch false t206859 [(1,t206860),(7,t206861)])
theorem t182268_ok : checkTreeNode 11 72 12 [4,0,9,6,1,10,8,0,2,3] [] [] t182268 = true := by
  dsimp only [t182268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206859_ok,t206860_ok,t206861_ok]
  decide +kernel
def t182267 : CertTree := (.conflictDup 2 5 7 10)
theorem t182267_ok : checkTreeNode 11 72 12 [4,10,9,6,1,0,8,11,2,3] [] [] t182267 = true := by
  decide +kernel
def t182266 : CertTree := (.conflictDup 1 3 5 7)
theorem t182266_ok : checkTreeNode 11 72 12 [4,10,9,6,1,11,8,0,2,3] [] [] t182266 = true := by
  decide +kernel
def t182265 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182265_ok : checkTreeNode 11 72 12 [4,10,9,6,1,0,8,0,2,3] [11] [] t182265 = true := by
  decide +kernel
def t182264 : CertTree := (.conflictDup 4 6 7 9)
theorem t182264_ok : checkTreeNode 11 72 12 [4,9,0,6,1,11,8,10,2,3] [] [] t182264 = true := by
  decide +kernel
def t182263 : CertTree := (.conflictDup 1 3 6 9)
theorem t182263_ok : checkTreeNode 11 72 12 [4,9,11,6,1,0,8,10,2,3] [] [] t182263 = true := by
  decide +kernel
def t182262 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182262_ok : checkTreeNode 11 72 12 [4,9,0,6,1,0,8,10,2,3] [11] [] t182262 = true := by
  decide +kernel
def t182261 : CertTree := (.branch false t206856 [(2,t206857),(7,t206858)])
theorem t182261_ok : checkTreeNode 11 72 12 [4,9,0,6,1,10,8,0,2,3] [] [] t182261 = true := by
  dsimp only [t182261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206856_ok,t206857_ok,t206858_ok]
  decide +kernel
def t182260 : CertTree := (.conflictDup 2 4 7 10)
theorem t182260_ok : checkTreeNode 11 72 12 [4,9,10,6,1,0,8,11,2,3] [] [] t182260 = true := by
  decide +kernel
def t182259 : CertTree := (.conflictDup 1 3 5 7)
theorem t182259_ok : checkTreeNode 11 72 12 [4,9,10,6,1,11,8,0,2,3] [] [] t182259 = true := by
  decide +kernel
def t182258 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182258_ok : checkTreeNode 11 72 12 [4,9,10,6,1,0,8,0,2,3] [11] [] t182258 = true := by
  decide +kernel
def t182257 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t182257_ok : checkTreeNode 11 72 12 [4,10,0,6,1,8,0,11,2,3] [] [] t182257 = true := by
  decide +kernel
def t182256 : CertTree := (.branch false t206853 [(2,t206854),(7,t206855)])
theorem t182256_ok : checkTreeNode 11 72 12 [4,10,0,6,1,8,11,0,2,3] [] [] t182256 = true := by
  dsimp only [t182256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206853_ok,t206854_ok,t206855_ok]
  decide +kernel
def t182255 : CertTree := (.branch false t206850 [(6,t206851),(7,t206852)])
theorem t182255_ok : checkTreeNode 11 72 12 [4,10,11,6,1,8,0,0,2,3] [] [] t182255 = true := by
  dsimp only [t182255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206850_ok,t206851_ok,t206852_ok]
  decide +kernel
def t182254 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t182254_ok : checkTreeNode 11 72 12 [4,10,0,6,1,8,0,0,2,3] [11] [] t182254 = true := by
  decide +kernel
def t182253 : CertTree := (.advance 0 2 t206849)
theorem t182253_ok : checkTreeNode 11 72 12 [4,8,0,6,1,0,10,9,2,3] [] [] t182253 = true := by
  dsimp only [t182253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206849_ok]
  decide +kernel
def t182252 : CertTree := (.advance 0 2 t206848)
theorem t182252_ok : checkTreeNode 11 72 12 [4,8,0,6,1,10,9,0,2,3] [] [] t182252 = true := by
  dsimp only [t182252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206848_ok]
  decide +kernel
def t182251 : CertTree := (.conflictDup 2 4 7 10)
theorem t182251_ok : checkTreeNode 11 72 12 [4,8,10,6,1,0,9,11,2,3] [] [] t182251 = true := by
  decide +kernel
def t182250 : CertTree := (.conflictDup 0 2 4 6)
theorem t182250_ok : checkTreeNode 11 72 12 [4,8,10,6,1,11,9,0,2,3] [] [] t182250 = true := by
  decide +kernel
def t182249 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182249_ok : checkTreeNode 11 72 12 [4,8,10,6,1,0,9,0,2,3] [11] [] t182249 = true := by
  decide +kernel
def t182248 : CertTree := (.conflictDup 3 6 7 10)
theorem t182248_ok : checkTreeNode 11 72 12 [4,8,0,6,1,9,0,11,2,3] [] [] t182248 = true := by
  decide +kernel
def t182247 : CertTree := (.advance 0 2 t206847)
theorem t182247_ok : checkTreeNode 11 72 12 [4,8,0,6,1,9,11,0,2,3] [] [] t182247 = true := by
  dsimp only [t182247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206847_ok]
  decide +kernel
def t182246 : CertTree := (.advance 0 2 t206846)
theorem t182246_ok : checkTreeNode 11 72 12 [4,8,11,6,1,9,0,0,2,3] [] [] t182246 = true := by
  dsimp only [t182246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206846_ok]
  decide +kernel
def t182245 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t182245_ok : checkTreeNode 11 72 12 [4,8,0,6,1,9,0,0,2,3] [11] [] t182245 = true := by
  decide +kernel
def t182244 : CertTree := (.conflictDup 5 7 7 10)
theorem t182244_ok : checkTreeNode 11 72 12 [4,8,6,0,1,9,7,11,2,3] [] [] t182244 = true := by
  decide +kernel
def t182243 : CertTree := (.conflictDup 2 4 4 7)
theorem t182243_ok : checkTreeNode 11 72 12 [4,8,6,11,1,9,7,0,2,3] [] [] t182243 = true := by
  decide +kernel
def t182242 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182242_ok : checkTreeNode 11 72 12 [4,8,6,0,1,9,7,0,2,3] [11] [] t182242 = true := by
  decide +kernel
def t182241 : CertTree := (.conflictDup 0 2 7 9)
theorem t182241_ok : checkTreeNode 11 72 12 [4,9,6,0,1,7,10,11,2,3] [] [] t182241 = true := by
  decide +kernel
def t182240 : CertTree := (.conflictDup 2 4 5 7)
theorem t182240_ok : checkTreeNode 11 72 12 [4,9,6,11,1,7,10,0,2,3] [] [] t182240 = true := by
  decide +kernel
def t182239 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182239_ok : checkTreeNode 11 72 12 [4,9,6,0,1,7,10,0,2,3] [11] [] t182239 = true := by
  decide +kernel
def t182238 : CertTree := (.conflictDup 4 6 7 9)
theorem t182238_ok : checkTreeNode 11 72 12 [4,0,6,7,1,11,9,10,2,3] [] [] t182238 = true := by
  decide +kernel
def t182237 : CertTree := (.conflictDup 0 2 7 10)
theorem t182237_ok : checkTreeNode 11 72 12 [4,11,6,7,1,0,9,10,2,3] [] [] t182237 = true := by
  decide +kernel
def t182236 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t182236_ok : checkTreeNode 11 72 12 [4,0,6,7,1,0,9,10,2,3] [11] [] t182236 = true := by
  decide +kernel
def t182235 : CertTree := (.branch false t206843 [(3,t206844),(7,t206845)])
theorem t182235_ok : checkTreeNode 11 72 12 [4,7,6,0,1,8,10,0,2,3] [] [] t182235 = true := by
  dsimp only [t182235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206843_ok,t206844_ok,t206845_ok]
  decide +kernel
def t149135 : CertTree := (.branch false t182269 [(1,t182270),(2,t182271),(5,t182272)])
theorem t149135_ok : checkTreeNode 11 72 11 [4,0,0,6,1,0,9,8,2,3] [] [] t149135 = true := by
  dsimp only [t149135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182269_ok,t182270_ok,t182271_ok,t182272_ok]
  decide +kernel
def t149134 : CertTree := (.conflictDup 4 6 7 9)
theorem t149134_ok : checkTreeNode 11 72 11 [4,0,0,6,1,10,8,9,2,3] [] [] t149134 = true := by
  decide +kernel
def t149133 : CertTree := (.conflictDup 2 5 6 8)
theorem t149133_ok : checkTreeNode 11 72 11 [4,0,10,6,1,0,8,9,2,3] [] [] t149133 = true := by
  decide +kernel
def t149132 : CertTree := (.conflictDup 0 2 7 10)
theorem t149132_ok : checkTreeNode 11 72 11 [4,10,0,6,1,0,8,9,2,3] [] [] t149132 = true := by
  decide +kernel
def t149131 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t149131_ok : checkTreeNode 11 72 11 [4,0,0,6,1,0,8,9,2,3] [10] [] t149131 = true := by
  decide +kernel
def t149130 : CertTree := (.conflictDup 2 4 7 10)
theorem t149130_ok : checkTreeNode 11 72 11 [4,0,9,6,1,0,8,10,2,3] [] [] t149130 = true := by
  decide +kernel
def t149129 : CertTree := (.advance 4 6 t182268)
theorem t149129_ok : checkTreeNode 11 72 11 [4,0,9,6,1,10,8,0,2,3] [] [] t149129 = true := by
  dsimp only [t149129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182268_ok]
  decide +kernel
def t149128 : CertTree := (.branch false t182265 [(5,t182266),(7,t182267)])
theorem t149128_ok : checkTreeNode 11 72 11 [4,10,9,6,1,0,8,0,2,3] [] [] t149128 = true := by
  dsimp only [t149128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182265_ok,t182266_ok,t182267_ok]
  decide +kernel
def t149127 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149127_ok : checkTreeNode 11 72 11 [4,0,9,6,1,0,8,0,2,3] [10] [] t149127 = true := by
  decide +kernel
def t149126 : CertTree := (.branch false t182262 [(2,t182263),(5,t182264)])
theorem t149126_ok : checkTreeNode 11 72 11 [4,9,0,6,1,0,8,10,2,3] [] [] t149126 = true := by
  dsimp only [t149126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182262_ok,t182263_ok,t182264_ok]
  decide +kernel
def t149125 : CertTree := (.advance 4 6 t182261)
theorem t149125_ok : checkTreeNode 11 72 11 [4,9,0,6,1,10,8,0,2,3] [] [] t149125 = true := by
  dsimp only [t149125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182261_ok]
  decide +kernel
def t149124 : CertTree := (.branch false t182258 [(5,t182259),(7,t182260)])
theorem t149124_ok : checkTreeNode 11 72 11 [4,9,10,6,1,0,8,0,2,3] [] [] t149124 = true := by
  dsimp only [t149124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182258_ok,t182259_ok,t182260_ok]
  decide +kernel
def t149123 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t149123_ok : checkTreeNode 11 72 11 [4,9,0,6,1,0,8,0,2,3] [10] [] t149123 = true := by
  decide +kernel
def t149122 : CertTree := (.conflictDup 3 6 7 10)
theorem t149122_ok : checkTreeNode 11 72 11 [4,0,0,6,1,8,0,10,2,3] [] [] t149122 = true := by
  decide +kernel
def t149121 : CertTree := (.dual 9997 [(714,p 0x2a520e290614828941079a3082),(715,p 0xe1084)] [])
theorem t149121_ok : checkTreeNode 11 72 11 [4,0,0,6,1,8,10,0,2,3] [] [] t149121 = true := by
  decide +kernel
def t149120 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce50e1082)] [])
theorem t149120_ok : checkTreeNode 11 72 11 [4,0,10,6,1,8,0,0,2,3] [] [] t149120 = true := by
  decide +kernel
def t149119 : CertTree := (.branch false t182254 [(2,t182255),(6,t182256),(7,t182257)])
theorem t149119_ok : checkTreeNode 11 72 11 [4,10,0,6,1,8,0,0,2,3] [] [] t149119 = true := by
  dsimp only [t149119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182254_ok,t182255_ok,t182256_ok,t182257_ok]
  decide +kernel
def t149118 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t149118_ok : checkTreeNode 11 72 11 [4,0,0,6,1,8,0,0,2,3] [10] [] t149118 = true := by
  decide +kernel
def t149117 : CertTree := (.conflictDup 2 5 7 10)
theorem t149117_ok : checkTreeNode 11 72 11 [4,0,8,6,1,0,9,10,2,3] [] [] t149117 = true := by
  decide +kernel
def t149116 : CertTree := (.dual 10001 [(455,p 0xa94838a418520a21041a3082),(681,p 0x152907162882)] [])
theorem t149116_ok : checkTreeNode 11 72 11 [4,0,8,6,1,10,9,0,2,3] [] [] t149116 = true := by
  decide +kernel
def t149115 : CertTree := (.conflictDup 0 2 2 4)
theorem t149115_ok : checkTreeNode 11 72 11 [4,10,8,6,1,0,9,0,2,3] [] [] t149115 = true := by
  decide +kernel
def t149114 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149114_ok : checkTreeNode 11 72 11 [4,0,8,6,1,0,9,0,2,3] [10] [] t149114 = true := by
  decide +kernel
def t149113 : CertTree := (.advance 7 9 t182253)
theorem t149113_ok : checkTreeNode 11 72 11 [4,8,0,6,1,0,10,9,2,3] [] [] t149113 = true := by
  dsimp only [t149113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182253_ok]
  decide +kernel
def t149112 : CertTree := (.conflictDup 4 6 7 9)
theorem t149112_ok : checkTreeNode 11 72 11 [4,8,0,6,1,10,0,9,2,3] [] [] t149112 = true := by
  decide +kernel
def t149111 : CertTree := (.dual 10000 [(3333,p 0x79a318a),(3334,p 0x1e318c)] [])
theorem t149111_ok : checkTreeNode 11 72 11 [4,8,10,6,1,0,0,9,2,3] [] [] t149111 = true := by
  decide +kernel
def t149110 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t149110_ok : checkTreeNode 11 72 11 [4,8,0,6,1,0,0,9,2,3] [10] [] t149110 = true := by
  decide +kernel
def t149109 : CertTree := (.conflictDup 0 2 7 9)
theorem t149109_ok : checkTreeNode 11 72 11 [4,8,0,6,1,0,9,10,2,3] [] [] t149109 = true := by
  decide +kernel
def t149108 : CertTree := (.advance 4 6 t182252)
theorem t149108_ok : checkTreeNode 11 72 11 [4,8,0,6,1,10,9,0,2,3] [] [] t149108 = true := by
  dsimp only [t149108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182252_ok]
  decide +kernel
def t149107 : CertTree := (.branch false t182249 [(5,t182250),(7,t182251)])
theorem t149107_ok : checkTreeNode 11 72 11 [4,8,10,6,1,0,9,0,2,3] [] [] t149107 = true := by
  dsimp only [t149107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182249_ok,t182250_ok,t182251_ok]
  decide +kernel
def t149106 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t149106_ok : checkTreeNode 11 72 11 [4,8,0,6,1,0,9,0,2,3] [10] [] t149106 = true := by
  decide +kernel
def t149105 : CertTree := (.branch false t182245 [(2,t182246),(6,t182247),(7,t182248)])
theorem t149105_ok : checkTreeNode 11 72 11 [4,8,0,6,1,9,0,0,2,3] [] [] t149105 = true := by
  dsimp only [t149105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182245_ok,t182246_ok,t182247_ok,t182248_ok]
  decide +kernel
def t149104 : CertTree := (.conflictDup 5 7 7 10)
theorem t149104_ok : checkTreeNode 11 72 11 [4,0,6,0,1,8,7,10,2,3] [] [] t149104 = true := by
  decide +kernel
def t149103 : CertTree := (.conflictDup 2 4 4 7)
theorem t149103_ok : checkTreeNode 11 72 11 [4,0,6,10,1,8,7,0,2,3] [] [] t149103 = true := by
  decide +kernel
def t149102 : CertTree := (.conflictDup 1 3 4 7)
theorem t149102_ok : checkTreeNode 11 72 11 [4,10,6,0,1,8,7,0,2,3] [] [] t149102 = true := by
  decide +kernel
def t149101 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149101_ok : checkTreeNode 11 72 11 [4,0,6,0,1,8,7,0,2,3] [10] [] t149101 = true := by
  decide +kernel
def t149100 : CertTree := (.conflictDup 2 5 7 10)
theorem t149100_ok : checkTreeNode 11 72 11 [4,0,6,8,1,0,7,10,2,3] [] [] t149100 = true := by
  decide +kernel
def t149099 : CertTree := (.dual 16 [(1,p 0x54a41c520c2105162882),(1,p 0x152907162882)] [])
theorem t149099_ok : checkTreeNode 11 72 11 [4,0,6,8,1,10,7,0,2,3] [] [] t149099 = true := by
  decide +kernel
def t149098 : CertTree := (.conflictDup 0 2 2 4)
theorem t149098_ok : checkTreeNode 11 72 11 [4,10,6,8,1,0,7,0,2,3] [] [] t149098 = true := by
  decide +kernel
def t149097 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149097_ok : checkTreeNode 11 72 11 [4,0,6,8,1,0,7,0,2,3] [10] [] t149097 = true := by
  decide +kernel
def t149096 : CertTree := (.branch false t182242 [(3,t182243),(7,t182244)])
theorem t149096_ok : checkTreeNode 11 72 11 [4,8,6,0,1,9,7,0,2,3] [] [] t149096 = true := by
  dsimp only [t149096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182242_ok,t182243_ok,t182244_ok]
  decide +kernel
def t149095 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t149095_ok : checkTreeNode 11 72 11 [4,0,6,0,1,7,10,9,2,3] [] [] t149095 = true := by
  decide +kernel
def t149094 : CertTree := (.conflictDup 3 5 7 9)
theorem t149094_ok : checkTreeNode 11 72 11 [4,0,6,10,1,7,0,9,2,3] [] [] t149094 = true := by
  decide +kernel
def t149093 : CertTree := (.conflictDup 0 2 7 10)
theorem t149093_ok : checkTreeNode 11 72 11 [4,10,6,0,1,7,0,9,2,3] [] [] t149093 = true := by
  decide +kernel
def t149092 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149092_ok : checkTreeNode 11 72 11 [4,0,6,0,1,7,0,9,2,3] [10] [] t149092 = true := by
  decide +kernel
def t149091 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t149091_ok : checkTreeNode 11 72 11 [4,0,6,0,1,7,9,10,2,3] [] [] t149091 = true := by
  decide +kernel
def t149090 : CertTree := (.conflictDup 2 4 5 7)
theorem t149090_ok : checkTreeNode 11 72 11 [4,0,6,10,1,7,9,0,2,3] [] [] t149090 = true := by
  decide +kernel
def t149089 : CertTree := (.conflictDup 1 3 5 7)
theorem t149089_ok : checkTreeNode 11 72 11 [4,10,6,0,1,7,9,0,2,3] [] [] t149089 = true := by
  decide +kernel
def t149088 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149088_ok : checkTreeNode 11 72 11 [4,0,6,0,1,7,9,0,2,3] [10] [] t149088 = true := by
  decide +kernel
def t149087 : CertTree := (.conflictDup 1 3 7 10)
theorem t149087_ok : checkTreeNode 11 72 11 [4,9,6,0,1,7,0,10,2,3] [] [] t149087 = true := by
  decide +kernel
def t149086 : CertTree := (.branch false t182239 [(3,t182240),(7,t182241)])
theorem t149086_ok : checkTreeNode 11 72 11 [4,9,6,0,1,7,10,0,2,3] [] [] t149086 = true := by
  dsimp only [t149086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182239_ok,t182240_ok,t182241_ok]
  decide +kernel
def t149085 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t149085_ok : checkTreeNode 11 72 11 [4,9,6,10,1,7,0,0,2,3] [] [] t149085 = true := by
  decide +kernel
def t149084 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149084_ok : checkTreeNode 11 72 11 [4,9,6,0,1,7,0,0,2,3] [10] [] t149084 = true := by
  decide +kernel
def t149083 : CertTree := (.branch false t182236 [(1,t182237),(5,t182238)])
theorem t149083_ok : checkTreeNode 11 72 11 [4,0,6,7,1,0,9,10,2,3] [] [] t149083 = true := by
  dsimp only [t149083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182236_ok,t182237_ok,t182238_ok]
  decide +kernel
def t149082 : CertTree := (.dual 16 [(1,p 0x54a41c520c2105162882),(1,p 0x152907162882)] [])
theorem t149082_ok : checkTreeNode 11 72 11 [4,0,6,7,1,10,9,0,2,3] [] [] t149082 = true := by
  decide +kernel
def t149081 : CertTree := (.conflictDup 0 2 2 5)
theorem t149081_ok : checkTreeNode 11 72 11 [4,10,6,7,1,0,9,0,2,3] [] [] t149081 = true := by
  decide +kernel
def t149080 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149080_ok : checkTreeNode 11 72 11 [4,0,6,7,1,0,9,0,2,3] [10] [] t149080 = true := by
  decide +kernel
def t149079 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t149079_ok : checkTreeNode 11 72 11 [4,7,6,0,1,8,0,10,2,3] [] [] t149079 = true := by
  decide +kernel
def t149078 : CertTree := (.advance 0 2 t182235)
theorem t149078_ok : checkTreeNode 11 72 11 [4,7,6,0,1,8,10,0,2,3] [] [] t149078 = true := by
  dsimp only [t149078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182235_ok]
  decide +kernel
def t149077 : CertTree := (.conflictDup 0 2 3 5)
theorem t149077_ok : checkTreeNode 11 72 11 [4,7,6,10,1,8,0,0,2,3] [] [] t149077 = true := by
  decide +kernel
def t149076 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149076_ok : checkTreeNode 11 72 11 [4,7,6,0,1,8,0,0,2,3] [10] [] t149076 = true := by
  decide +kernel
def t109957 : CertTree := (.advance 7 9 t149135)
theorem t109957_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,9,8,2,3] [] [] t109957 = true := by
  dsimp only [t109957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149135_ok]
  decide +kernel
def t109956 : CertTree := (.conflictDup 4 6 7 9)
theorem t109956_ok : checkTreeNode 11 72 10 [4,0,0,6,1,9,0,8,2,3] [] [] t109956 = true := by
  decide +kernel
def t109955 : CertTree := (.dual 2 [(1,p 0x3cd18c50a1082)] [])
theorem t109955_ok : checkTreeNode 11 72 10 [4,0,9,6,1,0,0,8,2,3] [] [] t109955 = true := by
  decide +kernel
def t109954 : CertTree := (.conflictDup 0 2 7 10)
theorem t109954_ok : checkTreeNode 11 72 10 [4,9,0,6,1,0,0,8,2,3] [] [] t109954 = true := by
  decide +kernel
def t109953 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t109953_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,0,8,2,3] [9] [] t109953 = true := by
  decide +kernel
def t109952 : CertTree := (.branch false t149131 [(1,t149132),(2,t149133),(5,t149134)])
theorem t109952_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,8,9,2,3] [] [] t109952 = true := by
  dsimp only [t109952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149131_ok,t149132_ok,t149133_ok,t149134_ok]
  decide +kernel
def t109951 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t109951_ok : checkTreeNode 11 72 10 [4,0,0,6,1,9,8,0,2,3] [] [] t109951 = true := by
  decide +kernel
def t109950 : CertTree := (.branch false t149127 [(1,t149128),(5,t149129),(7,t149130)])
theorem t109950_ok : checkTreeNode 11 72 10 [4,0,9,6,1,0,8,0,2,3] [] [] t109950 = true := by
  dsimp only [t109950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149127_ok,t149128_ok,t149129_ok,t149130_ok]
  decide +kernel
def t109949 : CertTree := (.branch false t149123 [(2,t149124),(5,t149125),(7,t149126)])
theorem t109949_ok : checkTreeNode 11 72 10 [4,9,0,6,1,0,8,0,2,3] [] [] t109949 = true := by
  dsimp only [t109949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149123_ok,t149124_ok,t149125_ok,t149126_ok]
  decide +kernel
def t109948 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t109948_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,8,0,2,3] [9] [] t109948 = true := by
  decide +kernel
def t109947 : CertTree := (.branch false t149118 [(1,t149119),(2,t149120),(6,t149121),(7,t149122)])
theorem t109947_ok : checkTreeNode 11 72 10 [4,0,0,6,1,8,0,0,2,3] [] [] t109947 = true := by
  dsimp only [t109947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149118_ok,t149119_ok,t149120_ok,t149121_ok,t149122_ok]
  decide +kernel
def t109946 : CertTree := (.conflictDup 2 4 7 10)
theorem t109946_ok : checkTreeNode 11 72 10 [4,0,8,6,1,0,0,9,2,3] [] [] t109946 = true := by
  decide +kernel
def t109945 : CertTree := (.branch false t149114 [(1,t149115),(5,t149116),(7,t149117)])
theorem t109945_ok : checkTreeNode 11 72 10 [4,0,8,6,1,0,9,0,2,3] [] [] t109945 = true := by
  dsimp only [t109945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149114_ok,t149115_ok,t149116_ok,t149117_ok]
  decide +kernel
def t109944 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce50e1082)] [])
theorem t109944_ok : checkTreeNode 11 72 10 [4,0,8,6,1,9,0,0,2,3] [] [] t109944 = true := by
  decide +kernel
def t109943 : CertTree := (.dual 10002 [(952,p 0xaaa78e62873103186),(477,p 0x5553c73143188),(476,p 0x2a79a318a)] [])
theorem t109943_ok : checkTreeNode 11 72 10 [4,9,8,6,1,0,0,0,2,3] [] [] t109943 = true := by
  decide +kernel
def t109942 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t109942_ok : checkTreeNode 11 72 10 [4,0,8,6,1,0,0,0,2,3] [9] [] t109942 = true := by
  decide +kernel
def t109941 : CertTree := (.branch false t149110 [(2,t149111),(5,t149112),(6,t149113)])
theorem t109941_ok : checkTreeNode 11 72 10 [4,8,0,6,1,0,0,9,2,3] [] [] t109941 = true := by
  dsimp only [t109941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149110_ok,t149111_ok,t149112_ok,t149113_ok]
  decide +kernel
def t109940 : CertTree := (.branch false t149106 [(2,t149107),(5,t149108),(7,t149109)])
theorem t109940_ok : checkTreeNode 11 72 10 [4,8,0,6,1,0,9,0,2,3] [] [] t109940 = true := by
  dsimp only [t109940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149106_ok,t149107_ok,t149108_ok,t149109_ok]
  decide +kernel
def t109939 : CertTree := (.advance 4 6 t149105)
theorem t109939_ok : checkTreeNode 11 72 10 [4,8,0,6,1,9,0,0,2,3] [] [] t109939 = true := by
  dsimp only [t109939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149105_ok]
  decide +kernel
def t109938 : CertTree := (.dual 10002 [(952,p 0xaaa78e62873103186),(477,p 0x5553c73143188),(476,p 0x2a79a318a)] [])
theorem t109938_ok : checkTreeNode 11 72 10 [4,8,9,6,1,0,0,0,2,3] [] [] t109938 = true := by
  decide +kernel
def t109937 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109937_ok : checkTreeNode 11 72 10 [4,8,0,6,1,0,0,0,2,3] [9] [] t109937 = true := by
  decide +kernel
def t109936 : CertTree := (.branch false t149101 [(1,t149102),(3,t149103),(7,t149104)])
theorem t109936_ok : checkTreeNode 11 72 10 [4,0,6,0,1,8,7,0,2,3] [] [] t109936 = true := by
  dsimp only [t109936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149101_ok,t149102_ok,t149103_ok,t149104_ok]
  decide +kernel
def t109935 : CertTree := (.branch false t149097 [(1,t149098),(5,t149099),(7,t149100)])
theorem t109935_ok : checkTreeNode 11 72 10 [4,0,6,8,1,0,7,0,2,3] [] [] t109935 = true := by
  dsimp only [t109935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149097_ok,t149098_ok,t149099_ok,t149100_ok]
  decide +kernel
def t109934 : CertTree := (.conflictDup 1 3 7 10)
theorem t109934_ok : checkTreeNode 11 72 10 [4,8,6,0,1,0,7,9,2,3] [] [] t109934 = true := by
  decide +kernel
def t109933 : CertTree := (.advance 4 6 t149096)
theorem t109933_ok : checkTreeNode 11 72 10 [4,8,6,0,1,9,7,0,2,3] [] [] t109933 = true := by
  dsimp only [t109933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149096_ok]
  decide +kernel
def t109932 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t109932_ok : checkTreeNode 11 72 10 [4,8,6,9,1,0,7,0,2,3] [] [] t109932 = true := by
  decide +kernel
def t109931 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109931_ok : checkTreeNode 11 72 10 [4,8,6,0,1,0,7,0,2,3] [9] [] t109931 = true := by
  decide +kernel
def t109930 : CertTree := (.branch false t149092 [(1,t149093),(3,t149094),(6,t149095)])
theorem t109930_ok : checkTreeNode 11 72 10 [4,0,6,0,1,7,0,9,2,3] [] [] t109930 = true := by
  dsimp only [t109930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149092_ok,t149093_ok,t149094_ok,t149095_ok]
  decide +kernel
def t109929 : CertTree := (.branch false t149088 [(1,t149089),(3,t149090),(7,t149091)])
theorem t109929_ok : checkTreeNode 11 72 10 [4,0,6,0,1,7,9,0,2,3] [] [] t109929 = true := by
  dsimp only [t109929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149088_ok,t149089_ok,t149090_ok,t149091_ok]
  decide +kernel
def t109928 : CertTree := (.dual 10000 [(1429,p 0xaa239cc1ce50e1882),(1428,p 0xa9e39cc1ce50e1082)] [])
theorem t109928_ok : checkTreeNode 11 72 10 [4,0,6,9,1,7,0,0,2,3] [] [] t109928 = true := by
  decide +kernel
def t109927 : CertTree := (.branch false t149084 [(3,t149085),(6,t149086),(7,t149087)])
theorem t109927_ok : checkTreeNode 11 72 10 [4,9,6,0,1,7,0,0,2,3] [] [] t109927 = true := by
  dsimp only [t109927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149084_ok,t149085_ok,t149086_ok,t149087_ok]
  decide +kernel
def t109926 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109926_ok : checkTreeNode 11 72 10 [4,0,6,0,1,7,0,0,2,3] [9] [] t109926 = true := by
  decide +kernel
def t109925 : CertTree := (.conflictDup 2 5 7 10)
theorem t109925_ok : checkTreeNode 11 72 10 [4,0,6,7,1,0,0,9,2,3] [] [] t109925 = true := by
  decide +kernel
def t109924 : CertTree := (.branch false t149080 [(1,t149081),(5,t149082),(7,t149083)])
theorem t109924_ok : checkTreeNode 11 72 10 [4,0,6,7,1,0,9,0,2,3] [] [] t109924 = true := by
  dsimp only [t109924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149080_ok,t149081_ok,t149082_ok,t149083_ok]
  decide +kernel
def t109923 : CertTree := (.dual 10000 [(1429,p 0xaa239cc1ce50e1882),(1428,p 0xa9e39cc1ce50e1082)] [])
theorem t109923_ok : checkTreeNode 11 72 10 [4,0,6,7,1,9,0,0,2,3] [] [] t109923 = true := by
  decide +kernel
def t109922 : CertTree := (.conflictDup 0 2 2 4)
theorem t109922_ok : checkTreeNode 11 72 10 [4,9,6,7,1,0,0,0,2,3] [] [] t109922 = true := by
  decide +kernel
def t109921 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t109921_ok : checkTreeNode 11 72 10 [4,0,6,7,1,0,0,0,2,3] [9] [] t109921 = true := by
  decide +kernel
def t109920 : CertTree := (.conflictDup 0 2 7 9)
theorem t109920_ok : checkTreeNode 11 72 10 [4,7,6,0,1,0,8,9,2,3] [] [] t109920 = true := by
  decide +kernel
def t109919 : CertTree := (.conflictDup 0 3 5 7)
theorem t109919_ok : checkTreeNode 11 72 10 [4,7,6,0,1,9,8,0,2,3] [] [] t109919 = true := by
  decide +kernel
def t109918 : CertTree := (.dual 11 [(1,p 0x54a41c78e62863103186),(1,p 0x2a4a0e3c73143188)] [])
theorem t109918_ok : checkTreeNode 11 72 10 [4,7,6,9,1,0,8,0,2,3] [] [] t109918 = true := by
  decide +kernel
def t109917 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109917_ok : checkTreeNode 11 72 10 [4,7,6,0,1,0,8,0,2,3] [9] [] t109917 = true := by
  decide +kernel
def t109916 : CertTree := (.branch false t149076 [(3,t149077),(6,t149078),(7,t149079)])
theorem t109916_ok : checkTreeNode 11 72 10 [4,7,6,0,1,8,0,0,2,3] [] [] t109916 = true := by
  dsimp only [t109916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149076_ok,t149077_ok,t149078_ok,t149079_ok]
  decide +kernel
def t70332 : CertTree := (.branch false t109953 [(1,t109954),(2,t109955),(5,t109956),(6,t109957)])
theorem t70332_ok : checkTreeNode 11 72 9 [4,0,0,6,1,0,0,8,2,3] [] [] t70332 = true := by
  dsimp only [t70332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109953_ok,t109954_ok,t109955_ok,t109956_ok,t109957_ok]
  decide +kernel
def t70331 : CertTree := (.branch false t109948 [(1,t109949),(2,t109950),(5,t109951),(7,t109952)])
theorem t70331_ok : checkTreeNode 11 72 9 [4,0,0,6,1,0,8,0,2,3] [] [] t70331 = true := by
  dsimp only [t70331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109948_ok,t109949_ok,t109950_ok,t109951_ok,t109952_ok]
  decide +kernel
def t70330 : CertTree := (.advance 4 6 t109947)
theorem t70330_ok : checkTreeNode 11 72 9 [4,0,0,6,1,8,0,0,2,3] [] [] t70330 = true := by
  dsimp only [t70330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109947_ok]
  decide +kernel
def t70329 : CertTree := (.branch false t109942 [(1,t109943),(5,t109944),(6,t109945),(7,t109946)])
theorem t70329_ok : checkTreeNode 11 72 9 [4,0,8,6,1,0,0,0,2,3] [] [] t70329 = true := by
  dsimp only [t70329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109942_ok,t109943_ok,t109944_ok,t109945_ok,t109946_ok]
  decide +kernel
def t70328 : CertTree := (.branch false t109937 [(2,t109938),(5,t109939),(6,t109940),(7,t109941)])
theorem t70328_ok : checkTreeNode 11 72 9 [4,8,0,6,1,0,0,0,2,3] [] [] t70328 = true := by
  dsimp only [t70328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109937_ok,t109938_ok,t109939_ok,t109940_ok,t109941_ok]
  decide +kernel
def t70327 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t70327_ok : checkTreeNode 11 72 9 [4,0,0,6,1,0,0,0,2,3] [8] [] t70327 = true := by
  decide +kernel
def t70326 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70326_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,8,7,2,3] [] [] t70326 = true := by
  decide +kernel
def t70325 : CertTree := (.conflictDup 4 6 7 9)
theorem t70325_ok : checkTreeNode 11 72 9 [4,0,6,0,1,8,0,7,2,3] [] [] t70325 = true := by
  decide +kernel
def t70324 : CertTree := (.conflictDup 3 5 7 9)
theorem t70324_ok : checkTreeNode 11 72 9 [4,0,6,8,1,0,0,7,2,3] [] [] t70324 = true := by
  decide +kernel
def t70323 : CertTree := (.conflictDup 0 2 7 10)
theorem t70323_ok : checkTreeNode 11 72 9 [4,8,6,0,1,0,0,7,2,3] [] [] t70323 = true := by
  decide +kernel
def t70322 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70322_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,0,7,2,3] [8] [] t70322 = true := by
  decide +kernel
def t70321 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70321_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,7,8,2,3] [] [] t70321 = true := by
  decide +kernel
def t70320 : CertTree := (.advance 4 6 t109936)
theorem t70320_ok : checkTreeNode 11 72 9 [4,0,6,0,1,8,7,0,2,3] [] [] t70320 = true := by
  dsimp only [t70320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109936_ok]
  decide +kernel
def t70319 : CertTree := (.advance 3 5 t109935)
theorem t70319_ok : checkTreeNode 11 72 9 [4,0,6,8,1,0,7,0,2,3] [] [] t70319 = true := by
  dsimp only [t70319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109935_ok]
  decide +kernel
def t70318 : CertTree := (.branch false t109931 [(3,t109932),(5,t109933),(7,t109934)])
theorem t70318_ok : checkTreeNode 11 72 9 [4,8,6,0,1,0,7,0,2,3] [] [] t70318 = true := by
  dsimp only [t70318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109931_ok,t109932_ok,t109933_ok,t109934_ok]
  decide +kernel
def t70317 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70317_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,7,0,2,3] [8] [] t70317 = true := by
  decide +kernel
def t70316 : CertTree := (.branch false t109926 [(1,t109927),(3,t109928),(6,t109929),(7,t109930)])
theorem t70316_ok : checkTreeNode 11 72 9 [4,0,6,0,1,7,0,0,2,3] [] [] t70316 = true := by
  dsimp only [t70316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109926_ok,t109927_ok,t109928_ok,t109929_ok,t109930_ok]
  decide +kernel
def t70315 : CertTree := (.branch false t109921 [(1,t109922),(5,t109923),(6,t109924),(7,t109925)])
theorem t70315_ok : checkTreeNode 11 72 9 [4,0,6,7,1,0,0,0,2,3] [] [] t70315 = true := by
  dsimp only [t70315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109921_ok,t109922_ok,t109923_ok,t109924_ok,t109925_ok]
  decide +kernel
def t70314 : CertTree := (.conflictDup 1 3 7 10)
theorem t70314_ok : checkTreeNode 11 72 9 [4,7,6,0,1,0,0,8,2,3] [] [] t70314 = true := by
  decide +kernel
def t70313 : CertTree := (.branch false t109917 [(3,t109918),(5,t109919),(7,t109920)])
theorem t70313_ok : checkTreeNode 11 72 9 [4,7,6,0,1,0,8,0,2,3] [] [] t70313 = true := by
  dsimp only [t70313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109917_ok,t109918_ok,t109919_ok,t109920_ok]
  decide +kernel
def t70312 : CertTree := (.advance 4 6 t109916)
theorem t70312_ok : checkTreeNode 11 72 9 [4,7,6,0,1,8,0,0,2,3] [] [] t70312 = true := by
  dsimp only [t70312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109916_ok]
  decide +kernel
def t70311 : CertTree := (.dual 9999 [(1333,p 0xaaa78e62873103186),(667,p 0xa9e318c)] [])
theorem t70311_ok : checkTreeNode 11 72 9 [4,7,6,8,1,0,0,0,2,3] [] [] t70311 = true := by
  decide +kernel
def t70310 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70310_ok : checkTreeNode 11 72 9 [4,7,6,0,1,0,0,0,2,3] [8] [] t70310 = true := by
  decide +kernel
def t38532 : CertTree := (.branch false t70327 [(1,t70328),(2,t70329),(5,t70330),(6,t70331),(7,t70332)])
theorem t38532_ok : checkTreeNode 11 72 8 [4,0,0,6,1,0,0,0,2,3] [] [] t38532 = true := by
  dsimp only [t38532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70327_ok,t70328_ok,t70329_ok,t70330_ok,t70331_ok,t70332_ok]
  decide +kernel
def t38531 : CertTree := (.branch false t70322 [(1,t70323),(3,t70324),(5,t70325),(6,t70326)])
theorem t38531_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,0,7,2,3] [] [] t38531 = true := by
  dsimp only [t38531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70322_ok,t70323_ok,t70324_ok,t70325_ok,t70326_ok]
  decide +kernel
def t38530 : CertTree := (.branch false t70317 [(1,t70318),(3,t70319),(5,t70320),(7,t70321)])
theorem t38530_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,7,0,2,3] [] [] t38530 = true := by
  dsimp only [t38530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70317_ok,t70318_ok,t70319_ok,t70320_ok,t70321_ok]
  decide +kernel
def t38529 : CertTree := (.advance 4 6 t70316)
theorem t38529_ok : checkTreeNode 11 72 8 [4,0,6,0,1,7,0,0,2,3] [] [] t38529 = true := by
  dsimp only [t38529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70316_ok]
  decide +kernel
def t38528 : CertTree := (.advance 3 5 t70315)
theorem t38528_ok : checkTreeNode 11 72 8 [4,0,6,7,1,0,0,0,2,3] [] [] t38528 = true := by
  dsimp only [t38528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70315_ok]
  decide +kernel
def t38527 : CertTree := (.branch false t70310 [(3,t70311),(5,t70312),(6,t70313),(7,t70314)])
theorem t38527_ok : checkTreeNode 11 72 8 [4,7,6,0,1,0,0,0,2,3] [] [] t38527 = true := by
  dsimp only [t38527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70310_ok,t70311_ok,t70312_ok,t70313_ok,t70314_ok]
  decide +kernel
def t38526 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38526_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,0,0,2,3] [7] [] t38526 = true := by
  decide +kernel
def t18484 : CertTree := (.advance 3 5 t38532)
theorem t18484_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,0,0,2,3] [] [] t18484 = true := by
  dsimp only [t18484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38532_ok]
  decide +kernel
def t18483 : CertTree := (.branch false t38526 [(1,t38527),(3,t38528),(5,t38529),(6,t38530),(7,t38531)])
theorem t18483_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,0,0,2,3] [] [] t18483 = true := by
  dsimp only [t18483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38526_ok,t38527_ok,t38528_ok,t38529_ok,t38530_ok,t38531_ok]
  decide +kernel
end Pure11L72
