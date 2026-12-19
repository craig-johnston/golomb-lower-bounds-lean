import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210263 : CertTree := (.conflictDup 5 8 8 10)
theorem t210263_ok : checkTreeNode 12 85 17 [1,5,9,0,2,11,8,4,16,7,3] [] [] t210263 = true := by
  decide +kernel
def t210262 : CertTree := (.conflictDup 2 4 4 8)
theorem t210262_ok : checkTreeNode 12 85 17 [1,5,9,16,2,11,8,4,0,7,3] [] [] t210262 = true := by
  decide +kernel
def t210261 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210261_ok : checkTreeNode 12 85 17 [1,5,9,0,2,11,8,4,0,7,3] [16] [] t210261 = true := by
  decide +kernel
def t208434 : CertTree := (.branch false t210261 [(3,t210262),(8,t210263)])
theorem t208434_ok : checkTreeNode 12 85 16 [1,5,9,0,2,11,8,4,0,7,3] [] [] t208434 = true := by
  dsimp only [t208434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210261_ok,t210262_ok,t210263_ok]
  decide +kernel
def t208433 : CertTree := (.conflictDup 6 8 8 10)
theorem t208433_ok : checkTreeNode 12 85 16 [1,5,8,0,2,9,15,4,12,7,3] [] [] t208433 = true := by
  decide +kernel
def t208432 : CertTree := (.conflictDup 3 6 7 11)
theorem t208432_ok : checkTreeNode 12 85 16 [1,5,8,15,2,9,0,4,12,7,3] [] [] t208432 = true := by
  decide +kernel
def t208431 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208431_ok : checkTreeNode 12 85 16 [1,5,8,0,2,9,0,4,12,7,3] [15] [] t208431 = true := by
  decide +kernel
def t208430 : CertTree := (.conflictDup 5 8 8 11)
theorem t208430_ok : checkTreeNode 12 85 16 [1,5,8,0,2,9,12,4,15,7,3] [] [] t208430 = true := by
  decide +kernel
def t208429 : CertTree := (.conflictDup 2 5 5 8)
theorem t208429_ok : checkTreeNode 12 85 16 [1,5,8,15,2,9,12,4,0,7,3] [] [] t208429 = true := by
  decide +kernel
def t208428 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208428_ok : checkTreeNode 12 85 16 [1,5,8,0,2,9,12,4,0,7,3] [15] [] t208428 = true := by
  decide +kernel
def t202253 : CertTree := (.advance 0 3 t208434)
theorem t202253_ok : checkTreeNode 12 85 15 [1,5,9,0,2,11,8,4,0,7,3] [] [] t202253 = true := by
  dsimp only [t202253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208434_ok]
  decide +kernel
def t202252 : CertTree := (.branch false t208431 [(3,t208432),(6,t208433)])
theorem t202252_ok : checkTreeNode 12 85 15 [1,5,8,0,2,9,0,4,12,7,3] [] [] t202252 = true := by
  dsimp only [t202252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208431_ok,t208432_ok,t208433_ok]
  decide +kernel
def t202251 : CertTree := (.branch false t208428 [(3,t208429),(8,t208430)])
theorem t202251_ok : checkTreeNode 12 85 15 [1,5,8,0,2,9,12,4,0,7,3] [] [] t202251 = true := by
  dsimp only [t202251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208428_ok,t208429_ok,t208430_ok]
  decide +kernel
def t202250 : CertTree := (.conflictDup 5 7 8 11)
theorem t202250_ok : checkTreeNode 12 85 15 [1,5,11,0,2,7,14,4,8,10,3] [] [] t202250 = true := by
  decide +kernel
def t202249 : CertTree := (.conflictDup 2 4 7 11)
theorem t202249_ok : checkTreeNode 12 85 15 [1,5,11,14,2,7,0,4,8,10,3] [] [] t202249 = true := by
  decide +kernel
def t202248 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t202248_ok : checkTreeNode 12 85 15 [1,5,11,0,2,7,0,4,8,10,3] [14] [] t202248 = true := by
  decide +kernel
def t188240 : CertTree := (.conflictDup 4 8 8 11)
theorem t188240_ok : checkTreeNode 12 85 14 [1,5,0,0,2,9,8,4,13,7,3] [] [] t188240 = true := by
  decide +kernel
def t188239 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t188239_ok : checkTreeNode 12 85 14 [1,5,0,13,2,9,8,4,0,7,3] [] [] t188239 = true := by
  decide +kernel
def t188238 : CertTree := (.conflictDup 0 3 4 7)
theorem t188238_ok : checkTreeNode 12 85 14 [1,5,13,0,2,9,8,4,0,7,3] [] [] t188238 = true := by
  decide +kernel
def t188237 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t188237_ok : checkTreeNode 12 85 14 [1,5,0,0,2,9,8,4,0,7,3] [13] [] t188237 = true := by
  decide +kernel
def t188236 : CertTree := (.advance 1 3 t202253)
theorem t188236_ok : checkTreeNode 12 85 14 [1,5,9,0,2,11,8,4,0,7,3] [] [] t188236 = true := by
  dsimp only [t188236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202253_ok]
  decide +kernel
def t188235 : CertTree := (.advance 0 3 t202252)
theorem t188235_ok : checkTreeNode 12 85 14 [1,5,8,0,2,9,0,4,12,7,3] [] [] t188235 = true := by
  dsimp only [t188235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202252_ok]
  decide +kernel
def t188234 : CertTree := (.advance 0 3 t202251)
theorem t188234_ok : checkTreeNode 12 85 14 [1,5,8,0,2,9,12,4,0,7,3] [] [] t188234 = true := by
  dsimp only [t188234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202251_ok]
  decide +kernel
def t188233 : CertTree := (.conflictDup 4 7 7 11)
theorem t188233_ok : checkTreeNode 12 85 14 [1,5,0,0,2,8,13,4,7,9,3] [] [] t188233 = true := by
  decide +kernel
def t188232 : CertTree := (.conflictDup 3 6 7 11)
theorem t188232_ok : checkTreeNode 12 85 14 [1,5,0,13,2,8,0,4,7,9,3] [] [] t188232 = true := by
  decide +kernel
def t188231 : CertTree := (.conflictDup 0 3 8 11)
theorem t188231_ok : checkTreeNode 12 85 14 [1,5,13,0,2,8,0,4,7,9,3] [] [] t188231 = true := by
  decide +kernel
def t188230 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t188230_ok : checkTreeNode 12 85 14 [1,5,0,0,2,8,0,4,7,9,3] [13] [] t188230 = true := by
  decide +kernel
def t188229 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t188229_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,13,4,7,9,3] [] [] t188229 = true := by
  decide +kernel
def t188228 : CertTree := (.conflictDup 3 6 7 11)
theorem t188228_ok : checkTreeNode 12 85 14 [1,5,0,8,2,13,0,4,7,9,3] [] [] t188228 = true := by
  decide +kernel
def t188227 : CertTree := (.conflictDup 0 3 8 11)
theorem t188227_ok : checkTreeNode 12 85 14 [1,5,13,8,2,0,0,4,7,9,3] [] [] t188227 = true := by
  decide +kernel
def t188226 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t188226_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,0,4,7,9,3] [13] [] t188226 = true := by
  decide +kernel
def t188225 : CertTree := (.branch false t202248 [(3,t202249),(6,t202250)])
theorem t188225_ok : checkTreeNode 12 85 14 [1,5,11,0,2,7,0,4,8,10,3] [] [] t188225 = true := by
  dsimp only [t188225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202248_ok,t202249_ok,t202250_ok]
  decide +kernel
def t188224 : CertTree := (.conflictDup 4 7 8 11)
theorem t188224_ok : checkTreeNode 12 85 14 [1,5,10,0,2,7,13,4,8,11,3] [] [] t188224 = true := by
  decide +kernel
def t188223 : CertTree := (.conflictDup 3 6 8 11)
theorem t188223_ok : checkTreeNode 12 85 14 [1,5,10,13,2,7,0,4,8,11,3] [] [] t188223 = true := by
  decide +kernel
def t188222 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188222_ok : checkTreeNode 12 85 14 [1,5,10,0,2,7,0,4,8,11,3] [13] [] t188222 = true := by
  decide +kernel
def t161093 : CertTree := (.branch false t188237 [(2,t188238),(3,t188239),(8,t188240)])
theorem t161093_ok : checkTreeNode 12 85 13 [1,5,0,0,2,9,8,4,0,7,3] [] [] t161093 = true := by
  dsimp only [t161093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188237_ok,t188238_ok,t188239_ok,t188240_ok]
  decide +kernel
def t161092 : CertTree := (.advance 4 6 t188236)
theorem t161092_ok : checkTreeNode 12 85 13 [1,5,9,0,2,11,8,4,0,7,3] [] [] t161092 = true := by
  dsimp only [t161092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188236_ok]
  decide +kernel
def t161091 : CertTree := (.advance 1 3 t188235)
theorem t161091_ok : checkTreeNode 12 85 13 [1,5,8,0,2,9,0,4,12,7,3] [] [] t161091 = true := by
  dsimp only [t161091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188235_ok]
  decide +kernel
def t161090 : CertTree := (.advance 1 3 t188234)
theorem t161090_ok : checkTreeNode 12 85 13 [1,5,8,0,2,9,12,4,0,7,3] [] [] t161090 = true := by
  dsimp only [t161090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188234_ok]
  decide +kernel
def t161089 : CertTree := (.conflictDup 0 3 3 5)
theorem t161089_ok : checkTreeNode 12 85 13 [1,5,8,12,2,9,0,4,0,7,3] [] [] t161089 = true := by
  decide +kernel
def t161088 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161088_ok : checkTreeNode 12 85 13 [1,5,8,0,2,9,0,4,0,7,3] [12] [] t161088 = true := by
  decide +kernel
def t161087 : CertTree := (.branch false t188230 [(2,t188231),(3,t188232),(6,t188233)])
theorem t161087_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,0,4,7,9,3] [] [] t161087 = true := by
  dsimp only [t161087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188230_ok,t188231_ok,t188232_ok,t188233_ok]
  decide +kernel
def t161086 : CertTree := (.branch false t188226 [(2,t188227),(5,t188228),(6,t188229)])
theorem t161086_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,0,4,7,9,3] [] [] t161086 = true := by
  dsimp only [t161086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188226_ok,t188227_ok,t188228_ok,t188229_ok]
  decide +kernel
def t161085 : CertTree := (.conflictDup 4 7 8 11)
theorem t161085_ok : checkTreeNode 12 85 13 [1,5,0,0,2,7,12,4,10,8,3] [] [] t161085 = true := by
  decide +kernel
def t161084 : CertTree := (.conflictDup 3 6 8 11)
theorem t161084_ok : checkTreeNode 12 85 13 [1,5,0,12,2,7,0,4,10,8,3] [] [] t161084 = true := by
  decide +kernel
def t161083 : CertTree := (.conflictDup 0 3 8 10)
theorem t161083_ok : checkTreeNode 12 85 13 [1,5,12,0,2,7,0,4,10,8,3] [] [] t161083 = true := by
  decide +kernel
def t161082 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161082_ok : checkTreeNode 12 85 13 [1,5,0,0,2,7,0,4,10,8,3] [12] [] t161082 = true := by
  decide +kernel
def t161081 : CertTree := (.conflictDup 4 8 8 11)
theorem t161081_ok : checkTreeNode 12 85 13 [1,5,0,0,2,7,10,4,12,8,3] [] [] t161081 = true := by
  decide +kernel
def t161080 : CertTree := (.conflictDup 3 5 6 8)
theorem t161080_ok : checkTreeNode 12 85 13 [1,5,0,12,2,7,10,4,0,8,3] [] [] t161080 = true := by
  decide +kernel
def t161079 : CertTree := (.conflictDup 1 3 5 7)
theorem t161079_ok : checkTreeNode 12 85 13 [1,5,12,0,2,7,10,4,0,8,3] [] [] t161079 = true := by
  decide +kernel
def t161078 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161078_ok : checkTreeNode 12 85 13 [1,5,0,0,2,7,10,4,0,8,3] [12] [] t161078 = true := by
  decide +kernel
def t161077 : CertTree := (.conflictDup 0 3 7 9)
theorem t161077_ok : checkTreeNode 12 85 13 [1,5,10,0,2,7,0,4,12,8,3] [] [] t161077 = true := by
  decide +kernel
def t161076 : CertTree := (.conflictDup 0 3 6 8)
theorem t161076_ok : checkTreeNode 12 85 13 [1,5,10,0,2,7,12,4,0,8,3] [] [] t161076 = true := by
  decide +kernel
def t161075 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t161075_ok : checkTreeNode 12 85 13 [1,5,10,12,2,7,0,4,0,8,3] [] [] t161075 = true := by
  decide +kernel
def t161074 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161074_ok : checkTreeNode 12 85 13 [1,5,10,0,2,7,0,4,0,8,3] [12] [] t161074 = true := by
  decide +kernel
def t161073 : CertTree := (.advance 9 11 t188225)
theorem t161073_ok : checkTreeNode 12 85 13 [1,5,11,0,2,7,0,4,8,10,3] [] [] t161073 = true := by
  dsimp only [t161073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188225_ok]
  decide +kernel
def t161072 : CertTree := (.branch false t188222 [(3,t188223),(6,t188224)])
theorem t161072_ok : checkTreeNode 12 85 13 [1,5,10,0,2,7,0,4,8,11,3] [] [] t161072 = true := by
  dsimp only [t161072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188222_ok,t188223_ok,t188224_ok]
  decide +kernel
def t161071 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t161071_ok : checkTreeNode 12 85 13 [1,5,0,7,2,0,12,4,10,8,3] [] [] t161071 = true := by
  decide +kernel
def t161070 : CertTree := (.conflictDup 3 6 8 11)
theorem t161070_ok : checkTreeNode 12 85 13 [1,5,0,7,2,12,0,4,10,8,3] [] [] t161070 = true := by
  decide +kernel
def t161069 : CertTree := (.conflictDup 2 5 8 11)
theorem t161069_ok : checkTreeNode 12 85 13 [1,5,12,7,2,0,0,4,10,8,3] [] [] t161069 = true := by
  decide +kernel
def t161068 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t161068_ok : checkTreeNode 12 85 13 [1,5,0,7,2,0,0,4,10,8,3] [12] [] t161068 = true := by
  decide +kernel
def t122849 : CertTree := (.dual 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] [])
theorem t122849_ok : checkTreeNode 12 85 12 [1,7,5,0,2,0,10,4,11,6,3] [] [] t122849 = true := by
  decide +kernel
def t122848 : CertTree := (.conflictDup 0 3 4 6)
theorem t122848_ok : checkTreeNode 12 85 12 [1,7,5,0,2,11,10,4,0,6,3] [] [] t122848 = true := by
  decide +kernel
def t122847 : CertTree := (.conflictDup 0 3 3 5)
theorem t122847_ok : checkTreeNode 12 85 12 [1,7,5,11,2,0,10,4,0,6,3] [] [] t122847 = true := by
  decide +kernel
def t122846 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122846_ok : checkTreeNode 12 85 12 [1,7,5,0,2,0,10,4,0,6,3] [11] [] t122846 = true := by
  decide +kernel
def t122845 : CertTree := (.advance 6 8 t161093)
theorem t122845_ok : checkTreeNode 12 85 12 [1,5,0,0,2,9,8,4,0,7,3] [] [] t122845 = true := by
  dsimp only [t122845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161093_ok]
  decide +kernel
def t122844 : CertTree := (.conflictDup 0 3 7 9)
theorem t122844_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,8,4,11,7,3] [] [] t122844 = true := by
  decide +kernel
def t122843 : CertTree := (.advance 6 8 t161092)
theorem t122843_ok : checkTreeNode 12 85 12 [1,5,9,0,2,11,8,4,0,7,3] [] [] t122843 = true := by
  dsimp only [t122843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161092_ok]
  decide +kernel
def t122842 : CertTree := (.dual 33 [(1,p 0xb96940b49c89062873103186),(2,p 0x5cb4a05a4e4483143988),(1,p 0x5ca4a04a4e4483143988)] [])
theorem t122842_ok : checkTreeNode 12 85 12 [1,5,9,11,2,0,8,4,0,7,3] [] [] t122842 = true := by
  decide +kernel
def t122841 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122841_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,8,4,0,7,3] [11] [] t122841 = true := by
  decide +kernel
def t122840 : CertTree := (.branch false t161088 [(3,t161089),(6,t161090),(8,t161091)])
theorem t122840_ok : checkTreeNode 12 85 12 [1,5,8,0,2,9,0,4,0,7,3] [] [] t122840 = true := by
  dsimp only [t122840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161088_ok,t161089_ok,t161090_ok,t161091_ok]
  decide +kernel
def t122839 : CertTree := (.advance 9 11 t161087)
theorem t122839_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,0,4,7,9,3] [] [] t122839 = true := by
  dsimp only [t122839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161087_ok]
  decide +kernel
def t122838 : CertTree := (.advance 9 11 t161086)
theorem t122838_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,0,4,7,9,3] [] [] t122838 = true := by
  dsimp only [t122838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161086_ok]
  decide +kernel
def t122837 : CertTree := (.branch false t161082 [(2,t161083),(3,t161084),(6,t161085)])
theorem t122837_ok : checkTreeNode 12 85 12 [1,5,0,0,2,7,0,4,10,8,3] [] [] t122837 = true := by
  dsimp only [t122837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161082_ok,t161083_ok,t161084_ok,t161085_ok]
  decide +kernel
def t122836 : CertTree := (.branch false t161078 [(2,t161079),(3,t161080),(8,t161081)])
theorem t122836_ok : checkTreeNode 12 85 12 [1,5,0,0,2,7,10,4,0,8,3] [] [] t122836 = true := by
  dsimp only [t122836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161078_ok,t161079_ok,t161080_ok,t161081_ok]
  decide +kernel
def t122835 : CertTree := (.branch false t161074 [(3,t161075),(6,t161076),(8,t161077)])
theorem t122835_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,0,4,0,8,3] [] [] t122835 = true := by
  dsimp only [t122835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161074_ok,t161075_ok,t161076_ok,t161077_ok]
  decide +kernel
def t122834 : CertTree := (.conflictDup 5 7 8 10)
theorem t122834_ok : checkTreeNode 12 85 12 [1,5,0,0,2,7,11,4,8,10,3] [] [] t122834 = true := by
  decide +kernel
def t122833 : CertTree := (.conflictDup 3 5 9 11)
theorem t122833_ok : checkTreeNode 12 85 12 [1,5,0,11,2,7,0,4,8,10,3] [] [] t122833 = true := by
  decide +kernel
def t122832 : CertTree := (.advance 7 9 t161073)
theorem t122832_ok : checkTreeNode 12 85 12 [1,5,11,0,2,7,0,4,8,10,3] [] [] t122832 = true := by
  dsimp only [t122832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161073_ok]
  decide +kernel
def t122831 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122831_ok : checkTreeNode 12 85 12 [1,5,0,0,2,7,0,4,8,10,3] [11] [] t122831 = true := by
  decide +kernel
def t122830 : CertTree := (.advance 7 9 t161072)
theorem t122830_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,0,4,8,11,3] [] [] t122830 = true := by
  dsimp only [t122830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161072_ok]
  decide +kernel
def t122829 : CertTree := (.conflictDup 1 3 6 8)
theorem t122829_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,11,4,8,0,3] [] [] t122829 = true := by
  decide +kernel
def t122828 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t122828_ok : checkTreeNode 12 85 12 [1,5,10,11,2,7,0,4,8,0,3] [] [] t122828 = true := by
  decide +kernel
def t122827 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t122827_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,0,4,8,0,3] [11] [] t122827 = true := by
  decide +kernel
def t122826 : CertTree := (.branch false t161068 [(2,t161069),(5,t161070),(6,t161071)])
theorem t122826_ok : checkTreeNode 12 85 12 [1,5,0,7,2,0,0,4,10,8,3] [] [] t122826 = true := by
  dsimp only [t122826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161068_ok,t161069_ok,t161070_ok,t161071_ok]
  decide +kernel
def t85829 : CertTree := (.dual 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] [])
theorem t85829_ok : checkTreeNode 12 85 11 [1,7,5,0,2,0,0,4,10,6,3] [] [] t85829 = true := by
  decide +kernel
def t85828 : CertTree := (.branch false t122846 [(3,t122847),(5,t122848),(8,t122849)])
theorem t85828_ok : checkTreeNode 12 85 11 [1,7,5,0,2,0,10,4,0,6,3] [] [] t85828 = true := by
  dsimp only [t85828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122846_ok,t122847_ok,t122848_ok,t122849_ok]
  decide +kernel
def t85827 : CertTree := (.conflictDup 1 3 4 6)
theorem t85827_ok : checkTreeNode 12 85 11 [1,7,5,0,2,10,0,4,0,6,3] [] [] t85827 = true := by
  decide +kernel
def t85826 : CertTree := (.conflictDup 1 3 3 5)
theorem t85826_ok : checkTreeNode 12 85 11 [1,7,5,10,2,0,0,4,0,6,3] [] [] t85826 = true := by
  decide +kernel
def t85825 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85825_ok : checkTreeNode 12 85 11 [1,7,5,0,2,0,0,4,0,6,3] [10] [] t85825 = true := by
  decide +kernel
def t85824 : CertTree := (.advance 4 6 t122845)
theorem t85824_ok : checkTreeNode 12 85 11 [1,5,0,0,2,9,8,4,0,7,3] [] [] t85824 = true := by
  dsimp only [t85824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122845_ok]
  decide +kernel
def t85823 : CertTree := (.branch false t122841 [(3,t122842),(5,t122843),(8,t122844)])
theorem t85823_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,8,4,0,7,3] [] [] t85823 = true := by
  dsimp only [t85823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122841_ok,t122842_ok,t122843_ok,t122844_ok]
  decide +kernel
def t85822 : CertTree := (.advance 4 6 t122840)
theorem t85822_ok : checkTreeNode 12 85 11 [1,5,8,0,2,9,0,4,0,7,3] [] [] t85822 = true := by
  dsimp only [t85822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122840_ok]
  decide +kernel
def t85821 : CertTree := (.advance 7 9 t122839)
theorem t85821_ok : checkTreeNode 12 85 11 [1,5,0,0,2,8,0,4,7,9,3] [] [] t85821 = true := by
  dsimp only [t85821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122839_ok]
  decide +kernel
def t85820 : CertTree := (.advance 7 9 t122838)
theorem t85820_ok : checkTreeNode 12 85 11 [1,5,0,8,2,0,0,4,7,9,3] [] [] t85820 = true := by
  dsimp only [t85820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122838_ok]
  decide +kernel
def t85819 : CertTree := (.conflictDup 0 3 7 9)
theorem t85819_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,7,4,10,9,3] [] [] t85819 = true := by
  decide +kernel
def t85818 : CertTree := (.conflictDup 4 6 9 11)
theorem t85818_ok : checkTreeNode 12 85 11 [1,5,8,0,2,10,7,4,0,9,3] [] [] t85818 = true := by
  decide +kernel
def t85817 : CertTree := (.conflictDup 3 5 9 11)
theorem t85817_ok : checkTreeNode 12 85 11 [1,5,8,10,2,0,7,4,0,9,3] [] [] t85817 = true := by
  decide +kernel
def t85816 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t85816_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,7,4,0,9,3] [10] [] t85816 = true := by
  decide +kernel
def t85815 : CertTree := (.advance 9 11 t122837)
theorem t85815_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,0,4,10,8,3] [] [] t85815 = true := by
  dsimp only [t85815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122837_ok]
  decide +kernel
def t85814 : CertTree := (.advance 9 11 t122836)
theorem t85814_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,10,4,0,8,3] [] [] t85814 = true := by
  dsimp only [t85814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122836_ok]
  decide +kernel
def t85813 : CertTree := (.dual 9997 [(588,p 0x5cb4a0b92730939441c834618830c2),(294,p 0x5cb4a0990730839439c834518828c2),(1471,p 0x4a52)] [])
theorem t85813_ok : checkTreeNode 12 85 11 [1,5,0,10,2,7,0,4,0,8,3] [] [] t85813 = true := by
  decide +kernel
def t85812 : CertTree := (.advance 9 11 t122835)
theorem t85812_ok : checkTreeNode 12 85 11 [1,5,10,0,2,7,0,4,0,8,3] [] [] t85812 = true := by
  dsimp only [t85812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122835_ok]
  decide +kernel
def t85811 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85811_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,0,4,0,8,3] [10] [] t85811 = true := by
  decide +kernel
def t85810 : CertTree := (.branch false t122831 [(2,t122832),(3,t122833),(6,t122834)])
theorem t85810_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,0,4,8,10,3] [] [] t85810 = true := by
  dsimp only [t85810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122831_ok,t122832_ok,t122833_ok,t122834_ok]
  decide +kernel
def t85809 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t85809_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,10,4,8,0,3] [] [] t85809 = true := by
  decide +kernel
def t85808 : CertTree := (.conflictDup 3 5 7 9)
theorem t85808_ok : checkTreeNode 12 85 11 [1,5,0,10,2,7,0,4,8,0,3] [] [] t85808 = true := by
  decide +kernel
def t85807 : CertTree := (.branch false t122827 [(3,t122828),(6,t122829),(9,t122830)])
theorem t85807_ok : checkTreeNode 12 85 11 [1,5,10,0,2,7,0,4,8,0,3] [] [] t85807 = true := by
  dsimp only [t85807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122827_ok,t122828_ok,t122829_ok,t122830_ok]
  decide +kernel
def t85806 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t85806_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,0,4,8,0,3] [10] [] t85806 = true := by
  decide +kernel
def t85805 : CertTree := (.conflictDup 1 3 9 11)
theorem t85805_ok : checkTreeNode 12 85 11 [1,5,8,0,2,7,0,4,0,10,3] [] [] t85805 = true := by
  decide +kernel
def t85804 : CertTree := (.conflictDup 0 3 7 9)
theorem t85804_ok : checkTreeNode 12 85 11 [1,5,8,0,2,7,0,4,10,0,3] [] [] t85804 = true := by
  decide +kernel
def t85803 : CertTree := (.conflictDup 0 3 6 8)
theorem t85803_ok : checkTreeNode 12 85 11 [1,5,8,0,2,7,10,4,0,0,3] [] [] t85803 = true := by
  decide +kernel
def t85802 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t85802_ok : checkTreeNode 12 85 11 [1,5,8,10,2,7,0,4,0,0,3] [] [] t85802 = true := by
  decide +kernel
def t85801 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t85801_ok : checkTreeNode 12 85 11 [1,5,8,0,2,7,0,4,0,0,3] [10] [] t85801 = true := by
  decide +kernel
def t85800 : CertTree := (.advance 9 11 t122826)
theorem t85800_ok : checkTreeNode 12 85 11 [1,5,0,7,2,0,0,4,10,8,3] [] [] t85800 = true := by
  dsimp only [t85800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122826_ok]
  decide +kernel
def t85799 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e44831439882c518828c2),(555,p 0x5cb4a04a4e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t85799_ok : checkTreeNode 12 85 11 [1,5,0,7,2,0,10,4,0,8,3] [] [] t85799 = true := by
  decide +kernel
def t85798 : CertTree := (.dual 9997 [(588,p 0x5cb4a0b92730939441c834618830c2),(294,p 0x5cb4a0990730839439c834518828c2),(1471,p 0x4a52)] [])
theorem t85798_ok : checkTreeNode 12 85 11 [1,5,0,7,2,10,0,4,0,8,3] [] [] t85798 = true := by
  decide +kernel
def t85797 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t85797_ok : checkTreeNode 12 85 11 [1,5,10,7,2,0,0,4,0,8,3] [] [] t85797 = true := by
  decide +kernel
def t85796 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t85796_ok : checkTreeNode 12 85 11 [1,5,0,7,2,0,0,4,0,8,3] [10] [] t85796 = true := by
  decide +kernel
def t49971 : CertTree := (.branch false t85825 [(3,t85826),(5,t85827),(6,t85828),(8,t85829)])
theorem t49971_ok : checkTreeNode 12 85 10 [1,7,5,0,2,0,0,4,0,6,3] [] [] t49971 = true := by
  dsimp only [t49971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85825_ok,t85826_ok,t85827_ok,t85828_ok,t85829_ok]
  decide +kernel
def t49970 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t49970_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,4,9,7,3] [] [] t49970 = true := by
  decide +kernel
def t49969 : CertTree := (.advance 9 11 t85824)
theorem t49969_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,8,4,0,7,3] [] [] t49969 = true := by
  dsimp only [t49969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85824_ok]
  decide +kernel
def t49968 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t49968_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,8,4,0,7,3] [] [] t49968 = true := by
  decide +kernel
def t49967 : CertTree := (.advance 9 11 t85823)
theorem t49967_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,8,4,0,7,3] [] [] t49967 = true := by
  dsimp only [t49967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85823_ok]
  decide +kernel
def t49966 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49966_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,4,0,7,3] [9] [] t49966 = true := by
  decide +kernel
def t49965 : CertTree := (.conflictDup 1 3 7 9)
theorem t49965_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,4,9,7,3] [] [] t49965 = true := by
  decide +kernel
def t49964 : CertTree := (.conflictDup 1 3 6 8)
theorem t49964_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,9,4,0,7,3] [] [] t49964 = true := by
  decide +kernel
def t49963 : CertTree := (.advance 9 11 t85822)
theorem t49963_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,0,4,0,7,3] [] [] t49963 = true := by
  dsimp only [t49963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85822_ok]
  decide +kernel
def t49962 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t49962_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,0,4,0,7,3] [] [] t49962 = true := by
  decide +kernel
def t49961 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t49961_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,4,0,7,3] [9] [] t49961 = true := by
  decide +kernel
def t49960 : CertTree := (.advance 4 6 t85821)
theorem t49960_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,4,7,9,3] [] [] t49960 = true := by
  dsimp only [t49960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85821_ok]
  decide +kernel
def t49959 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t49959_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,9,4,7,0,3] [] [] t49959 = true := by
  decide +kernel
def t49958 : CertTree := (.conflictDup 3 5 7 9)
theorem t49958_ok : checkTreeNode 12 85 10 [1,5,0,9,2,8,0,4,7,0,3] [] [] t49958 = true := by
  decide +kernel
def t49957 : CertTree := (.dual 10 [(1,p 0xb96a48b520a92730939468c41852082902),(3,p 0x5294)] [])
theorem t49957_ok : checkTreeNode 12 85 10 [1,5,9,0,2,8,0,4,7,0,3] [] [] t49957 = true := by
  decide +kernel
def t49956 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t49956_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,4,7,0,3] [9] [] t49956 = true := by
  decide +kernel
def t49955 : CertTree := (.advance 3 5 t85820)
theorem t49955_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,4,7,9,3] [] [] t49955 = true := by
  dsimp only [t49955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85820_ok]
  decide +kernel
def t49954 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t49954_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,9,4,7,0,3] [] [] t49954 = true := by
  decide +kernel
def t49953 : CertTree := (.conflictDup 4 6 7 9)
theorem t49953_ok : checkTreeNode 12 85 10 [1,5,0,8,2,9,0,4,7,0,3] [] [] t49953 = true := by
  decide +kernel
def t49952 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t49952_ok : checkTreeNode 12 85 10 [1,5,9,8,2,0,0,4,7,0,3] [] [] t49952 = true := by
  decide +kernel
def t49951 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t49951_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,4,7,0,3] [9] [] t49951 = true := by
  decide +kernel
def t49950 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t49950_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,4,7,9,3] [] [] t49950 = true := by
  decide +kernel
def t49949 : CertTree := (.conflictDup 1 3 6 8)
theorem t49949_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,9,4,7,0,3] [] [] t49949 = true := by
  decide +kernel
def t49948 : CertTree := (.conflictDup 4 6 7 9)
theorem t49948_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,0,4,7,0,3] [] [] t49948 = true := by
  decide +kernel
def t49947 : CertTree := (.conflictDup 3 5 7 9)
theorem t49947_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,0,4,7,0,3] [] [] t49947 = true := by
  decide +kernel
def t49946 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t49946_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,4,7,0,3] [9] [] t49946 = true := by
  decide +kernel
def t49945 : CertTree := (.branch false t85816 [(3,t85817),(5,t85818),(8,t85819)])
theorem t49945_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,7,4,0,9,3] [] [] t49945 = true := by
  dsimp only [t49945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85816_ok,t85817_ok,t85818_ok,t85819_ok]
  decide +kernel
def t49944 : CertTree := (.conflictDup 1 3 7 9)
theorem t49944_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,7,4,9,0,3] [] [] t49944 = true := by
  decide +kernel
def t49943 : CertTree := (.conflictDup 4 6 6 8)
theorem t49943_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,7,4,0,0,3] [] [] t49943 = true := by
  decide +kernel
def t49942 : CertTree := (.conflictDup 3 5 6 8)
theorem t49942_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,7,4,0,0,3] [] [] t49942 = true := by
  decide +kernel
def t49941 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t49941_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,7,4,0,0,3] [9] [] t49941 = true := by
  decide +kernel
def t49940 : CertTree := (.branch false t85811 [(2,t85812),(3,t85813),(6,t85814),(8,t85815)])
theorem t49940_ok : checkTreeNode 12 85 10 [1,5,0,0,2,7,0,4,0,8,3] [] [] t49940 = true := by
  dsimp only [t49940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85811_ok,t85812_ok,t85813_ok,t85814_ok,t85815_ok]
  decide +kernel
def t49939 : CertTree := (.branch false t85806 [(2,t85807),(3,t85808),(6,t85809),(9,t85810)])
theorem t49939_ok : checkTreeNode 12 85 10 [1,5,0,0,2,7,0,4,8,0,3] [] [] t49939 = true := by
  dsimp only [t49939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85806_ok,t85807_ok,t85808_ok,t85809_ok,t85810_ok]
  decide +kernel
def t49938 : CertTree := (.branch false t85801 [(3,t85802),(6,t85803),(8,t85804),(9,t85805)])
theorem t49938_ok : checkTreeNode 12 85 10 [1,5,8,0,2,7,0,4,0,0,3] [] [] t49938 = true := by
  dsimp only [t49938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85801_ok,t85802_ok,t85803_ok,t85804_ok,t85805_ok]
  decide +kernel
def t49937 : CertTree := (.branch false t85796 [(2,t85797),(5,t85798),(6,t85799),(8,t85800)])
theorem t49937_ok : checkTreeNode 12 85 10 [1,5,0,7,2,0,0,4,0,8,3] [] [] t49937 = true := by
  dsimp only [t49937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85796_ok,t85797_ok,t85798_ok,t85799_ok,t85800_ok]
  decide +kernel
def t49936 : CertTree := (.conflictDup 0 3 7 9)
theorem t49936_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,0,4,9,8,3] [] [] t49936 = true := by
  decide +kernel
def t49935 : CertTree := (.conflictDup 0 3 6 8)
theorem t49935_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,9,4,0,8,3] [] [] t49935 = true := by
  decide +kernel
def t49934 : CertTree := (.conflictDup 4 6 9 11)
theorem t49934_ok : checkTreeNode 12 85 10 [1,5,7,0,2,9,0,4,0,8,3] [] [] t49934 = true := by
  decide +kernel
def t49933 : CertTree := (.conflictDup 3 5 9 11)
theorem t49933_ok : checkTreeNode 12 85 10 [1,5,7,9,2,0,0,4,0,8,3] [] [] t49933 = true := by
  decide +kernel
def t49932 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t49932_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,0,4,0,8,3] [9] [] t49932 = true := by
  decide +kernel
def t49931 : CertTree := (.conflictDup 1 3 9 11)
theorem t49931_ok : checkTreeNode 12 85 10 [1,5,7,0,2,8,0,4,0,9,3] [] [] t49931 = true := by
  decide +kernel
def t49930 : CertTree := (.conflictDup 0 3 7 9)
theorem t49930_ok : checkTreeNode 12 85 10 [1,5,7,0,2,8,0,4,9,0,3] [] [] t49930 = true := by
  decide +kernel
def t49929 : CertTree := (.conflictDup 0 3 6 8)
theorem t49929_ok : checkTreeNode 12 85 10 [1,5,7,0,2,8,9,4,0,0,3] [] [] t49929 = true := by
  decide +kernel
def t49928 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t49928_ok : checkTreeNode 12 85 10 [1,5,7,9,2,8,0,4,0,0,3] [] [] t49928 = true := by
  decide +kernel
def t49927 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t49927_ok : checkTreeNode 12 85 10 [1,5,7,0,2,8,0,4,0,0,3] [9] [] t49927 = true := by
  decide +kernel
def t25930 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25930_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,7,4,8,6,3] [] [] t25930 = true := by
  decide +kernel
def t25929 : CertTree := (.dual 10009 [(125,p 0x5cb4a05a4e2d2616929120831e3882),(188,p 0x5cb4a05a4e2d2614929120831e3882),(125,p 0x5cb4a05a4e2d261492911c831a3082),(1250,p 0x5a5214840e1882)] [])
theorem t25929_ok : checkTreeNode 12 85 9 [1,0,5,0,2,8,7,4,0,6,3] [] [] t25929 = true := by
  decide +kernel
def t25928 : CertTree := (.dual 10003 [(682,p 0x5cb4a05a4e4c8314398818c3162882),(151,p 0x2e5a502d2722398a1cc4162882),(228,p 0x2e5a50292722318a18c4122082),(984,p 0x18c60a1082)] [])
theorem t25928_ok : checkTreeNode 12 85 9 [1,0,5,8,2,0,7,4,0,6,3] [] [] t25928 = true := by
  decide +kernel
def t25927 : CertTree := (.conflictDup 0 2 9 11)
theorem t25927_ok : checkTreeNode 12 85 9 [1,8,5,0,2,0,7,4,0,6,3] [] [] t25927 = true := by
  decide +kernel
def t25926 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25926_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,7,4,0,6,3] [8] [] t25926 = true := by
  decide +kernel
def t25925 : CertTree := (.advance 9 11 t49971)
theorem t25925_ok : checkTreeNode 12 85 9 [1,7,5,0,2,0,0,4,0,6,3] [] [] t25925 = true := by
  dsimp only [t25925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49971_ok]
  decide +kernel
def t25924 : CertTree := (.conflictDup 1 3 9 11)
theorem t25924_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,0,4,0,8,3] [] [] t25924 = true := by
  decide +kernel
def t25923 : CertTree := (.conflictDup 0 3 7 9)
theorem t25923_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,0,4,8,0,3] [] [] t25923 = true := by
  decide +kernel
def t25922 : CertTree := (.conflictDup 0 3 6 8)
theorem t25922_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,8,4,0,0,3] [] [] t25922 = true := by
  decide +kernel
def t25921 : CertTree := (.dual 10001 [(357,p 0x175cb4a0b92730939478c41862083102),(536,p 0x175cb4a0990730839468c41852082902),(357,p 0x174c94a039ce),(1607,p 0x5c94a439ce)] [])
theorem t25921_ok : checkTreeNode 12 85 9 [1,6,5,0,2,8,0,4,0,0,3] [] [] t25921 = true := by
  decide +kernel
def t25920 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t25920_ok : checkTreeNode 12 85 9 [1,6,5,8,2,0,0,4,0,0,3] [] [] t25920 = true := by
  decide +kernel
def t25919 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t25919_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,0,4,0,0,3] [8] [] t25919 = true := by
  decide +kernel
def t25918 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t25918_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,4,8,7,3] [] [] t25918 = true := by
  decide +kernel
def t25917 : CertTree := (.branch false t49966 [(2,t49967),(3,t49968),(5,t49969),(8,t49970)])
theorem t25917_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,8,4,0,7,3] [] [] t25917 = true := by
  dsimp only [t25917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49966_ok,t49967_ok,t49968_ok,t49969_ok,t49970_ok]
  decide +kernel
def t25916 : CertTree := (.conflictDup 4 6 9 11)
theorem t25916_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,0,4,0,7,3] [] [] t25916 = true := by
  decide +kernel
def t25915 : CertTree := (.conflictDup 3 5 9 11)
theorem t25915_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,0,4,0,7,3] [] [] t25915 = true := by
  decide +kernel
def t25914 : CertTree := (.branch false t49961 [(3,t49962),(5,t49963),(6,t49964),(8,t49965)])
theorem t25914_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,0,4,0,7,3] [] [] t25914 = true := by
  dsimp only [t25914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49961_ok,t49962_ok,t49963_ok,t49964_ok,t49965_ok]
  decide +kernel
def t25913 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25913_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,4,0,7,3] [8] [] t25913 = true := by
  decide +kernel
def t25912 : CertTree := (.conflictDup 7 9 9 11)
theorem t25912_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,4,7,8,3] [] [] t25912 = true := by
  decide +kernel
def t25911 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25911_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,8,4,7,0,3] [] [] t25911 = true := by
  decide +kernel
def t25910 : CertTree := (.branch false t49956 [(2,t49957),(3,t49958),(6,t49959),(9,t49960)])
theorem t25910_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,0,4,7,0,3] [] [] t25910 = true := by
  dsimp only [t25910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49956_ok,t49957_ok,t49958_ok,t49959_ok,t49960_ok]
  decide +kernel
def t25909 : CertTree := (.branch false t49951 [(2,t49952),(5,t49953),(6,t49954),(9,t49955)])
theorem t25909_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,0,4,7,0,3] [] [] t25909 = true := by
  dsimp only [t25909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49951_ok,t49952_ok,t49953_ok,t49954_ok,t49955_ok]
  decide +kernel
def t25908 : CertTree := (.branch false t49946 [(3,t49947),(5,t49948),(6,t49949),(9,t49950)])
theorem t25908_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,0,4,7,0,3] [] [] t25908 = true := by
  dsimp only [t25908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49946_ok,t49947_ok,t49948_ok,t49949_ok,t49950_ok]
  decide +kernel
def t25907 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t25907_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,4,7,0,3] [8] [] t25907 = true := by
  decide +kernel
def t25906 : CertTree := (.conflictDup 6 8 9 11)
theorem t25906_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,7,4,0,8,3] [] [] t25906 = true := by
  decide +kernel
def t25905 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25905_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,7,4,8,0,3] [] [] t25905 = true := by
  decide +kernel
def t25904 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e292612929134518828c2),(2,p 0x2e992940b1c318818c2)] [])
theorem t25904_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,7,4,0,0,3] [] [] t25904 = true := by
  decide +kernel
def t25903 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t25903_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,7,4,0,0,3] [] [] t25903 = true := by
  decide +kernel
def t25902 : CertTree := (.branch false t49941 [(3,t49942),(5,t49943),(8,t49944),(9,t49945)])
theorem t25902_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,7,4,0,0,3] [] [] t25902 = true := by
  dsimp only [t25902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49941_ok,t49942_ok,t49943_ok,t49944_ok,t49945_ok]
  decide +kernel
def t25901 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t25901_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,7,4,0,0,3] [8] [] t25901 = true := by
  decide +kernel
def t25900 : CertTree := (.advance 4 6 t49940)
theorem t25900_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,4,0,8,3] [] [] t25900 = true := by
  dsimp only [t25900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49940_ok]
  decide +kernel
def t25899 : CertTree := (.advance 4 6 t49939)
theorem t25899_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,4,8,0,3] [] [] t25899 = true := by
  dsimp only [t25899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49939_ok]
  decide +kernel
def t25898 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e292612929134518828c2),(2,p 0x2e992940b1c318818c2)] [])
theorem t25898_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,8,4,0,0,3] [] [] t25898 = true := by
  decide +kernel
def t25897 : CertTree := (.dual 9999 [(339,p 0x175cb4a0b92730839439c834618830c2),(254,p 0x175cb4a0b92730839439c834518828c2),(339,p 0x175cb4a0990730839439c834518828c2),(763,p 0x174c94a039ce),(85,p 0xba64a50),(762,p 0x5a94)] [])
theorem t25897_ok : checkTreeNode 12 85 9 [1,5,0,8,2,7,0,4,0,0,3] [] [] t25897 = true := by
  decide +kernel
def t25896 : CertTree := (.advance 4 6 t49938)
theorem t25896_ok : checkTreeNode 12 85 9 [1,5,8,0,2,7,0,4,0,0,3] [] [] t25896 = true := by
  dsimp only [t25896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49938_ok]
  decide +kernel
def t25895 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t25895_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,4,0,0,3] [8] [] t25895 = true := by
  decide +kernel
def t25894 : CertTree := (.advance 3 5 t49937)
theorem t25894_ok : checkTreeNode 12 85 9 [1,5,0,7,2,0,0,4,0,8,3] [] [] t25894 = true := by
  dsimp only [t25894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49937_ok]
  decide +kernel
def t25893 : CertTree := (.dual 10000 [(333,p 0x172d4916a4174c9314418834618830c2),(334,p 0x172d4916a41544831439882c518828c2),(333,p 0x172d4916a41344831439882c518828c2),(3000,p 0x5294)] [])
theorem t25893_ok : checkTreeNode 12 85 9 [1,5,0,7,2,0,0,4,8,0,3] [] [] t25893 = true := by
  decide +kernel
def t25892 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t25892_ok : checkTreeNode 12 85 9 [1,5,0,7,2,0,8,4,0,0,3] [] [] t25892 = true := by
  decide +kernel
def t25891 : CertTree := (.dual 9999 [(339,p 0x175cb4a0b92730839439c834618830c2),(254,p 0x175cb4a0b92730839439c834518828c2),(339,p 0x175cb4a0990730839439c834518828c2),(763,p 0x174c94a039ce),(85,p 0xba64a50),(762,p 0x5a94)] [])
theorem t25891_ok : checkTreeNode 12 85 9 [1,5,0,7,2,8,0,4,0,0,3] [] [] t25891 = true := by
  decide +kernel
def t25890 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t25890_ok : checkTreeNode 12 85 9 [1,5,8,7,2,0,0,4,0,0,3] [] [] t25890 = true := by
  decide +kernel
def t25889 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t25889_ok : checkTreeNode 12 85 9 [1,5,0,7,2,0,0,4,0,0,3] [8] [] t25889 = true := by
  decide +kernel
def t25888 : CertTree := (.branch false t49932 [(3,t49933),(5,t49934),(6,t49935),(8,t49936)])
theorem t25888_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,0,4,0,8,3] [] [] t25888 = true := by
  dsimp only [t25888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49932_ok,t49933_ok,t49934_ok,t49935_ok,t49936_ok]
  decide +kernel
def t25887 : CertTree := (.conflictDup 1 3 7 9)
theorem t25887_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,0,4,8,0,3] [] [] t25887 = true := by
  decide +kernel
def t25886 : CertTree := (.conflictDup 1 3 6 8)
theorem t25886_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,8,4,0,0,3] [] [] t25886 = true := by
  decide +kernel
def t25885 : CertTree := (.branch false t49927 [(3,t49928),(6,t49929),(8,t49930),(9,t49931)])
theorem t25885_ok : checkTreeNode 12 85 9 [1,5,7,0,2,8,0,4,0,0,3] [] [] t25885 = true := by
  dsimp only [t25885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49927_ok,t49928_ok,t49929_ok,t49930_ok,t49931_ok]
  decide +kernel
def t25884 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t25884_ok : checkTreeNode 12 85 9 [1,5,7,8,2,0,0,4,0,0,3] [] [] t25884 = true := by
  decide +kernel
def t25883 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t25883_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,0,4,0,0,3] [8] [] t25883 = true := by
  decide +kernel
def t12770 : CertTree := (.dual 10001 [(417,p 0x2e992628d1883162882),(416,p 0x2278e628d14830e1882),(625,p 0x2278c628b14830e1882),(625,p 0x89e318a14840e1882)] [])
theorem t12770_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,0,4,7,6,3] [] [] t12770 = true := by
  decide +kernel
def t12769 : CertTree := (.branch false t25926 [(1,t25927),(3,t25928),(5,t25929),(8,t25930)])
theorem t12769_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,7,4,0,6,3] [] [] t12769 = true := by
  dsimp only [t12769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25926_ok,t25927_ok,t25928_ok,t25929_ok,t25930_ok]
  decide +kernel
def t12768 : CertTree := (.conflictDup 4 6 9 11)
theorem t12768_ok : checkTreeNode 12 85 8 [1,0,5,0,2,7,0,4,0,6,3] [] [] t12768 = true := by
  decide +kernel
def t12767 : CertTree := (.conflictDup 3 5 9 11)
theorem t12767_ok : checkTreeNode 12 85 8 [1,0,5,7,2,0,0,4,0,6,3] [] [] t12767 = true := by
  decide +kernel
def t12766 : CertTree := (.advance 0 2 t25925)
theorem t12766_ok : checkTreeNode 12 85 8 [1,7,5,0,2,0,0,4,0,6,3] [] [] t12766 = true := by
  dsimp only [t12766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25925_ok]
  decide +kernel
def t12765 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12765_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,0,4,0,6,3] [7] [] t12765 = true := by
  decide +kernel
def t12764 : CertTree := (.dual 50 [(2,p 0xb96941320e610728d1883162882),(6,p 0xb96941120e610728d14830e1882),(5,p 0xa1082)] [])
theorem t12764_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,0,4,0,7,3] [] [] t12764 = true := by
  decide +kernel
def t12763 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t12763_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,0,4,7,0,3] [] [] t12763 = true := by
  decide +kernel
def t12762 : CertTree := (.dual 9998 [(357,p 0x175cb4a05a4e2d261492911c831a3082),(357,p 0x175cb4a0524e252612928f18831a3082),(1429,p 0x1725290a1082)] [])
theorem t12762_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,7,4,0,0,3] [] [] t12762 = true := by
  decide +kernel
def t12761 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t12761_ok : checkTreeNode 12 85 8 [1,0,5,7,2,6,0,4,0,0,3] [] [] t12761 = true := by
  decide +kernel
def t12760 : CertTree := (.conflictDup 0 2 4 6)
theorem t12760_ok : checkTreeNode 12 85 8 [1,7,5,0,2,6,0,4,0,0,3] [] [] t12760 = true := by
  decide +kernel
def t12759 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t12759_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,0,4,0,0,3] [7] [] t12759 = true := by
  decide +kernel
def t12758 : CertTree := (.branch false t25919 [(3,t25920),(5,t25921),(6,t25922),(8,t25923),(9,t25924)])
theorem t12758_ok : checkTreeNode 12 85 8 [1,6,5,0,2,0,0,4,0,0,3] [] [] t12758 = true := by
  dsimp only [t12758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25919_ok,t25920_ok,t25921_ok,t25922_ok,t25923_ok,t25924_ok]
  decide +kernel
def t12757 : CertTree := (.branch false t25913 [(2,t25914),(3,t25915),(5,t25916),(6,t25917),(8,t25918)])
theorem t12757_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,4,0,7,3] [] [] t12757 = true := by
  dsimp only [t12757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25913_ok,t25914_ok,t25915_ok,t25916_ok,t25917_ok,t25918_ok]
  decide +kernel
def t12756 : CertTree := (.branch false t25907 [(2,t25908),(3,t25909),(5,t25910),(6,t25911),(9,t25912)])
theorem t12756_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,4,7,0,3] [] [] t12756 = true := by
  dsimp only [t12756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25907_ok,t25908_ok,t25909_ok,t25910_ok,t25911_ok,t25912_ok]
  decide +kernel
def t12755 : CertTree := (.branch false t25901 [(2,t25902),(3,t25903),(5,t25904),(8,t25905),(9,t25906)])
theorem t12755_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,7,4,0,0,3] [] [] t12755 = true := by
  dsimp only [t12755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25901_ok,t25902_ok,t25903_ok,t25904_ok,t25905_ok,t25906_ok]
  decide +kernel
def t12754 : CertTree := (.branch false t25895 [(2,t25896),(3,t25897),(6,t25898),(8,t25899),(9,t25900)])
theorem t12754_ok : checkTreeNode 12 85 8 [1,5,0,0,2,7,0,4,0,0,3] [] [] t12754 = true := by
  dsimp only [t12754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25895_ok,t25896_ok,t25897_ok,t25898_ok,t25899_ok,t25900_ok]
  decide +kernel
def t12753 : CertTree := (.branch false t25889 [(2,t25890),(5,t25891),(6,t25892),(8,t25893),(9,t25894)])
theorem t12753_ok : checkTreeNode 12 85 8 [1,5,0,7,2,0,0,4,0,0,3] [] [] t12753 = true := by
  dsimp only [t12753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25889_ok,t25890_ok,t25891_ok,t25892_ok,t25893_ok,t25894_ok]
  decide +kernel
def t12752 : CertTree := (.branch false t25883 [(3,t25884),(5,t25885),(6,t25886),(8,t25887),(9,t25888)])
theorem t12752_ok : checkTreeNode 12 85 8 [1,5,7,0,2,0,0,4,0,0,3] [] [] t12752 = true := by
  dsimp only [t12752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25883_ok,t25884_ok,t25885_ok,t25886_ok,t25887_ok,t25888_ok]
  decide +kernel
def t12751 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t12751_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,4,0,0,3] [7] [] t12751 = true := by
  decide +kernel
def t5500 : CertTree := (.branch false t12765 [(1,t12766),(3,t12767),(5,t12768),(6,t12769),(8,t12770)])
theorem t5500_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,4,0,6,3] [] [] t5500 = true := by
  dsimp only [t5500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12765_ok,t12766_ok,t12767_ok,t12768_ok,t12769_ok,t12770_ok]
  decide +kernel
def t5499 : CertTree := (.dual 10003 [(179,p 0x2e5a922d482e992628d1883162882),(535,p 0x2e5a922d4826992628d1883162882),(715,p 0x2e5a922d482678c628b14830e1882),(357,p 0x2e52923cd18c50e1882)] [])
theorem t5499_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,4,6,0,3] [] [] t5499 = true := by
  decide +kernel
def t5498 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t5498_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,6,4,0,0,3] [] [] t5498 = true := by
  decide +kernel
def t5497 : CertTree := (.branch false t12759 [(1,t12760),(3,t12761),(6,t12762),(8,t12763),(9,t12764)])
theorem t5497_ok : checkTreeNode 12 85 7 [1,0,5,0,2,6,0,4,0,0,3] [] [] t5497 = true := by
  dsimp only [t5497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12759_ok,t12760_ok,t12761_ok,t12762_ok,t12763_ok,t12764_ok]
  decide +kernel
def t5496 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t5496_ok : checkTreeNode 12 85 7 [1,0,5,6,2,0,0,4,0,0,3] [] [] t5496 = true := by
  decide +kernel
def t5495 : CertTree := (.advance 0 2 t12758)
theorem t5495_ok : checkTreeNode 12 85 7 [1,6,5,0,2,0,0,4,0,0,3] [] [] t5495 = true := by
  dsimp only [t5495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12758_ok]
  decide +kernel
def t5494 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t5494_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,4,0,0,3] [6] [] t5494 = true := by
  decide +kernel
def t5493 : CertTree := (.branch false t12751 [(2,t12752),(3,t12753),(5,t12754),(6,t12755),(8,t12756),(9,t12757)])
theorem t5493_ok : checkTreeNode 12 85 7 [1,5,0,0,2,0,0,4,0,0,3] [] [] t5493 = true := by
  dsimp only [t5493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12751_ok,t12752_ok,t12753_ok,t12754_ok,t12755_ok,t12756_ok,t12757_ok]
  decide +kernel
def t1991 : CertTree := (.dual 9999 [(709,p 0x5d72d282e99062873106962882),(36,p 0x5d72d282689062873106962882),(283,p 0x5d72d282688e62863105962882),(213,p 0xb92948f18c60a1082),(461,p 0x2e4a5218c60a1082),(213,p 0x5a9418c60a1082)] [])
theorem t1991_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,0,4,0,0,3] [] [] t1991 = true := by
  decide +kernel
def t1990 : CertTree := (.branch false t5494 [(1,t5495),(3,t5496),(5,t5497),(6,t5498),(8,t5499),(9,t5500)])
theorem t1990_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,0,4,0,0,3] [] [] t1990 = true := by
  dsimp only [t1990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5494_ok,t5495_ok,t5496_ok,t5497_ok,t5498_ok,t5499_ok,t5500_ok]
  decide +kernel
def t1989 : CertTree := (.advance 0 2 t5493)
theorem t1989_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,0,4,0,0,3] [] [] t1989 = true := by
  dsimp only [t1989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5493_ok]
  decide +kernel
end Pure12L85
