import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227846 : CertTree := (.conflictDup 2 5 7 10)
theorem t227846_ok : checkTreeNode 11 72 16 [6,1,15,5,3,10,4,12,9,2] [] [] t227846 = true := by
  decide +kernel
def t227845 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227845_ok : checkTreeNode 11 72 16 [6,1,0,5,3,10,4,12,9,2] [15] [] t227845 = true := by
  decide +kernel
def t224611 : CertTree := (.branch false t227845 [(2,t227846)])
theorem t224611_ok : checkTreeNode 11 72 15 [6,1,0,5,3,10,4,12,9,2] [] [] t224611 = true := by
  dsimp only [t224611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227845_ok,t227846_ok]
  decide +kernel
def t224610 : CertTree := (.conflictDup 3 6 7 9)
theorem t224610_ok : checkTreeNode 11 72 15 [5,1,0,10,3,8,4,14,7,2] [] [] t224610 = true := by
  decide +kernel
def t224609 : CertTree := (.conflictDup 1 3 4 7)
theorem t224609_ok : checkTreeNode 11 72 15 [5,1,14,10,3,8,4,0,7,2] [] [] t224609 = true := by
  decide +kernel
def t224608 : CertTree := (.dual 13 [(1,p 0x15290714830a41442083c518828c2)] [])
theorem t224608_ok : checkTreeNode 11 72 15 [5,1,0,10,3,8,4,0,7,2] [14] [] t224608 = true := by
  decide +kernel
def t217220 : CertTree := (.conflictDup 5 7 7 10)
theorem t217220_ok : checkTreeNode 11 72 14 [6,1,0,8,3,13,4,5,10,2] [] [] t217220 = true := by
  decide +kernel
def t217219 : CertTree := (.conflictDup 2 4 6 10)
theorem t217219_ok : checkTreeNode 11 72 14 [6,1,13,8,3,0,4,5,10,2] [] [] t217219 = true := by
  decide +kernel
def t217218 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217218_ok : checkTreeNode 11 72 14 [6,1,0,8,3,0,4,5,10,2] [13] [] t217218 = true := by
  decide +kernel
def t217217 : CertTree := (.advance 5 7 t224611)
theorem t217217_ok : checkTreeNode 11 72 14 [6,1,0,5,3,10,4,12,9,2] [] [] t217217 = true := by
  dsimp only [t217217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224611_ok]
  decide +kernel
def t217216 : CertTree := (.conflictDup 5 7 7 10)
theorem t217216_ok : checkTreeNode 11 72 14 [5,1,10,0,3,13,4,8,7,2] [] [] t217216 = true := by
  decide +kernel
def t217215 : CertTree := (.conflictDup 0 3 3 5)
theorem t217215_ok : checkTreeNode 11 72 14 [5,1,10,13,3,0,4,8,7,2] [] [] t217215 = true := by
  decide +kernel
def t217214 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217214_ok : checkTreeNode 11 72 14 [5,1,10,0,3,0,4,8,7,2] [13] [] t217214 = true := by
  decide +kernel
def t217213 : CertTree := (.branch false t224608 [(2,t224609),(7,t224610)])
theorem t217213_ok : checkTreeNode 11 72 14 [5,1,0,10,3,8,4,0,7,2] [] [] t217213 = true := by
  dsimp only [t217213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224608_ok,t224609_ok,t224610_ok]
  decide +kernel
def t217212 : CertTree := (.conflictDup 5 7 7 10)
theorem t217212_ok : checkTreeNode 11 72 14 [5,1,0,9,3,13,4,7,8,2] [] [] t217212 = true := by
  decide +kernel
def t217211 : CertTree := (.conflictDup 0 3 6 9)
theorem t217211_ok : checkTreeNode 11 72 14 [5,1,13,9,3,0,4,7,8,2] [] [] t217211 = true := by
  decide +kernel
def t217210 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217210_ok : checkTreeNode 11 72 14 [5,1,0,9,3,0,4,7,8,2] [13] [] t217210 = true := by
  decide +kernel
def t217209 : CertTree := (.conflictDup 5 7 7 9)
theorem t217209_ok : checkTreeNode 11 72 14 [5,1,8,0,3,13,4,7,10,2] [] [] t217209 = true := by
  decide +kernel
def t217208 : CertTree := (.conflictDup 2 4 6 9)
theorem t217208_ok : checkTreeNode 11 72 14 [5,1,8,13,3,0,4,7,10,2] [] [] t217208 = true := by
  decide +kernel
def t217207 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217207_ok : checkTreeNode 11 72 14 [5,1,8,0,3,0,4,7,10,2] [13] [] t217207 = true := by
  decide +kernel
def t217206 : CertTree := (.conflictDup 5 7 7 9)
theorem t217206_ok : checkTreeNode 11 72 14 [5,1,0,7,3,13,4,8,9,2] [] [] t217206 = true := by
  decide +kernel
def t217205 : CertTree := (.conflictDup 0 3 7 10)
theorem t217205_ok : checkTreeNode 11 72 14 [5,1,13,7,3,0,4,8,9,2] [] [] t217205 = true := by
  decide +kernel
def t217204 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217204_ok : checkTreeNode 11 72 14 [5,1,0,7,3,0,4,8,9,2] [13] [] t217204 = true := by
  decide +kernel
def t202259 : CertTree := (.branch false t217218 [(2,t217219),(5,t217220)])
theorem t202259_ok : checkTreeNode 11 72 13 [6,1,0,8,3,0,4,5,10,2] [] [] t202259 = true := by
  dsimp only [t202259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217218_ok,t217219_ok,t217220_ok]
  decide +kernel
def t202258 : CertTree := (.conflictDup 4 7 7 9)
theorem t202258_ok : checkTreeNode 11 72 13 [6,1,0,5,3,12,4,10,9,2] [] [] t202258 = true := by
  decide +kernel
def t202257 : CertTree := (.conflictDup 1 5 7 10)
theorem t202257_ok : checkTreeNode 11 72 13 [6,1,12,5,3,0,4,10,9,2] [] [] t202257 = true := by
  decide +kernel
def t202256 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202256_ok : checkTreeNode 11 72 13 [6,1,0,5,3,0,4,10,9,2] [12] [] t202256 = true := by
  decide +kernel
def t202255 : CertTree := (.advance 4 6 t217217)
theorem t202255_ok : checkTreeNode 11 72 13 [6,1,0,5,3,10,4,12,9,2] [] [] t202255 = true := by
  dsimp only [t202255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217217_ok]
  decide +kernel
def t202254 : CertTree := (.conflictDup 2 4 4 7)
theorem t202254_ok : checkTreeNode 11 72 13 [6,1,12,5,3,10,4,0,9,2] [] [] t202254 = true := by
  decide +kernel
def t202253 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202253_ok : checkTreeNode 11 72 13 [6,1,0,5,3,10,4,0,9,2] [12] [] t202253 = true := by
  decide +kernel
def t202252 : CertTree := (.conflictDup 4 7 7 9)
theorem t202252_ok : checkTreeNode 11 72 13 [7,1,5,0,3,12,4,10,9,2] [] [] t202252 = true := by
  decide +kernel
def t202251 : CertTree := (.conflictDup 1 5 7 10)
theorem t202251_ok : checkTreeNode 11 72 13 [7,1,5,12,3,0,4,10,9,2] [] [] t202251 = true := by
  decide +kernel
def t202250 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202250_ok : checkTreeNode 11 72 13 [7,1,5,0,3,0,4,10,9,2] [12] [] t202250 = true := by
  decide +kernel
def t202249 : CertTree := (.branch false t217214 [(3,t217215),(5,t217216)])
theorem t202249_ok : checkTreeNode 11 72 13 [5,1,10,0,3,0,4,8,7,2] [] [] t202249 = true := by
  dsimp only [t202249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217214_ok,t217215_ok,t217216_ok]
  decide +kernel
def t202248 : CertTree := (.advance 3 5 t217213)
theorem t202248_ok : checkTreeNode 11 72 13 [5,1,0,10,3,8,4,0,7,2] [] [] t202248 = true := by
  dsimp only [t202248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217213_ok]
  decide +kernel
def t202247 : CertTree := (.conflictDup 4 7 7 10)
theorem t202247_ok : checkTreeNode 11 72 13 [5,1,0,8,3,12,4,10,7,2] [] [] t202247 = true := by
  decide +kernel
def t202246 : CertTree := (.conflictDup 2 5 6 10)
theorem t202246_ok : checkTreeNode 11 72 13 [5,1,12,8,3,0,4,10,7,2] [] [] t202246 = true := by
  decide +kernel
def t202245 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t202245_ok : checkTreeNode 11 72 13 [5,1,0,8,3,0,4,10,7,2] [12] [] t202245 = true := by
  decide +kernel
def t202244 : CertTree := (.conflictDup 3 6 7 10)
theorem t202244_ok : checkTreeNode 11 72 13 [5,1,0,8,3,10,4,12,7,2] [] [] t202244 = true := by
  decide +kernel
def t202243 : CertTree := (.conflictDup 1 3 4 6)
theorem t202243_ok : checkTreeNode 11 72 13 [5,1,12,8,3,10,4,0,7,2] [] [] t202243 = true := by
  decide +kernel
def t202242 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202242_ok : checkTreeNode 11 72 13 [5,1,0,8,3,10,4,0,7,2] [12] [] t202242 = true := by
  decide +kernel
def t202241 : CertTree := (.branch false t217210 [(2,t217211),(5,t217212)])
theorem t202241_ok : checkTreeNode 11 72 13 [5,1,0,9,3,0,4,7,8,2] [] [] t202241 = true := by
  dsimp only [t202241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217210_ok,t217211_ok,t217212_ok]
  decide +kernel
def t202240 : CertTree := (.branch false t217207 [(3,t217208),(5,t217209)])
theorem t202240_ok : checkTreeNode 11 72 13 [5,1,8,0,3,0,4,7,10,2] [] [] t202240 = true := by
  dsimp only [t202240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217207_ok,t217208_ok,t217209_ok]
  decide +kernel
def t202239 : CertTree := (.branch false t217204 [(2,t217205),(5,t217206)])
theorem t202239_ok : checkTreeNode 11 72 13 [5,1,0,7,3,0,4,8,9,2] [] [] t202239 = true := by
  dsimp only [t202239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217204_ok,t217205_ok,t217206_ok]
  decide +kernel
def t202238 : CertTree := (.conflictDup 4 7 7 9)
theorem t202238_ok : checkTreeNode 11 72 13 [5,1,7,0,3,12,4,10,9,2] [] [] t202238 = true := by
  decide +kernel
def t202237 : CertTree := (.conflictDup 2 4 7 9)
theorem t202237_ok : checkTreeNode 11 72 13 [5,1,7,12,3,0,4,10,9,2] [] [] t202237 = true := by
  decide +kernel
def t202236 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202236_ok : checkTreeNode 11 72 13 [5,1,7,0,3,0,4,10,9,2] [12] [] t202236 = true := by
  decide +kernel
def t175882 : CertTree := (.advance 8 10 t202259)
theorem t175882_ok : checkTreeNode 11 72 12 [6,1,0,8,3,0,4,5,10,2] [] [] t175882 = true := by
  dsimp only [t175882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202259_ok]
  decide +kernel
def t175881 : CertTree := (.branch false t202256 [(2,t202257),(5,t202258)])
theorem t175881_ok : checkTreeNode 11 72 12 [6,1,0,5,3,0,4,10,9,2] [] [] t175881 = true := by
  dsimp only [t175881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202256_ok,t202257_ok,t202258_ok]
  decide +kernel
def t175880 : CertTree := (.branch false t202253 [(2,t202254),(7,t202255)])
theorem t175880_ok : checkTreeNode 11 72 12 [6,1,0,5,3,10,4,0,9,2] [] [] t175880 = true := by
  dsimp only [t175880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202253_ok,t202254_ok,t202255_ok]
  decide +kernel
def t175879 : CertTree := (.branch false t202250 [(3,t202251),(5,t202252)])
theorem t175879_ok : checkTreeNode 11 72 12 [7,1,5,0,3,0,4,10,9,2] [] [] t175879 = true := by
  dsimp only [t175879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202250_ok,t202251_ok,t202252_ok]
  decide +kernel
def t175878 : CertTree := (.conflictDup 5 7 7 9)
theorem t175878_ok : checkTreeNode 11 72 12 [5,1,0,10,3,11,4,8,7,2] [] [] t175878 = true := by
  decide +kernel
def t175877 : CertTree := (.conflictDup 0 3 7 10)
theorem t175877_ok : checkTreeNode 11 72 12 [5,1,11,10,3,0,4,8,7,2] [] [] t175877 = true := by
  decide +kernel
def t175876 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175876_ok : checkTreeNode 11 72 12 [5,1,0,10,3,0,4,8,7,2] [11] [] t175876 = true := by
  decide +kernel
def t175875 : CertTree := (.advance 6 8 t202249)
theorem t175875_ok : checkTreeNode 11 72 12 [5,1,10,0,3,0,4,8,7,2] [] [] t175875 = true := by
  dsimp only [t175875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202249_ok]
  decide +kernel
def t175874 : CertTree := (.advance 5 7 t202248)
theorem t175874_ok : checkTreeNode 11 72 12 [5,1,0,10,3,8,4,0,7,2] [] [] t175874 = true := by
  dsimp only [t175874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202248_ok]
  decide +kernel
def t175873 : CertTree := (.branch false t202245 [(2,t202246),(5,t202247)])
theorem t175873_ok : checkTreeNode 11 72 12 [5,1,0,8,3,0,4,10,7,2] [] [] t175873 = true := by
  dsimp only [t175873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202245_ok,t202246_ok,t202247_ok]
  decide +kernel
def t175872 : CertTree := (.branch false t202242 [(2,t202243),(7,t202244)])
theorem t175872_ok : checkTreeNode 11 72 12 [5,1,0,8,3,10,4,0,7,2] [] [] t175872 = true := by
  dsimp only [t175872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202242_ok,t202243_ok,t202244_ok]
  decide +kernel
def t175871 : CertTree := (.advance 3 5 t202241)
theorem t175871_ok : checkTreeNode 11 72 12 [5,1,0,9,3,0,4,7,8,2] [] [] t175871 = true := by
  dsimp only [t175871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202241_ok]
  decide +kernel
def t175870 : CertTree := (.advance 8 10 t202240)
theorem t175870_ok : checkTreeNode 11 72 12 [5,1,8,0,3,0,4,7,10,2] [] [] t175870 = true := by
  dsimp only [t175870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202240_ok]
  decide +kernel
def t175869 : CertTree := (.advance 6 8 t202239)
theorem t175869_ok : checkTreeNode 11 72 12 [5,1,0,7,3,0,4,8,9,2] [] [] t175869 = true := by
  dsimp only [t175869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202239_ok]
  decide +kernel
def t175868 : CertTree := (.branch false t202236 [(3,t202237),(5,t202238)])
theorem t175868_ok : checkTreeNode 11 72 12 [5,1,7,0,3,0,4,10,9,2] [] [] t175868 = true := by
  dsimp only [t175868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202236_ok,t202237_ok,t202238_ok]
  decide +kernel
def t141369 : CertTree := (.advance 3 5 t175882)
theorem t141369_ok : checkTreeNode 11 72 11 [6,1,0,8,3,0,4,5,10,2] [] [] t141369 = true := by
  dsimp only [t141369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175882_ok]
  decide +kernel
def t141368 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t141368_ok : checkTreeNode 11 72 11 [6,1,0,8,3,10,4,5,0,2] [] [] t141368 = true := by
  decide +kernel
def t141367 : CertTree := (.conflictDup 1 3 3 5)
theorem t141367_ok : checkTreeNode 11 72 11 [6,1,10,8,3,0,4,5,0,2] [] [] t141367 = true := by
  decide +kernel
def t141366 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141366_ok : checkTreeNode 11 72 11 [6,1,0,8,3,0,4,5,0,2] [10] [] t141366 = true := by
  decide +kernel
def t141365 : CertTree := (.advance 8 10 t175881)
theorem t141365_ok : checkTreeNode 11 72 11 [6,1,0,5,3,0,4,10,9,2] [] [] t141365 = true := by
  dsimp only [t141365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175881_ok]
  decide +kernel
def t141364 : CertTree := (.advance 8 10 t175880)
theorem t141364_ok : checkTreeNode 11 72 11 [6,1,0,5,3,10,4,0,9,2] [] [] t141364 = true := by
  dsimp only [t141364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175880_ok]
  decide +kernel
def t141363 : CertTree := (.conflictDup 1 3 8 10)
theorem t141363_ok : checkTreeNode 11 72 11 [6,1,10,5,3,0,4,0,9,2] [] [] t141363 = true := by
  decide +kernel
def t141362 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t141362_ok : checkTreeNode 11 72 11 [6,1,0,5,3,0,4,0,9,2] [10] [] t141362 = true := by
  decide +kernel
def t141361 : CertTree := (.advance 8 10 t175879)
theorem t141361_ok : checkTreeNode 11 72 11 [7,1,5,0,3,0,4,10,9,2] [] [] t141361 = true := by
  dsimp only [t141361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175879_ok]
  decide +kernel
def t141360 : CertTree := (.conflictDup 0 3 4 6)
theorem t141360_ok : checkTreeNode 11 72 11 [7,1,5,0,3,10,4,0,9,2] [] [] t141360 = true := by
  decide +kernel
def t141359 : CertTree := (.conflictDup 0 3 3 5)
theorem t141359_ok : checkTreeNode 11 72 11 [7,1,5,10,3,0,4,0,9,2] [] [] t141359 = true := by
  decide +kernel
def t141358 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t141358_ok : checkTreeNode 11 72 11 [7,1,5,0,3,0,4,0,9,2] [10] [] t141358 = true := by
  decide +kernel
def t141357 : CertTree := (.conflictDup 4 7 7 10)
theorem t141357_ok : checkTreeNode 11 72 11 [5,1,0,0,3,10,4,8,7,2] [] [] t141357 = true := by
  decide +kernel
def t141356 : CertTree := (.branch false t175876 [(2,t175877),(5,t175878)])
theorem t141356_ok : checkTreeNode 11 72 11 [5,1,0,10,3,0,4,8,7,2] [] [] t141356 = true := by
  dsimp only [t141356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175876_ok,t175877_ok,t175878_ok]
  decide +kernel
def t141355 : CertTree := (.advance 1 3 t175875)
theorem t141355_ok : checkTreeNode 11 72 11 [5,1,10,0,3,0,4,8,7,2] [] [] t141355 = true := by
  dsimp only [t141355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175875_ok]
  decide +kernel
def t141354 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141354_ok : checkTreeNode 11 72 11 [5,1,0,0,3,0,4,8,7,2] [10] [] t141354 = true := by
  decide +kernel
def t141353 : CertTree := (.dual 10000 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2),(1667,p 0x2108)] [])
theorem t141353_ok : checkTreeNode 11 72 11 [5,1,0,0,3,8,4,10,7,2] [] [] t141353 = true := by
  decide +kernel
def t141352 : CertTree := (.advance 4 6 t175874)
theorem t141352_ok : checkTreeNode 11 72 11 [5,1,0,10,3,8,4,0,7,2] [] [] t141352 = true := by
  dsimp only [t141352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175874_ok]
  decide +kernel
def t141351 : CertTree := (.conflictDup 1 3 4 6)
theorem t141351_ok : checkTreeNode 11 72 11 [5,1,10,0,3,8,4,0,7,2] [] [] t141351 = true := by
  decide +kernel
def t141350 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t141350_ok : checkTreeNode 11 72 11 [5,1,0,0,3,8,4,0,7,2] [10] [] t141350 = true := by
  decide +kernel
def t141349 : CertTree := (.advance 3 5 t175873)
theorem t141349_ok : checkTreeNode 11 72 11 [5,1,0,8,3,0,4,10,7,2] [] [] t141349 = true := by
  dsimp only [t141349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175873_ok]
  decide +kernel
def t141348 : CertTree := (.advance 3 5 t175872)
theorem t141348_ok : checkTreeNode 11 72 11 [5,1,0,8,3,10,4,0,7,2] [] [] t141348 = true := by
  dsimp only [t141348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175872_ok]
  decide +kernel
def t141347 : CertTree := (.conflictDup 1 3 3 5)
theorem t141347_ok : checkTreeNode 11 72 11 [5,1,10,8,3,0,4,0,7,2] [] [] t141347 = true := by
  decide +kernel
def t141346 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t141346_ok : checkTreeNode 11 72 11 [5,1,0,8,3,0,4,0,7,2] [10] [] t141346 = true := by
  decide +kernel
def t141345 : CertTree := (.advance 6 8 t175871)
theorem t141345_ok : checkTreeNode 11 72 11 [5,1,0,9,3,0,4,7,8,2] [] [] t141345 = true := by
  dsimp only [t141345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175871_ok]
  decide +kernel
def t141344 : CertTree := (.advance 6 8 t175870)
theorem t141344_ok : checkTreeNode 11 72 11 [5,1,8,0,3,0,4,7,10,2] [] [] t141344 = true := by
  dsimp only [t141344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175870_ok]
  decide +kernel
def t141343 : CertTree := (.conflictDup 0 3 5 7)
theorem t141343_ok : checkTreeNode 11 72 11 [5,1,8,0,3,10,4,7,0,2] [] [] t141343 = true := by
  decide +kernel
def t141342 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e4483143988),(1111,p 0x2a5250292722398a)] [])
theorem t141342_ok : checkTreeNode 11 72 11 [5,1,8,10,3,0,4,7,0,2] [] [] t141342 = true := by
  decide +kernel
def t141341 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141341_ok : checkTreeNode 11 72 11 [5,1,8,0,3,0,4,7,0,2] [10] [] t141341 = true := by
  decide +kernel
def t141340 : CertTree := (.advance 8 10 t175869)
theorem t141340_ok : checkTreeNode 11 72 11 [5,1,0,7,3,0,4,8,9,2] [] [] t141340 = true := by
  dsimp only [t141340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175869_ok]
  decide +kernel
def t141339 : CertTree := (.advance 8 10 t175868)
theorem t141339_ok : checkTreeNode 11 72 11 [5,1,7,0,3,0,4,10,9,2] [] [] t141339 = true := by
  dsimp only [t141339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175868_ok]
  decide +kernel
def t141338 : CertTree := (.conflictDup 0 3 4 6)
theorem t141338_ok : checkTreeNode 11 72 11 [5,1,7,0,3,10,4,0,9,2] [] [] t141338 = true := by
  decide +kernel
def t141337 : CertTree := (.conflictDup 0 3 3 5)
theorem t141337_ok : checkTreeNode 11 72 11 [5,1,7,10,3,0,4,0,9,2] [] [] t141337 = true := by
  decide +kernel
def t141336 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t141336_ok : checkTreeNode 11 72 11 [5,1,7,0,3,0,4,0,9,2] [10] [] t141336 = true := by
  decide +kernel
def t101962 : CertTree := (.branch false t141366 [(2,t141367),(5,t141368),(8,t141369)])
theorem t101962_ok : checkTreeNode 11 72 10 [6,1,0,8,3,0,4,5,0,2] [] [] t101962 = true := by
  dsimp only [t101962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141366_ok,t141367_ok,t141368_ok,t141369_ok]
  decide +kernel
def t101961 : CertTree := (.branch false t141362 [(2,t141363),(5,t141364),(7,t141365)])
theorem t101961_ok : checkTreeNode 11 72 10 [6,1,0,5,3,0,4,0,9,2] [] [] t101961 = true := by
  dsimp only [t101961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141362_ok,t141363_ok,t141364_ok,t141365_ok]
  decide +kernel
def t101960 : CertTree := (.dual 17 [(1,p 0x54a4a0524e44831441882c518828c2),(1,p 0x54a4a0524e44831439882c518820c2)] [])
theorem t101960_ok : checkTreeNode 11 72 10 [6,1,0,5,3,0,4,9,0,2] [] [] t101960 = true := by
  decide +kernel
def t101959 : CertTree := (.dual 11 [(1,p 0x5552907148308414420834618828c2)] [])
theorem t101959_ok : checkTreeNode 11 72 10 [6,1,0,5,3,9,4,0,0,2] [] [] t101959 = true := by
  decide +kernel
def t101958 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t101958_ok : checkTreeNode 11 72 10 [6,1,9,5,3,0,4,0,0,2] [] [] t101958 = true := by
  decide +kernel
def t101957 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101957_ok : checkTreeNode 11 72 10 [6,1,0,5,3,0,4,0,0,2] [9] [] t101957 = true := by
  decide +kernel
def t101956 : CertTree := (.branch false t141358 [(3,t141359),(5,t141360),(7,t141361)])
theorem t101956_ok : checkTreeNode 11 72 10 [7,1,5,0,3,0,4,0,9,2] [] [] t101956 = true := by
  dsimp only [t101956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141358_ok,t141359_ok,t141360_ok,t141361_ok]
  decide +kernel
def t101955 : CertTree := (.conflictDup 0 3 6 8)
theorem t101955_ok : checkTreeNode 11 72 10 [7,1,5,0,3,0,4,9,0,2] [] [] t101955 = true := by
  decide +kernel
def t101954 : CertTree := (.conflictDup 0 3 5 7)
theorem t101954_ok : checkTreeNode 11 72 10 [7,1,5,0,3,9,4,0,0,2] [] [] t101954 = true := by
  decide +kernel
def t101953 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t101953_ok : checkTreeNode 11 72 10 [7,1,5,9,3,0,4,0,0,2] [] [] t101953 = true := by
  decide +kernel
def t101952 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t101952_ok : checkTreeNode 11 72 10 [7,1,5,0,3,0,4,0,0,2] [9] [] t101952 = true := by
  decide +kernel
def t101951 : CertTree := (.branch false t141354 [(2,t141355),(3,t141356),(5,t141357)])
theorem t101951_ok : checkTreeNode 11 72 10 [5,1,0,0,3,0,4,8,7,2] [] [] t101951 = true := by
  dsimp only [t101951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141354_ok,t141355_ok,t141356_ok,t141357_ok]
  decide +kernel
def t101950 : CertTree := (.branch false t141350 [(2,t141351),(3,t141352),(7,t141353)])
theorem t101950_ok : checkTreeNode 11 72 10 [5,1,0,0,3,8,4,0,7,2] [] [] t101950 = true := by
  dsimp only [t101950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141350_ok,t141351_ok,t141352_ok,t141353_ok]
  decide +kernel
def t101949 : CertTree := (.branch false t141346 [(2,t141347),(5,t141348),(7,t141349)])
theorem t101949_ok : checkTreeNode 11 72 10 [5,1,0,8,3,0,4,0,7,2] [] [] t101949 = true := by
  dsimp only [t101949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141346_ok,t141347_ok,t141348_ok,t141349_ok]
  decide +kernel
def t101948 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t101948_ok : checkTreeNode 11 72 10 [5,1,0,0,3,9,4,7,8,2] [] [] t101948 = true := by
  decide +kernel
def t101947 : CertTree := (.advance 8 10 t141345)
theorem t101947_ok : checkTreeNode 11 72 10 [5,1,0,9,3,0,4,7,8,2] [] [] t101947 = true := by
  dsimp only [t101947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141345_ok]
  decide +kernel
def t101946 : CertTree := (.conflictDup 1 3 8 10)
theorem t101946_ok : checkTreeNode 11 72 10 [5,1,9,0,3,0,4,7,8,2] [] [] t101946 = true := by
  decide +kernel
def t101945 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t101945_ok : checkTreeNode 11 72 10 [5,1,0,0,3,0,4,7,8,2] [9] [] t101945 = true := by
  decide +kernel
def t101944 : CertTree := (.branch false t141341 [(3,t141342),(5,t141343),(8,t141344)])
theorem t101944_ok : checkTreeNode 11 72 10 [5,1,8,0,3,0,4,7,0,2] [] [] t101944 = true := by
  dsimp only [t101944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141341_ok,t141342_ok,t141343_ok,t141344_ok]
  decide +kernel
def t101943 : CertTree := (.conflictDup 5 7 8 10)
theorem t101943_ok : checkTreeNode 11 72 10 [5,1,0,0,3,7,4,8,9,2] [] [] t101943 = true := by
  decide +kernel
def t101942 : CertTree := (.conflictDup 3 5 6 8)
theorem t101942_ok : checkTreeNode 11 72 10 [5,1,0,9,3,7,4,8,0,2] [] [] t101942 = true := by
  decide +kernel
def t101941 : CertTree := (.conflictDup 1 3 4 6)
theorem t101941_ok : checkTreeNode 11 72 10 [5,1,9,0,3,7,4,8,0,2] [] [] t101941 = true := by
  decide +kernel
def t101940 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101940_ok : checkTreeNode 11 72 10 [5,1,0,0,3,7,4,8,0,2] [9] [] t101940 = true := by
  decide +kernel
def t101939 : CertTree := (.advance 3 5 t141340)
theorem t101939_ok : checkTreeNode 11 72 10 [5,1,0,7,3,0,4,8,9,2] [] [] t101939 = true := by
  dsimp only [t101939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141340_ok]
  decide +kernel
def t101938 : CertTree := (.conflictDup 4 6 6 8)
theorem t101938_ok : checkTreeNode 11 72 10 [5,1,0,7,3,9,4,8,0,2] [] [] t101938 = true := by
  decide +kernel
def t101937 : CertTree := (.conflictDup 1 3 3 5)
theorem t101937_ok : checkTreeNode 11 72 10 [5,1,9,7,3,0,4,8,0,2] [] [] t101937 = true := by
  decide +kernel
def t101936 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101936_ok : checkTreeNode 11 72 10 [5,1,0,7,3,0,4,8,0,2] [9] [] t101936 = true := by
  decide +kernel
def t101935 : CertTree := (.conflictDup 4 6 8 10)
theorem t101935_ok : checkTreeNode 11 72 10 [5,1,0,7,3,8,4,0,9,2] [] [] t101935 = true := by
  decide +kernel
def t101934 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t101934_ok : checkTreeNode 11 72 10 [5,1,0,7,3,8,4,9,0,2] [] [] t101934 = true := by
  decide +kernel
def t101933 : CertTree := (.conflictDup 0 3 4 7)
theorem t101933_ok : checkTreeNode 11 72 10 [5,1,9,7,3,8,4,0,0,2] [] [] t101933 = true := by
  decide +kernel
def t101932 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t101932_ok : checkTreeNode 11 72 10 [5,1,0,7,3,8,4,0,0,2] [9] [] t101932 = true := by
  decide +kernel
def t101931 : CertTree := (.branch false t141336 [(3,t141337),(5,t141338),(7,t141339)])
theorem t101931_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,4,0,9,2] [] [] t101931 = true := by
  dsimp only [t101931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141336_ok,t141337_ok,t141338_ok,t141339_ok]
  decide +kernel
def t101930 : CertTree := (.conflictDup 0 3 6 8)
theorem t101930_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,4,9,0,2] [] [] t101930 = true := by
  decide +kernel
def t101929 : CertTree := (.conflictDup 0 3 5 7)
theorem t101929_ok : checkTreeNode 11 72 10 [5,1,7,0,3,9,4,0,0,2] [] [] t101929 = true := by
  decide +kernel
def t101928 : CertTree := (.dual 16 [(2,p 0xaaa520e4473143188),(1,p 0x55121071e398a)] [])
theorem t101928_ok : checkTreeNode 11 72 10 [5,1,7,9,3,0,4,0,0,2] [] [] t101928 = true := by
  decide +kernel
def t101927 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t101927_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,4,0,0,2] [9] [] t101927 = true := by
  decide +kernel
def t62954 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t62954_ok : checkTreeNode 11 72 9 [6,1,0,0,3,0,4,5,8,2] [] [] t62954 = true := by
  decide +kernel
def t62953 : CertTree := (.dual 8 [(1,p 0x15292814938f24418818c2),(1,p 0x14948b1c318818c2)] [])
theorem t62953_ok : checkTreeNode 11 72 9 [6,1,0,0,3,8,4,5,0,2] [] [] t62953 = true := by
  decide +kernel
def t62952 : CertTree := (.advance 6 8 t101962)
theorem t62952_ok : checkTreeNode 11 72 9 [6,1,0,8,3,0,4,5,0,2] [] [] t62952 = true := by
  dsimp only [t62952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101962_ok]
  decide +kernel
def t62951 : CertTree := (.conflictDup 1 3 6 8)
theorem t62951_ok : checkTreeNode 11 72 9 [6,1,8,0,3,0,4,5,0,2] [] [] t62951 = true := by
  decide +kernel
def t62950 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62950_ok : checkTreeNode 11 72 9 [6,1,0,0,3,0,4,5,0,2] [8] [] t62950 = true := by
  decide +kernel
def t62949 : CertTree := (.branch false t101957 [(2,t101958),(5,t101959),(7,t101960),(8,t101961)])
theorem t62949_ok : checkTreeNode 11 72 9 [6,1,0,5,3,0,4,0,0,2] [] [] t62949 = true := by
  dsimp only [t62949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101957_ok,t101958_ok,t101959_ok,t101960_ok,t101961_ok]
  decide +kernel
def t62948 : CertTree := (.dual 10002 [(1667,p 0x78e628b14830a4107),(2500,p 0xc6305)] [])
theorem t62948_ok : checkTreeNode 11 72 9 [0,1,5,0,3,0,4,8,7,2] [] [] t62948 = true := by
  decide +kernel
def t62947 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830e410b),(1429,p 0x108407),(2143,p 0x3)] [])
theorem t62947_ok : checkTreeNode 11 72 9 [0,1,5,0,3,8,4,0,7,2] [] [] t62947 = true := by
  decide +kernel
def t62946 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62946_ok : checkTreeNode 11 72 9 [0,1,5,8,3,0,4,0,7,2] [] [] t62946 = true := by
  decide +kernel
def t62945 : CertTree := (.conflictDup 0 2 8 10)
theorem t62945_ok : checkTreeNode 11 72 9 [8,1,5,0,3,0,4,0,7,2] [] [] t62945 = true := by
  decide +kernel
def t62944 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t62944_ok : checkTreeNode 11 72 9 [0,1,5,0,3,0,4,0,7,2] [8] [] t62944 = true := by
  decide +kernel
def t62943 : CertTree := (.branch false t101952 [(3,t101953),(5,t101954),(7,t101955),(8,t101956)])
theorem t62943_ok : checkTreeNode 11 72 9 [7,1,5,0,3,0,4,0,0,2] [] [] t62943 = true := by
  dsimp only [t62943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101952_ok,t101953_ok,t101954_ok,t101955_ok,t101956_ok]
  decide +kernel
def t62942 : CertTree := (.advance 8 10 t101951)
theorem t62942_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,4,8,7,2] [] [] t62942 = true := by
  dsimp only [t62942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101951_ok]
  decide +kernel
def t62941 : CertTree := (.advance 8 10 t101950)
theorem t62941_ok : checkTreeNode 11 72 9 [5,1,0,0,3,8,4,0,7,2] [] [] t62941 = true := by
  dsimp only [t62941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101950_ok]
  decide +kernel
def t62940 : CertTree := (.advance 8 10 t101949)
theorem t62940_ok : checkTreeNode 11 72 9 [5,1,0,8,3,0,4,0,7,2] [] [] t62940 = true := by
  dsimp only [t62940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101949_ok]
  decide +kernel
def t62939 : CertTree := (.conflictDup 1 3 8 10)
theorem t62939_ok : checkTreeNode 11 72 9 [5,1,8,0,3,0,4,0,7,2] [] [] t62939 = true := by
  decide +kernel
def t62938 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t62938_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,4,0,7,2] [8] [] t62938 = true := by
  decide +kernel
def t62937 : CertTree := (.branch false t101945 [(2,t101946),(3,t101947),(5,t101948)])
theorem t62937_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,4,7,8,2] [] [] t62937 = true := by
  dsimp only [t62937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101945_ok,t101946_ok,t101947_ok,t101948_ok]
  decide +kernel
def t62936 : CertTree := (.conflictDup 4 6 6 8)
theorem t62936_ok : checkTreeNode 11 72 9 [5,1,0,0,3,8,4,7,0,2] [] [] t62936 = true := by
  decide +kernel
def t62935 : CertTree := (.conflictDup 3 5 6 8)
theorem t62935_ok : checkTreeNode 11 72 9 [5,1,0,8,3,0,4,7,0,2] [] [] t62935 = true := by
  decide +kernel
def t62934 : CertTree := (.advance 1 3 t101944)
theorem t62934_ok : checkTreeNode 11 72 9 [5,1,8,0,3,0,4,7,0,2] [] [] t62934 = true := by
  dsimp only [t62934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101944_ok]
  decide +kernel
def t62933 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62933_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,4,7,0,2] [8] [] t62933 = true := by
  decide +kernel
def t62932 : CertTree := (.conflictDup 4 6 8 10)
theorem t62932_ok : checkTreeNode 11 72 9 [5,1,0,0,3,7,4,0,8,2] [] [] t62932 = true := by
  decide +kernel
def t62931 : CertTree := (.branch false t101940 [(2,t101941),(3,t101942),(8,t101943)])
theorem t62931_ok : checkTreeNode 11 72 9 [5,1,0,0,3,7,4,8,0,2] [] [] t62931 = true := by
  dsimp only [t62931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101940_ok,t101941_ok,t101942_ok,t101943_ok]
  decide +kernel
def t62930 : CertTree := (.conflictDup 3 5 5 7)
theorem t62930_ok : checkTreeNode 11 72 9 [5,1,0,8,3,7,4,0,0,2] [] [] t62930 = true := by
  decide +kernel
def t62929 : CertTree := (.conflictDup 0 3 4 7)
theorem t62929_ok : checkTreeNode 11 72 9 [5,1,8,0,3,7,4,0,0,2] [] [] t62929 = true := by
  decide +kernel
def t62928 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t62928_ok : checkTreeNode 11 72 9 [5,1,0,0,3,7,4,0,0,2] [8] [] t62928 = true := by
  decide +kernel
def t62927 : CertTree := (.conflictDup 3 5 8 10)
theorem t62927_ok : checkTreeNode 11 72 9 [5,1,0,7,3,0,4,0,8,2] [] [] t62927 = true := by
  decide +kernel
def t62926 : CertTree := (.branch false t101936 [(2,t101937),(5,t101938),(8,t101939)])
theorem t62926_ok : checkTreeNode 11 72 9 [5,1,0,7,3,0,4,8,0,2] [] [] t62926 = true := by
  dsimp only [t62926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101936_ok,t101937_ok,t101938_ok,t101939_ok]
  decide +kernel
def t62925 : CertTree := (.branch false t101932 [(2,t101933),(7,t101934),(8,t101935)])
theorem t62925_ok : checkTreeNode 11 72 9 [5,1,0,7,3,8,4,0,0,2] [] [] t62925 = true := by
  dsimp only [t62925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101932_ok,t101933_ok,t101934_ok,t101935_ok]
  decide +kernel
def t62924 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143188),(834,p 0xaaa420e3c73143188),(833,p 0x548420318c)] [])
theorem t62924_ok : checkTreeNode 11 72 9 [5,1,8,7,3,0,4,0,0,2] [] [] t62924 = true := by
  decide +kernel
def t62923 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t62923_ok : checkTreeNode 11 72 9 [5,1,0,7,3,0,4,0,0,2] [8] [] t62923 = true := by
  decide +kernel
def t62922 : CertTree := (.branch false t101927 [(3,t101928),(5,t101929),(7,t101930),(8,t101931)])
theorem t62922_ok : checkTreeNode 11 72 9 [5,1,7,0,3,0,4,0,0,2] [] [] t62922 = true := by
  dsimp only [t62922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101927_ok,t101928_ok,t101929_ok,t101930_ok,t101931_ok]
  decide +kernel
def t32128 : CertTree := (.branch false t62950 [(2,t62951),(3,t62952),(5,t62953),(8,t62954)])
theorem t32128_ok : checkTreeNode 11 72 8 [6,1,0,0,3,0,4,5,0,2] [] [] t32128 = true := by
  dsimp only [t32128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62950_ok,t62951_ok,t62952_ok,t62953_ok,t62954_ok]
  decide +kernel
def t32127 : CertTree := (.advance 3 5 t62949)
theorem t32127_ok : checkTreeNode 11 72 8 [6,1,0,5,3,0,4,0,0,2] [] [] t32127 = true := by
  dsimp only [t32127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62949_ok]
  decide +kernel
def t32126 : CertTree := (.branch false t62944 [(0,t62945),(3,t62946),(5,t62947),(7,t62948)])
theorem t32126_ok : checkTreeNode 11 72 8 [0,1,5,0,3,0,4,0,7,2] [] [] t32126 = true := by
  dsimp only [t32126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62944_ok,t62945_ok,t62946_ok,t62947_ok,t62948_ok]
  decide +kernel
def t32125 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t32125_ok : checkTreeNode 11 72 8 [0,1,5,0,3,0,4,7,0,2] [] [] t32125 = true := by
  decide +kernel
def t32124 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t32124_ok : checkTreeNode 11 72 8 [0,1,5,0,3,7,4,0,0,2] [] [] t32124 = true := by
  decide +kernel
def t32123 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t32123_ok : checkTreeNode 11 72 8 [0,1,5,7,3,0,4,0,0,2] [] [] t32123 = true := by
  decide +kernel
def t32122 : CertTree := (.advance 0 2 t62943)
theorem t32122_ok : checkTreeNode 11 72 8 [7,1,5,0,3,0,4,0,0,2] [] [] t32122 = true := by
  dsimp only [t32122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62943_ok]
  decide +kernel
def t32121 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t32121_ok : checkTreeNode 11 72 8 [0,1,5,0,3,0,4,0,0,2] [7] [] t32121 = true := by
  decide +kernel
def t32120 : CertTree := (.branch false t62938 [(2,t62939),(3,t62940),(5,t62941),(7,t62942)])
theorem t32120_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,4,0,7,2] [] [] t32120 = true := by
  dsimp only [t32120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62938_ok,t62939_ok,t62940_ok,t62941_ok,t62942_ok]
  decide +kernel
def t32119 : CertTree := (.branch false t62933 [(2,t62934),(3,t62935),(5,t62936),(8,t62937)])
theorem t32119_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,4,7,0,2] [] [] t32119 = true := by
  dsimp only [t32119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62933_ok,t62934_ok,t62935_ok,t62936_ok,t62937_ok]
  decide +kernel
def t32118 : CertTree := (.branch false t62928 [(2,t62929),(3,t62930),(7,t62931),(8,t62932)])
theorem t32118_ok : checkTreeNode 11 72 8 [5,1,0,0,3,7,4,0,0,2] [] [] t32118 = true := by
  dsimp only [t32118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62928_ok,t62929_ok,t62930_ok,t62931_ok,t62932_ok]
  decide +kernel
def t32117 : CertTree := (.branch false t62923 [(2,t62924),(5,t62925),(7,t62926),(8,t62927)])
theorem t32117_ok : checkTreeNode 11 72 8 [5,1,0,7,3,0,4,0,0,2] [] [] t32117 = true := by
  dsimp only [t32117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62923_ok,t62924_ok,t62925_ok,t62926_ok,t62927_ok]
  decide +kernel
def t32116 : CertTree := (.advance 1 3 t62922)
theorem t32116_ok : checkTreeNode 11 72 8 [5,1,7,0,3,0,4,0,0,2] [] [] t32116 = true := by
  dsimp only [t32116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62922_ok]
  decide +kernel
def t32115 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t32115_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,4,0,0,2] [7] [] t32115 = true := by
  decide +kernel
def t13527 : CertTree := (.dual 3 [(1,p 0xf18c5163863107)] [])
theorem t13527_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,4,6,5,2] [] [] t13527 = true := by
  decide +kernel
def t13526 : CertTree := (.dual 10000 [(833,p 0x54a41c520c29051e58a3107),(2084,p 0x123863105),(1250,p 0x84205),(833,p 0x3)] [])
theorem t13526_ok : checkTreeNode 11 72 7 [0,1,0,0,3,6,4,0,5,2] [] [] t13526 = true := by
  decide +kernel
def t13525 : CertTree := (.dual 10003 [(1429,p 0x54a41c88e628731058a3107),(2857,p 0x5)] [])
theorem t13525_ok : checkTreeNode 11 72 7 [0,1,0,6,3,0,4,0,5,2] [] [] t13525 = true := by
  decide +kernel
def t13524 : CertTree := (.conflictDup 1 3 8 10)
theorem t13524_ok : checkTreeNode 11 72 7 [0,1,6,0,3,0,4,0,5,2] [] [] t13524 = true := by
  decide +kernel
def t13523 : CertTree := (.conflictDup 0 2 8 10)
theorem t13523_ok : checkTreeNode 11 72 7 [6,1,0,0,3,0,4,0,5,2] [] [] t13523 = true := by
  decide +kernel
def t13522 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t13522_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,4,0,5,2] [6] [] t13522 = true := by
  decide +kernel
def t13521 : CertTree := (.dual 3 [(1,p 0xf18c5163863107)] [])
theorem t13521_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,4,5,6,2] [] [] t13521 = true := by
  decide +kernel
def t13520 : CertTree := (.conflictDup 4 6 6 8)
theorem t13520_ok : checkTreeNode 11 72 7 [0,1,0,0,3,6,4,5,0,2] [] [] t13520 = true := by
  decide +kernel
def t13519 : CertTree := (.conflictDup 3 5 6 8)
theorem t13519_ok : checkTreeNode 11 72 7 [0,1,0,6,3,0,4,5,0,2] [] [] t13519 = true := by
  decide +kernel
def t13518 : CertTree := (.dual 7 [(1,p 0xa94940a49c990628b14830a4109)] [])
theorem t13518_ok : checkTreeNode 11 72 7 [0,1,6,0,3,0,4,5,0,2] [] [] t13518 = true := by
  decide +kernel
def t13517 : CertTree := (.advance 0 2 t32128)
theorem t13517_ok : checkTreeNode 11 72 7 [6,1,0,0,3,0,4,5,0,2] [] [] t13517 = true := by
  dsimp only [t13517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32128_ok]
  decide +kernel
def t13516 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e68a310b),(2,p 0x1529281493911cc51a5883109),(2,p 0xa94940f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t13516_ok : checkTreeNode 11 72 7 [0,1,0,0,3,0,4,5,0,2] [6] [] t13516 = true := by
  decide +kernel
def t13515 : CertTree := (.conflictDup 3 5 8 10)
theorem t13515_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,4,0,6,2] [] [] t13515 = true := by
  decide +kernel
def t13514 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13514_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,4,6,0,2] [] [] t13514 = true := by
  decide +kernel
def t13513 : CertTree := (.dual 10002 [(565,p 0x555290714830a41478e310b),(218,p 0x55529071483084144883107),(521,p 0x1544841c3863107),(783,p 0x149485)] [])
theorem t13513_ok : checkTreeNode 11 72 7 [0,1,0,5,3,6,4,0,0,2] [] [] t13513 = true := by
  decide +kernel
def t13512 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t13512_ok : checkTreeNode 11 72 7 [0,1,6,5,3,0,4,0,0,2] [] [] t13512 = true := by
  decide +kernel
def t13511 : CertTree := (.advance 0 2 t32127)
theorem t13511_ok : checkTreeNode 11 72 7 [6,1,0,5,3,0,4,0,0,2] [] [] t13511 = true := by
  dsimp only [t13511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32127_ok]
  decide +kernel
def t13510 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731068a310b),(2,p 0x1554a41c88e62863105883109),(2,p 0x2a52103c63143863107),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t13510_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,4,0,0,2] [6] [] t13510 = true := by
  decide +kernel
def t13509 : CertTree := (.branch false t32121 [(0,t32122),(3,t32123),(5,t32124),(7,t32125),(8,t32126)])
theorem t13509_ok : checkTreeNode 11 72 7 [0,1,5,0,3,0,4,0,0,2] [] [] t13509 = true := by
  dsimp only [t13509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32121_ok,t32122_ok,t32123_ok,t32124_ok,t32125_ok,t32126_ok]
  decide +kernel
def t13508 : CertTree := (.branch false t32115 [(2,t32116),(3,t32117),(5,t32118),(7,t32119),(8,t32120)])
theorem t13508_ok : checkTreeNode 11 72 7 [5,1,0,0,3,0,4,0,0,2] [] [] t13508 = true := by
  dsimp only [t13508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32115_ok,t32116_ok,t32117_ok,t32118_ok,t32119_ok,t32120_ok]
  decide +kernel
def t4390 : CertTree := (.branch false t13522 [(0,t13523),(2,t13524),(3,t13525),(5,t13526),(7,t13527)])
theorem t4390_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,4,0,5,2] [] [] t4390 = true := by
  dsimp only [t4390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13522_ok,t13523_ok,t13524_ok,t13525_ok,t13526_ok,t13527_ok]
  decide +kernel
def t4389 : CertTree := (.branch false t13516 [(0,t13517),(2,t13518),(3,t13519),(5,t13520),(8,t13521)])
theorem t4389_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,4,5,0,2] [] [] t4389 = true := by
  dsimp only [t4389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13516_ok,t13517_ok,t13518_ok,t13519_ok,t13520_ok,t13521_ok]
  decide +kernel
def t4388 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4388_ok : checkTreeNode 11 72 6 [0,1,0,0,3,5,4,0,0,2] [] [] t4388 = true := by
  decide +kernel
def t4387 : CertTree := (.branch false t13510 [(0,t13511),(2,t13512),(5,t13513),(7,t13514),(8,t13515)])
theorem t4387_ok : checkTreeNode 11 72 6 [0,1,0,5,3,0,4,0,0,2] [] [] t4387 = true := by
  dsimp only [t4387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13510_ok,t13511_ok,t13512_ok,t13513_ok,t13514_ok,t13515_ok]
  decide +kernel
def t4386 : CertTree := (.advance 1 3 t13509)
theorem t4386_ok : checkTreeNode 11 72 6 [0,1,5,0,3,0,4,0,0,2] [] [] t4386 = true := by
  dsimp only [t4386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13509_ok]
  decide +kernel
def t4385 : CertTree := (.advance 0 2 t13508)
theorem t4385_ok : checkTreeNode 11 72 6 [5,1,0,0,3,0,4,0,0,2] [] [] t4385 = true := by
  dsimp only [t4385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13508_ok]
  decide +kernel
def t4384 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t4384_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,4,0,0,2] [5] [] t4384 = true := by
  decide +kernel
def t1101 : CertTree := (.branch false t4384 [(0,t4385),(2,t4386),(3,t4387),(5,t4388),(7,t4389),(8,t4390)])
theorem t1101_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,4,0,0,2] [] [] t1101 = true := by
  dsimp only [t1101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4384_ok,t4385_ok,t4386_ok,t4387_ok,t4388_ok,t4389_ok,t4390_ok]
  decide +kernel
end Pure11L72
