import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229694 : CertTree := (.conflictDup 2 4 7 9)
theorem t229694_ok : checkTreeNode 11 72 17 [3,8,16,1,9,5,7,13,4,2] [] [] t229694 = true := by
  decide +kernel
def t229693 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229693_ok : checkTreeNode 11 72 17 [3,8,0,1,9,5,7,13,4,2] [16] [] t229693 = true := by
  decide +kernel
def t229692 : CertTree := (.conflictDup 5 7 7 9)
theorem t229692_ok : checkTreeNode 11 72 17 [3,5,9,1,11,13,7,16,4,2] [] [] t229692 = true := by
  decide +kernel
def t229691 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229691_ok : checkTreeNode 11 72 17 [3,5,9,1,11,13,7,0,4,2] [16] [] t229691 = true := by
  decide +kernel
def t229690 : CertTree := (.conflictDup 2 5 6 10)
theorem t229690_ok : checkTreeNode 11 72 17 [3,5,16,1,10,7,12,9,4,2] [14] [] t229690 = true := by
  decide +kernel
def t229689 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229689_ok : checkTreeNode 11 72 17 [3,5,0,1,10,7,12,9,4,2] [16,14] [] t229689 = true := by
  decide +kernel
def t228210 : CertTree := (.branch false t229693 [(2,t229694)])
theorem t228210_ok : checkTreeNode 11 72 16 [3,8,0,1,9,5,7,13,4,2] [] [] t228210 = true := by
  dsimp only [t228210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229693_ok,t229694_ok]
  decide +kernel
def t228209 : CertTree := (.branch false t229691 [(7,t229692)])
theorem t228209_ok : checkTreeNode 11 72 16 [3,5,9,1,11,13,7,0,4,2] [] [] t228209 = true := by
  dsimp only [t228209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229691_ok,t229692_ok]
  decide +kernel
def t228208 : CertTree := (.branch false t229689 [(2,t229690)])
theorem t228208_ok : checkTreeNode 11 72 16 [3,5,0,1,10,7,12,9,4,2] [14] [] t228208 = true := by
  dsimp only [t228208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229689_ok,t229690_ok]
  decide +kernel
def t225229 : CertTree := (.advance 3 6 t228210)
theorem t225229_ok : checkTreeNode 11 72 15 [3,8,0,1,9,5,7,13,4,2] [] [] t225229 = true := by
  dsimp only [t225229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228210_ok]
  decide +kernel
def t225228 : CertTree := (.advance 1 4 t228209)
theorem t225228_ok : checkTreeNode 11 72 15 [3,5,9,1,11,13,7,0,4,2] [] [] t225228 = true := by
  dsimp only [t225228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228209_ok]
  decide +kernel
def t225227 : CertTree := (.conflictDup 2 4 7 10)
theorem t225227_ok : checkTreeNode 11 72 15 [3,5,14,1,10,7,12,9,4,2] [] [] t225227 = true := by
  decide +kernel
def t225226 : CertTree := (.advance 7 10 t228208)
theorem t225226_ok : checkTreeNode 11 72 15 [3,5,0,1,10,7,12,9,4,2] [14] [] t225226 = true := by
  dsimp only [t225226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228208_ok]
  decide +kernel
def t218974 : CertTree := (.advance 4 6 t225229)
theorem t218974_ok : checkTreeNode 11 72 14 [3,8,0,1,9,5,7,13,4,2] [] [] t218974 = true := by
  dsimp only [t218974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225229_ok]
  decide +kernel
def t218973 : CertTree := (.conflictDup 1 3 4 7)
theorem t218973_ok : checkTreeNode 11 72 14 [3,8,13,1,9,5,7,0,4,2] [] [] t218973 = true := by
  decide +kernel
def t218972 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218972_ok : checkTreeNode 11 72 14 [3,8,0,1,9,5,7,0,4,2] [13] [] t218972 = true := by
  decide +kernel
def t218971 : CertTree := (.conflictDup 1 3 7 9)
theorem t218971_ok : checkTreeNode 11 72 14 [3,8,9,1,0,5,7,13,4,2] [] [] t218971 = true := by
  decide +kernel
def t218970 : CertTree := (.conflictDup 1 4 4 6)
theorem t218970_ok : checkTreeNode 11 72 14 [3,8,9,1,13,5,7,0,4,2] [] [] t218970 = true := by
  decide +kernel
def t218969 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t218969_ok : checkTreeNode 11 72 14 [3,8,9,1,0,5,7,0,4,2] [13] [] t218969 = true := by
  decide +kernel
def t218968 : CertTree := (.conflictDup 0 3 7 10)
theorem t218968_ok : checkTreeNode 11 72 14 [3,5,11,1,9,0,7,13,4,2] [] [] t218968 = true := by
  decide +kernel
def t218967 : CertTree := (.conflictDup 0 4 5 7)
theorem t218967_ok : checkTreeNode 11 72 14 [3,5,11,1,9,13,7,0,4,2] [] [] t218967 = true := by
  decide +kernel
def t218966 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218966_ok : checkTreeNode 11 72 14 [3,5,11,1,9,0,7,0,4,2] [13] [] t218966 = true := by
  decide +kernel
def t218965 : CertTree := (.conflictDup 0 3 7 9)
theorem t218965_ok : checkTreeNode 11 72 14 [3,5,9,1,11,0,7,13,4,2] [] [] t218965 = true := by
  decide +kernel
def t218964 : CertTree := (.advance 1 3 t225228)
theorem t218964_ok : checkTreeNode 11 72 14 [3,5,9,1,11,13,7,0,4,2] [] [] t218964 = true := by
  dsimp only [t218964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225228_ok]
  decide +kernel
def t218963 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t218963_ok : checkTreeNode 11 72 14 [3,5,9,1,11,0,7,0,4,2] [13] [] t218963 = true := by
  decide +kernel
def t218962 : CertTree := (.branch false t225226 [(2,t225227)])
theorem t218962_ok : checkTreeNode 11 72 14 [3,5,0,1,10,7,12,9,4,2] [] [] t218962 = true := by
  dsimp only [t218962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225226_ok,t225227_ok]
  decide +kernel
def t218961 : CertTree := (.conflictDup 3 6 7 9)
theorem t218961_ok : checkTreeNode 11 72 14 [3,5,0,1,9,7,11,13,4,2] [12] [] t218961 = true := by
  decide +kernel
def t218960 : CertTree := (.conflictDup 1 3 5 7)
theorem t218960_ok : checkTreeNode 11 72 14 [3,5,13,1,9,7,11,0,4,2] [12] [] t218960 = true := by
  decide +kernel
def t218959 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218959_ok : checkTreeNode 11 72 14 [3,5,0,1,9,7,11,0,4,2] [13,12] [] t218959 = true := by
  decide +kernel
def t205255 : CertTree := (.branch false t218972 [(2,t218973),(7,t218974)])
theorem t205255_ok : checkTreeNode 11 72 13 [3,8,0,1,9,5,7,0,4,2] [] [] t205255 = true := by
  dsimp only [t205255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218972_ok,t218973_ok,t218974_ok]
  decide +kernel
def t205254 : CertTree := (.branch false t218969 [(4,t218970),(7,t218971)])
theorem t205254_ok : checkTreeNode 11 72 13 [3,8,9,1,0,5,7,0,4,2] [] [] t205254 = true := by
  dsimp only [t205254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218969_ok,t218970_ok,t218971_ok]
  decide +kernel
def t205253 : CertTree := (.conflictDup 2 5 7 10)
theorem t205253_ok : checkTreeNode 11 72 13 [3,0,7,1,10,5,9,12,4,2] [] [] t205253 = true := by
  decide +kernel
def t205252 : CertTree := (.conflictDup 0 2 4 6)
theorem t205252_ok : checkTreeNode 11 72 13 [3,12,7,1,10,5,9,0,4,2] [] [] t205252 = true := by
  decide +kernel
def t205251 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205251_ok : checkTreeNode 11 72 13 [3,0,7,1,10,5,9,0,4,2] [12] [] t205251 = true := by
  decide +kernel
def t205250 : CertTree := (.conflictDup 5 7 7 9)
theorem t205250_ok : checkTreeNode 11 72 13 [3,0,7,1,9,5,11,12,4,2] [] [] t205250 = true := by
  decide +kernel
def t205249 : CertTree := (.conflictDup 0 2 3 6)
theorem t205249_ok : checkTreeNode 11 72 13 [3,12,7,1,9,5,11,0,4,2] [] [] t205249 = true := by
  decide +kernel
def t205248 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t205248_ok : checkTreeNode 11 72 13 [3,0,7,1,9,5,11,0,4,2] [12] [] t205248 = true := by
  decide +kernel
def t205247 : CertTree := (.conflictDup 5 7 7 10)
theorem t205247_ok : checkTreeNode 11 72 13 [3,7,0,1,8,5,12,11,4,2] [] [] t205247 = true := by
  decide +kernel
def t205246 : CertTree := (.conflictDup 2 4 4 6)
theorem t205246_ok : checkTreeNode 11 72 13 [3,7,12,1,8,5,0,11,4,2] [] [] t205246 = true := by
  decide +kernel
def t205245 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t205245_ok : checkTreeNode 11 72 13 [3,7,0,1,8,5,0,11,4,2] [12] [] t205245 = true := by
  decide +kernel
def t205244 : CertTree := (.conflictDup 5 7 7 9)
theorem t205244_ok : checkTreeNode 11 72 13 [3,7,0,1,8,5,11,12,4,2] [] [] t205244 = true := by
  decide +kernel
def t205243 : CertTree := (.conflictDup 2 4 4 6)
theorem t205243_ok : checkTreeNode 11 72 13 [3,7,12,1,8,5,11,0,4,2] [] [] t205243 = true := by
  decide +kernel
def t205242 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205242_ok : checkTreeNode 11 72 13 [3,7,0,1,8,5,11,0,4,2] [12] [] t205242 = true := by
  decide +kernel
def t205241 : CertTree := (.conflictDup 3 5 7 10)
theorem t205241_ok : checkTreeNode 11 72 13 [3,5,0,1,12,10,9,7,4,2] [] [] t205241 = true := by
  decide +kernel
def t205240 : CertTree := (.conflictDup 2 4 7 10)
theorem t205240_ok : checkTreeNode 11 72 13 [3,5,12,1,0,10,9,7,4,2] [] [] t205240 = true := by
  decide +kernel
def t205239 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t205239_ok : checkTreeNode 11 72 13 [3,5,0,1,0,10,9,7,4,2] [12] [] t205239 = true := by
  decide +kernel
def t205238 : CertTree := (.conflictDup 3 5 7 10)
theorem t205238_ok : checkTreeNode 11 72 13 [3,5,0,1,12,9,10,7,4,2] [] [] t205238 = true := by
  decide +kernel
def t205237 : CertTree := (.conflictDup 2 4 7 10)
theorem t205237_ok : checkTreeNode 11 72 13 [3,5,12,1,0,9,10,7,4,2] [] [] t205237 = true := by
  decide +kernel
def t205236 : CertTree := (.dual 10004 [(78,p 0x26494834618828c2),(310,p 0x1e31482c418820c2),(930,p 0x1a31482c418820c2),(232,p 0x34629020c6),(698,p 0x162948)] [])
theorem t205236_ok : checkTreeNode 11 72 13 [3,5,0,1,0,9,10,7,4,2] [12] [] t205236 = true := by
  decide +kernel
def t205235 : CertTree := (.conflictDup 4 6 6 10)
theorem t205235_ok : checkTreeNode 11 72 13 [3,5,0,1,10,12,7,9,4,2] [] [] t205235 = true := by
  decide +kernel
def t205234 : CertTree := (.conflictDup 2 4 7 9)
theorem t205234_ok : checkTreeNode 11 72 13 [3,5,12,1,10,0,7,9,4,2] [] [] t205234 = true := by
  decide +kernel
def t205233 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t205233_ok : checkTreeNode 11 72 13 [3,5,0,1,10,0,7,9,4,2] [12] [] t205233 = true := by
  decide +kernel
def t205232 : CertTree := (.conflictDup 5 7 7 9)
theorem t205232_ok : checkTreeNode 11 72 13 [3,5,0,1,10,9,7,12,4,2] [] [] t205232 = true := by
  decide +kernel
def t205231 : CertTree := (.conflictDup 0 3 3 6)
theorem t205231_ok : checkTreeNode 11 72 13 [3,5,12,1,10,9,7,0,4,2] [] [] t205231 = true := by
  decide +kernel
def t205230 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t205230_ok : checkTreeNode 11 72 13 [3,5,0,1,10,9,7,0,4,2] [12] [] t205230 = true := by
  decide +kernel
def t205229 : CertTree := (.conflictDup 3 6 6 9)
theorem t205229_ok : checkTreeNode 11 72 13 [3,5,0,1,9,12,7,11,4,2] [] [] t205229 = true := by
  decide +kernel
def t205228 : CertTree := (.conflictDup 1 3 7 10)
theorem t205228_ok : checkTreeNode 11 72 13 [3,5,12,1,9,0,7,11,4,2] [] [] t205228 = true := by
  decide +kernel
def t205227 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t205227_ok : checkTreeNode 11 72 13 [3,5,0,1,9,0,7,11,4,2] [12] [] t205227 = true := by
  decide +kernel
def t205226 : CertTree := (.conflictDup 5 7 7 10)
theorem t205226_ok : checkTreeNode 11 72 13 [3,5,0,1,9,11,7,12,4,2] [] [] t205226 = true := by
  decide +kernel
def t205225 : CertTree := (.conflictDup 1 4 5 7)
theorem t205225_ok : checkTreeNode 11 72 13 [3,5,12,1,9,11,7,0,4,2] [] [] t205225 = true := by
  decide +kernel
def t205224 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t205224_ok : checkTreeNode 11 72 13 [3,5,0,1,9,11,7,0,4,2] [12] [] t205224 = true := by
  decide +kernel
def t205223 : CertTree := (.branch false t218966 [(5,t218967),(7,t218968)])
theorem t205223_ok : checkTreeNode 11 72 13 [3,5,11,1,9,0,7,0,4,2] [] [] t205223 = true := by
  dsimp only [t205223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218966_ok,t218967_ok,t218968_ok]
  decide +kernel
def t205222 : CertTree := (.branch false t218963 [(5,t218964),(7,t218965)])
theorem t205222_ok : checkTreeNode 11 72 13 [3,5,9,1,11,0,7,0,4,2] [] [] t205222 = true := by
  dsimp only [t205222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218963_ok,t218964_ok,t218965_ok]
  decide +kernel
def t205221 : CertTree := (.advance 7 9 t218962)
theorem t205221_ok : checkTreeNode 11 72 13 [3,5,0,1,10,7,12,9,4,2] [] [] t205221 = true := by
  dsimp only [t205221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218962_ok]
  decide +kernel
def t205220 : CertTree := (.conflictDup 2 4 7 9)
theorem t205220_ok : checkTreeNode 11 72 13 [3,5,12,1,10,7,0,9,4,2] [] [] t205220 = true := by
  decide +kernel
def t205219 : CertTree := (.dual 2 [(1,p 0x739c20c6)] [])
theorem t205219_ok : checkTreeNode 11 72 13 [3,5,0,1,10,7,0,9,4,2] [12] [] t205219 = true := by
  decide +kernel
def t205218 : CertTree := (.conflictDup 3 6 7 10)
theorem t205218_ok : checkTreeNode 11 72 13 [3,5,0,1,10,7,9,12,4,2] [] [] t205218 = true := by
  decide +kernel
def t205217 : CertTree := (.conflictDup 1 3 4 6)
theorem t205217_ok : checkTreeNode 11 72 13 [3,5,12,1,10,7,9,0,4,2] [] [] t205217 = true := by
  decide +kernel
def t205216 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t205216_ok : checkTreeNode 11 72 13 [3,5,0,1,10,7,9,0,4,2] [12] [] t205216 = true := by
  decide +kernel
def t205215 : CertTree := (.conflictDup 5 7 7 10)
theorem t205215_ok : checkTreeNode 11 72 13 [3,5,0,1,9,7,11,12,4,2] [] [] t205215 = true := by
  decide +kernel
def t205214 : CertTree := (.conflictDup 1 4 5 7)
theorem t205214_ok : checkTreeNode 11 72 13 [3,5,12,1,9,7,11,0,4,2] [] [] t205214 = true := by
  decide +kernel
def t205213 : CertTree := (.branch false t218959 [(2,t218960),(7,t218961)])
theorem t205213_ok : checkTreeNode 11 72 13 [3,5,0,1,9,7,11,0,4,2] [12] [] t205213 = true := by
  dsimp only [t205213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218959_ok,t218960_ok,t218961_ok]
  decide +kernel
def t180235 : CertTree := (.conflictDup 4 6 7 10)
theorem t180235_ok : checkTreeNode 11 72 12 [3,0,8,1,11,5,7,10,4,2] [] [] t180235 = true := by
  decide +kernel
def t180234 : CertTree := (.conflictDup 0 2 7 9)
theorem t180234_ok : checkTreeNode 11 72 12 [3,11,8,1,0,5,7,10,4,2] [] [] t180234 = true := by
  decide +kernel
def t180233 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180233_ok : checkTreeNode 11 72 12 [3,0,8,1,0,5,7,10,4,2] [11] [] t180233 = true := by
  decide +kernel
def t180232 : CertTree := (.conflictDup 0 4 6 9)
theorem t180232_ok : checkTreeNode 11 72 12 [3,10,8,1,0,5,7,11,4,2] [] [] t180232 = true := by
  decide +kernel
def t180231 : CertTree := (.conflictDup 3 5 5 7)
theorem t180231_ok : checkTreeNode 11 72 12 [3,10,8,1,11,5,7,0,4,2] [] [] t180231 = true := by
  decide +kernel
def t180230 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180230_ok : checkTreeNode 11 72 12 [3,10,8,1,0,5,7,0,4,2] [11] [] t180230 = true := by
  decide +kernel
def t180229 : CertTree := (.advance 5 7 t205255)
theorem t180229_ok : checkTreeNode 11 72 12 [3,8,0,1,9,5,7,0,4,2] [] [] t180229 = true := by
  dsimp only [t180229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205255_ok]
  decide +kernel
def t180228 : CertTree := (.advance 5 7 t205254)
theorem t180228_ok : checkTreeNode 11 72 12 [3,8,9,1,0,5,7,0,4,2] [] [] t180228 = true := by
  dsimp only [t180228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205254_ok]
  decide +kernel
def t180227 : CertTree := (.branch false t205251 [(1,t205252),(7,t205253)])
theorem t180227_ok : checkTreeNode 11 72 12 [3,0,7,1,10,5,9,0,4,2] [] [] t180227 = true := by
  dsimp only [t180227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205251_ok,t205252_ok,t205253_ok]
  decide +kernel
def t180226 : CertTree := (.conflictDup 1 3 7 10)
theorem t180226_ok : checkTreeNode 11 72 12 [3,10,7,1,0,5,9,11,4,2] [] [] t180226 = true := by
  decide +kernel
def t180225 : CertTree := (.conflictDup 1 3 3 6)
theorem t180225_ok : checkTreeNode 11 72 12 [3,10,7,1,11,5,9,0,4,2] [] [] t180225 = true := by
  decide +kernel
def t180224 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180224_ok : checkTreeNode 11 72 12 [3,10,7,1,0,5,9,0,4,2] [11] [] t180224 = true := by
  decide +kernel
def t180223 : CertTree := (.conflictDup 2 5 7 10)
theorem t180223_ok : checkTreeNode 11 72 12 [3,0,7,1,9,5,0,11,4,2] [] [] t180223 = true := by
  decide +kernel
def t180222 : CertTree := (.branch false t205248 [(1,t205249),(7,t205250)])
theorem t180222_ok : checkTreeNode 11 72 12 [3,0,7,1,9,5,11,0,4,2] [] [] t180222 = true := by
  dsimp only [t180222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205248_ok,t205249_ok,t205250_ok]
  decide +kernel
def t180221 : CertTree := (.conflictDup 0 2 4 6)
theorem t180221_ok : checkTreeNode 11 72 12 [3,11,7,1,9,5,0,0,4,2] [] [] t180221 = true := by
  decide +kernel
def t180220 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t180220_ok : checkTreeNode 11 72 12 [3,0,7,1,9,5,0,0,4,2] [11] [] t180220 = true := by
  decide +kernel
def t180219 : CertTree := (.conflictDup 1 4 7 10)
theorem t180219_ok : checkTreeNode 11 72 12 [3,9,7,1,0,5,10,11,4,2] [] [] t180219 = true := by
  decide +kernel
def t180218 : CertTree := (.conflictDup 1 3 4 6)
theorem t180218_ok : checkTreeNode 11 72 12 [3,9,7,1,11,5,10,0,4,2] [] [] t180218 = true := by
  decide +kernel
def t180217 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180217_ok : checkTreeNode 11 72 12 [3,9,7,1,0,5,10,0,4,2] [11] [] t180217 = true := by
  decide +kernel
def t180216 : CertTree := (.branch false t205245 [(2,t205246),(6,t205247)])
theorem t180216_ok : checkTreeNode 11 72 12 [3,7,0,1,8,5,0,11,4,2] [] [] t180216 = true := by
  dsimp only [t180216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205245_ok,t205246_ok,t205247_ok]
  decide +kernel
def t180215 : CertTree := (.branch false t205242 [(2,t205243),(7,t205244)])
theorem t180215_ok : checkTreeNode 11 72 12 [3,7,0,1,8,5,11,0,4,2] [] [] t180215 = true := by
  dsimp only [t180215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205242_ok,t205243_ok,t205244_ok]
  decide +kernel
def t180214 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t180214_ok : checkTreeNode 11 72 12 [3,7,11,1,8,5,0,0,4,2] [] [] t180214 = true := by
  decide +kernel
def t180213 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t180213_ok : checkTreeNode 11 72 12 [3,7,0,1,8,5,0,0,4,2] [11] [] t180213 = true := by
  decide +kernel
def t180212 : CertTree := (.conflictDup 1 3 7 9)
theorem t180212_ok : checkTreeNode 11 72 12 [3,7,8,1,0,5,0,11,4,2] [] [] t180212 = true := by
  decide +kernel
def t180211 : CertTree := (.conflictDup 1 4 5 7)
theorem t180211_ok : checkTreeNode 11 72 12 [3,7,8,1,0,5,11,0,4,2] [] [] t180211 = true := by
  decide +kernel
def t180210 : CertTree := (.conflictDup 1 4 4 6)
theorem t180210_ok : checkTreeNode 11 72 12 [3,7,8,1,11,5,0,0,4,2] [] [] t180210 = true := by
  decide +kernel
def t180209 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t180209_ok : checkTreeNode 11 72 12 [3,7,8,1,0,5,0,0,4,2] [11] [] t180209 = true := by
  decide +kernel
def t180208 : CertTree := (.branch false t205239 [(2,t205240),(4,t205241)])
theorem t180208_ok : checkTreeNode 11 72 12 [3,5,0,1,0,10,9,7,4,2] [] [] t180208 = true := by
  dsimp only [t180208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205239_ok,t205240_ok,t205241_ok]
  decide +kernel
def t180207 : CertTree := (.branch false t205236 [(2,t205237),(4,t205238)])
theorem t180207_ok : checkTreeNode 11 72 12 [3,5,0,1,0,9,10,7,4,2] [] [] t180207 = true := by
  dsimp only [t180207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205236_ok,t205237_ok,t205238_ok]
  decide +kernel
def t180206 : CertTree := (.conflictDup 3 6 6 10)
theorem t180206_ok : checkTreeNode 11 72 12 [3,5,0,1,11,10,7,9,4,2] [] [] t180206 = true := by
  decide +kernel
def t180205 : CertTree := (.conflictDup 0 4 6 9)
theorem t180205_ok : checkTreeNode 11 72 12 [3,5,11,1,0,10,7,9,4,2] [] [] t180205 = true := by
  decide +kernel
def t180204 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t180204_ok : checkTreeNode 11 72 12 [3,5,0,1,0,10,7,9,4,2] [11] [] t180204 = true := by
  decide +kernel
def t180203 : CertTree := (.branch false t205233 [(2,t205234),(5,t205235)])
theorem t180203_ok : checkTreeNode 11 72 12 [3,5,0,1,10,0,7,9,4,2] [] [] t180203 = true := by
  dsimp only [t180203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205233_ok,t205234_ok,t205235_ok]
  decide +kernel
def t180202 : CertTree := (.branch false t205230 [(2,t205231),(7,t205232)])
theorem t180202_ok : checkTreeNode 11 72 12 [3,5,0,1,10,9,7,0,4,2] [] [] t180202 = true := by
  dsimp only [t180202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205230_ok,t205231_ok,t205232_ok]
  decide +kernel
def t180201 : CertTree := (.branch false t205227 [(2,t205228),(5,t205229)])
theorem t180201_ok : checkTreeNode 11 72 12 [3,5,0,1,9,0,7,11,4,2] [] [] t180201 = true := by
  dsimp only [t180201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205227_ok,t205228_ok,t205229_ok]
  decide +kernel
def t180200 : CertTree := (.branch false t205224 [(2,t205225),(7,t205226)])
theorem t180200_ok : checkTreeNode 11 72 12 [3,5,0,1,9,11,7,0,4,2] [] [] t180200 = true := by
  dsimp only [t180200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205224_ok,t205225_ok,t205226_ok]
  decide +kernel
def t180199 : CertTree := (.advance 2 4 t205223)
theorem t180199_ok : checkTreeNode 11 72 12 [3,5,11,1,9,0,7,0,4,2] [] [] t180199 = true := by
  dsimp only [t180199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205223_ok]
  decide +kernel
def t180198 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180198_ok : checkTreeNode 11 72 12 [3,5,0,1,9,0,7,0,4,2] [11] [] t180198 = true := by
  decide +kernel
def t180197 : CertTree := (.conflictDup 0 3 7 10)
theorem t180197_ok : checkTreeNode 11 72 12 [3,5,9,1,0,0,7,11,4,2] [] [] t180197 = true := by
  decide +kernel
def t180196 : CertTree := (.conflictDup 0 4 5 7)
theorem t180196_ok : checkTreeNode 11 72 12 [3,5,9,1,0,11,7,0,4,2] [] [] t180196 = true := by
  decide +kernel
def t180195 : CertTree := (.advance 3 5 t205222)
theorem t180195_ok : checkTreeNode 11 72 12 [3,5,9,1,11,0,7,0,4,2] [] [] t180195 = true := by
  dsimp only [t180195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205222_ok]
  decide +kernel
def t180194 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t180194_ok : checkTreeNode 11 72 12 [3,5,9,1,0,0,7,0,4,2] [11] [] t180194 = true := by
  decide +kernel
def t180193 : CertTree := (.conflictDup 3 6 6 8)
theorem t180193_ok : checkTreeNode 11 72 12 [3,5,0,1,11,7,10,9,4,2] [] [] t180193 = true := by
  decide +kernel
def t180192 : CertTree := (.conflictDup 0 3 6 8)
theorem t180192_ok : checkTreeNode 11 72 12 [3,5,11,1,0,7,10,9,4,2] [] [] t180192 = true := by
  decide +kernel
def t180191 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t180191_ok : checkTreeNode 11 72 12 [3,5,0,1,0,7,10,9,4,2] [11] [] t180191 = true := by
  decide +kernel
def t180190 : CertTree := (.branch false t205219 [(2,t205220),(6,t205221)])
theorem t180190_ok : checkTreeNode 11 72 12 [3,5,0,1,10,7,0,9,4,2] [] [] t180190 = true := by
  dsimp only [t180190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205219_ok,t205220_ok,t205221_ok]
  decide +kernel
def t180189 : CertTree := (.branch false t205216 [(2,t205217),(7,t205218)])
theorem t180189_ok : checkTreeNode 11 72 12 [3,5,0,1,10,7,9,0,4,2] [] [] t180189 = true := by
  dsimp only [t180189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205216_ok,t205217_ok,t205218_ok]
  decide +kernel
def t180188 : CertTree := (.conflictDup 3 6 7 10)
theorem t180188_ok : checkTreeNode 11 72 12 [3,5,0,1,9,7,0,11,4,2] [] [] t180188 = true := by
  decide +kernel
def t180187 : CertTree := (.branch false t205213 [(2,t205214),(7,t205215)])
theorem t180187_ok : checkTreeNode 11 72 12 [3,5,0,1,9,7,11,0,4,2] [] [] t180187 = true := by
  dsimp only [t180187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205213_ok,t205214_ok,t205215_ok]
  decide +kernel
def t180186 : CertTree := (.conflictDup 1 3 4 6)
theorem t180186_ok : checkTreeNode 11 72 12 [3,5,11,1,9,7,0,0,4,2] [] [] t180186 = true := by
  decide +kernel
def t180185 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t180185_ok : checkTreeNode 11 72 12 [3,5,0,1,9,7,0,0,4,2] [11] [] t180185 = true := by
  decide +kernel
def t180184 : CertTree := (.conflictDup 0 3 7 10)
theorem t180184_ok : checkTreeNode 11 72 12 [3,5,9,1,0,7,0,11,4,2] [] [] t180184 = true := by
  decide +kernel
def t180183 : CertTree := (.conflictDup 0 4 5 7)
theorem t180183_ok : checkTreeNode 11 72 12 [3,5,9,1,0,7,11,0,4,2] [] [] t180183 = true := by
  decide +kernel
def t180182 : CertTree := (.conflictDup 0 4 4 6)
theorem t180182_ok : checkTreeNode 11 72 12 [3,5,9,1,11,7,0,0,4,2] [] [] t180182 = true := by
  decide +kernel
def t180181 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t180181_ok : checkTreeNode 11 72 12 [3,5,9,1,0,7,0,0,4,2] [11] [] t180181 = true := by
  decide +kernel
def t146552 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t146552_ok : checkTreeNode 11 72 11 [3,0,8,1,0,5,10,7,4,2] [] [] t146552 = true := by
  decide +kernel
def t146551 : CertTree := (.conflictDup 3 5 7 9)
theorem t146551_ok : checkTreeNode 11 72 11 [3,0,8,1,10,5,0,7,4,2] [] [] t146551 = true := by
  decide +kernel
def t146550 : CertTree := (.conflictDup 0 2 7 10)
theorem t146550_ok : checkTreeNode 11 72 11 [3,10,8,1,0,5,0,7,4,2] [] [] t146550 = true := by
  decide +kernel
def t146549 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146549_ok : checkTreeNode 11 72 11 [3,0,8,1,0,5,0,7,4,2] [10] [] t146549 = true := by
  decide +kernel
def t146548 : CertTree := (.conflictDup 3 6 7 9)
theorem t146548_ok : checkTreeNode 11 72 11 [3,0,0,1,8,5,7,10,4,2] [] [] t146548 = true := by
  decide +kernel
def t146547 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146547_ok : checkTreeNode 11 72 11 [3,0,10,1,8,5,7,0,4,2] [] [] t146547 = true := by
  decide +kernel
def t146546 : CertTree := (.conflictDup 0 2 4 6)
theorem t146546_ok : checkTreeNode 11 72 11 [3,10,0,1,8,5,7,0,4,2] [] [] t146546 = true := by
  decide +kernel
def t146545 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146545_ok : checkTreeNode 11 72 11 [3,0,0,1,8,5,7,0,4,2] [10] [] t146545 = true := by
  decide +kernel
def t146544 : CertTree := (.branch false t180233 [(1,t180234),(4,t180235)])
theorem t146544_ok : checkTreeNode 11 72 11 [3,0,8,1,0,5,7,10,4,2] [] [] t146544 = true := by
  dsimp only [t146544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180233_ok,t180234_ok,t180235_ok]
  decide +kernel
def t146543 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t146543_ok : checkTreeNode 11 72 11 [3,0,8,1,10,5,7,0,4,2] [] [] t146543 = true := by
  decide +kernel
def t146542 : CertTree := (.branch false t180230 [(4,t180231),(7,t180232)])
theorem t146542_ok : checkTreeNode 11 72 11 [3,10,8,1,0,5,7,0,4,2] [] [] t146542 = true := by
  dsimp only [t146542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180230_ok,t180231_ok,t180232_ok]
  decide +kernel
def t146541 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146541_ok : checkTreeNode 11 72 11 [3,0,8,1,0,5,7,0,4,2] [10] [] t146541 = true := by
  decide +kernel
def t146540 : CertTree := (.conflictDup 4 6 7 10)
theorem t146540_ok : checkTreeNode 11 72 11 [3,8,0,1,10,5,7,9,4,2] [] [] t146540 = true := by
  decide +kernel
def t146539 : CertTree := (.conflictDup 0 4 6 10)
theorem t146539_ok : checkTreeNode 11 72 11 [3,8,10,1,0,5,7,9,4,2] [] [] t146539 = true := by
  decide +kernel
def t146538 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t146538_ok : checkTreeNode 11 72 11 [3,8,0,1,0,5,7,9,4,2] [10] [] t146538 = true := by
  decide +kernel
def t146537 : CertTree := (.advance 0 2 t180229)
theorem t146537_ok : checkTreeNode 11 72 11 [3,8,0,1,9,5,7,0,4,2] [] [] t146537 = true := by
  dsimp only [t146537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180229_ok]
  decide +kernel
def t146536 : CertTree := (.advance 0 2 t180228)
theorem t146536_ok : checkTreeNode 11 72 11 [3,8,9,1,0,5,7,0,4,2] [] [] t146536 = true := by
  dsimp only [t146536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180228_ok]
  decide +kernel
def t146535 : CertTree := (.conflictDup 5 7 7 9)
theorem t146535_ok : checkTreeNode 11 72 11 [3,0,0,1,7,5,9,10,4,2] [] [] t146535 = true := by
  decide +kernel
def t146534 : CertTree := (.dual 9999 [(667,p 0x2a520e2506162082),(666,p 0x2a520e2106122082),(1334,p 0x1084)] [])
theorem t146534_ok : checkTreeNode 11 72 11 [3,0,10,1,7,5,9,0,4,2] [] [] t146534 = true := by
  decide +kernel
def t146533 : CertTree := (.conflictDup 0 2 3 6)
theorem t146533_ok : checkTreeNode 11 72 11 [3,10,0,1,7,5,9,0,4,2] [] [] t146533 = true := by
  decide +kernel
def t146532 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146532_ok : checkTreeNode 11 72 11 [3,0,0,1,7,5,9,0,4,2] [10] [] t146532 = true := by
  decide +kernel
def t146531 : CertTree := (.conflictDup 5 7 7 10)
theorem t146531_ok : checkTreeNode 11 72 11 [3,0,7,1,0,5,10,9,4,2] [] [] t146531 = true := by
  decide +kernel
def t146530 : CertTree := (.conflictDup 4 6 7 10)
theorem t146530_ok : checkTreeNode 11 72 11 [3,0,7,1,10,5,0,9,4,2] [] [] t146530 = true := by
  decide +kernel
def t146529 : CertTree := (.conflictDup 0 2 7 9)
theorem t146529_ok : checkTreeNode 11 72 11 [3,10,7,1,0,5,0,9,4,2] [] [] t146529 = true := by
  decide +kernel
def t146528 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146528_ok : checkTreeNode 11 72 11 [3,0,7,1,0,5,0,9,4,2] [10] [] t146528 = true := by
  decide +kernel
def t146527 : CertTree := (.conflictDup 5 7 7 9)
theorem t146527_ok : checkTreeNode 11 72 11 [3,0,7,1,0,5,9,10,4,2] [] [] t146527 = true := by
  decide +kernel
def t146526 : CertTree := (.advance 3 5 t180227)
theorem t146526_ok : checkTreeNode 11 72 11 [3,0,7,1,10,5,9,0,4,2] [] [] t146526 = true := by
  dsimp only [t146526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180227_ok]
  decide +kernel
def t146525 : CertTree := (.branch false t180224 [(4,t180225),(7,t180226)])
theorem t146525_ok : checkTreeNode 11 72 11 [3,10,7,1,0,5,9,0,4,2] [] [] t146525 = true := by
  dsimp only [t146525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180224_ok,t180225_ok,t180226_ok]
  decide +kernel
def t146524 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146524_ok : checkTreeNode 11 72 11 [3,0,7,1,0,5,9,0,4,2] [10] [] t146524 = true := by
  decide +kernel
def t146523 : CertTree := (.branch false t180220 [(1,t180221),(6,t180222),(7,t180223)])
theorem t146523_ok : checkTreeNode 11 72 11 [3,0,7,1,9,5,0,0,4,2] [] [] t146523 = true := by
  dsimp only [t146523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180220_ok,t180221_ok,t180222_ok,t180223_ok]
  decide +kernel
def t146522 : CertTree := (.conflictDup 1 3 7 10)
theorem t146522_ok : checkTreeNode 11 72 11 [3,9,7,1,0,5,0,10,4,2] [] [] t146522 = true := by
  decide +kernel
def t146521 : CertTree := (.branch false t180217 [(4,t180218),(7,t180219)])
theorem t146521_ok : checkTreeNode 11 72 11 [3,9,7,1,0,5,10,0,4,2] [] [] t146521 = true := by
  dsimp only [t146521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180217_ok,t180218_ok,t180219_ok]
  decide +kernel
def t146520 : CertTree := (.conflictDup 1 3 3 6)
theorem t146520_ok : checkTreeNode 11 72 11 [3,9,7,1,10,5,0,0,4,2] [] [] t146520 = true := by
  decide +kernel
def t146519 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146519_ok : checkTreeNode 11 72 11 [3,9,7,1,0,5,0,0,4,2] [10] [] t146519 = true := by
  decide +kernel
def t146518 : CertTree := (.branch false t180213 [(2,t180214),(6,t180215),(7,t180216)])
theorem t146518_ok : checkTreeNode 11 72 11 [3,7,0,1,8,5,0,0,4,2] [] [] t146518 = true := by
  dsimp only [t146518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180213_ok,t180214_ok,t180215_ok,t180216_ok]
  decide +kernel
def t146517 : CertTree := (.branch false t180209 [(4,t180210),(6,t180211),(7,t180212)])
theorem t146517_ok : checkTreeNode 11 72 11 [3,7,8,1,0,5,0,0,4,2] [] [] t146517 = true := by
  dsimp only [t146517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180209_ok,t180210_ok,t180211_ok,t180212_ok]
  decide +kernel
def t146516 : CertTree := (.advance 7 9 t180208)
theorem t146516_ok : checkTreeNode 11 72 11 [3,5,0,1,0,10,9,7,4,2] [] [] t146516 = true := by
  dsimp only [t146516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180208_ok]
  decide +kernel
def t146515 : CertTree := (.conflictDup 3 5 7 9)
theorem t146515_ok : checkTreeNode 11 72 11 [3,5,0,1,10,0,9,7,4,2] [] [] t146515 = true := by
  decide +kernel
def t146514 : CertTree := (.conflictDup 2 4 7 9)
theorem t146514_ok : checkTreeNode 11 72 11 [3,5,10,1,0,0,9,7,4,2] [] [] t146514 = true := by
  decide +kernel
def t146513 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t146513_ok : checkTreeNode 11 72 11 [3,5,0,1,0,0,9,7,4,2] [10] [] t146513 = true := by
  decide +kernel
def t146512 : CertTree := (.advance 7 9 t180207)
theorem t146512_ok : checkTreeNode 11 72 11 [3,5,0,1,0,9,10,7,4,2] [] [] t146512 = true := by
  dsimp only [t146512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180207_ok]
  decide +kernel
def t146511 : CertTree := (.conflictDup 3 5 7 9)
theorem t146511_ok : checkTreeNode 11 72 11 [3,5,0,1,10,9,0,7,4,2] [] [] t146511 = true := by
  decide +kernel
def t146510 : CertTree := (.conflictDup 2 4 7 9)
theorem t146510_ok : checkTreeNode 11 72 11 [3,5,10,1,0,9,0,7,4,2] [] [] t146510 = true := by
  decide +kernel
def t146509 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146509_ok : checkTreeNode 11 72 11 [3,5,0,1,0,9,0,7,4,2] [10] [] t146509 = true := by
  decide +kernel
def t146508 : CertTree := (.branch false t180204 [(2,t180205),(4,t180206)])
theorem t146508_ok : checkTreeNode 11 72 11 [3,5,0,1,0,10,7,9,4,2] [] [] t146508 = true := by
  dsimp only [t146508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180204_ok,t180205_ok,t180206_ok]
  decide +kernel
def t146507 : CertTree := (.advance 3 5 t180203)
theorem t146507_ok : checkTreeNode 11 72 11 [3,5,0,1,10,0,7,9,4,2] [] [] t146507 = true := by
  dsimp only [t146507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180203_ok]
  decide +kernel
def t146506 : CertTree := (.conflictDup 1 3 7 10)
theorem t146506_ok : checkTreeNode 11 72 11 [3,5,10,1,0,0,7,9,4,2] [] [] t146506 = true := by
  decide +kernel
def t146505 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t146505_ok : checkTreeNode 11 72 11 [3,5,0,1,0,0,7,9,4,2] [10] [] t146505 = true := by
  decide +kernel
def t146504 : CertTree := (.conflictDup 5 7 7 10)
theorem t146504_ok : checkTreeNode 11 72 11 [3,5,0,1,0,9,7,10,4,2] [] [] t146504 = true := by
  decide +kernel
def t146503 : CertTree := (.advance 3 5 t180202)
theorem t146503_ok : checkTreeNode 11 72 11 [3,5,0,1,10,9,7,0,4,2] [] [] t146503 = true := by
  dsimp only [t146503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180202_ok]
  decide +kernel
def t146502 : CertTree := (.conflictDup 1 4 5 7)
theorem t146502_ok : checkTreeNode 11 72 11 [3,5,10,1,0,9,7,0,4,2] [] [] t146502 = true := by
  decide +kernel
def t146501 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t146501_ok : checkTreeNode 11 72 11 [3,5,0,1,0,9,7,0,4,2] [10] [] t146501 = true := by
  decide +kernel
def t146500 : CertTree := (.branch false t180198 [(2,t180199),(5,t180200),(7,t180201)])
theorem t146500_ok : checkTreeNode 11 72 11 [3,5,0,1,9,0,7,0,4,2] [] [] t146500 = true := by
  dsimp only [t146500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180198_ok,t180199_ok,t180200_ok,t180201_ok]
  decide +kernel
def t146499 : CertTree := (.branch false t180194 [(4,t180195),(5,t180196),(7,t180197)])
theorem t146499_ok : checkTreeNode 11 72 11 [3,5,9,1,0,0,7,0,4,2] [] [] t146499 = true := by
  dsimp only [t146499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180194_ok,t180195_ok,t180196_ok,t180197_ok]
  decide +kernel
def t146498 : CertTree := (.branch false t180191 [(2,t180192),(4,t180193)])
theorem t146498_ok : checkTreeNode 11 72 11 [3,5,0,1,0,7,10,9,4,2] [] [] t146498 = true := by
  dsimp only [t146498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180191_ok,t180192_ok,t180193_ok]
  decide +kernel
def t146497 : CertTree := (.advance 3 5 t180190)
theorem t146497_ok : checkTreeNode 11 72 11 [3,5,0,1,10,7,0,9,4,2] [] [] t146497 = true := by
  dsimp only [t146497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180190_ok]
  decide +kernel
def t146496 : CertTree := (.conflictDup 1 3 7 10)
theorem t146496_ok : checkTreeNode 11 72 11 [3,5,10,1,0,7,0,9,4,2] [] [] t146496 = true := by
  decide +kernel
def t146495 : CertTree := (.dual 11 [(1,p 0x1520e61e39482c418820c2),(1,p 0x88e730d18a41220c4)] [])
theorem t146495_ok : checkTreeNode 11 72 11 [3,5,0,1,0,7,0,9,4,2] [10] [] t146495 = true := by
  decide +kernel
def t146494 : CertTree := (.conflictDup 5 7 7 10)
theorem t146494_ok : checkTreeNode 11 72 11 [3,5,0,1,0,7,9,10,4,2] [] [] t146494 = true := by
  decide +kernel
def t146493 : CertTree := (.advance 3 5 t180189)
theorem t146493_ok : checkTreeNode 11 72 11 [3,5,0,1,10,7,9,0,4,2] [] [] t146493 = true := by
  dsimp only [t146493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180189_ok]
  decide +kernel
def t146492 : CertTree := (.conflictDup 1 4 5 7)
theorem t146492_ok : checkTreeNode 11 72 11 [3,5,10,1,0,7,9,0,4,2] [] [] t146492 = true := by
  decide +kernel
def t146491 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t146491_ok : checkTreeNode 11 72 11 [3,5,0,1,0,7,9,0,4,2] [10] [] t146491 = true := by
  decide +kernel
def t146490 : CertTree := (.branch false t180185 [(2,t180186),(6,t180187),(7,t180188)])
theorem t146490_ok : checkTreeNode 11 72 11 [3,5,0,1,9,7,0,0,4,2] [] [] t146490 = true := by
  dsimp only [t146490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180185_ok,t180186_ok,t180187_ok,t180188_ok]
  decide +kernel
def t146489 : CertTree := (.branch false t180181 [(4,t180182),(6,t180183),(7,t180184)])
theorem t146489_ok : checkTreeNode 11 72 11 [3,5,9,1,0,7,0,0,4,2] [] [] t146489 = true := by
  dsimp only [t146489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180181_ok,t180182_ok,t180183_ok,t180184_ok]
  decide +kernel
def t107365 : CertTree := (.branch false t146549 [(1,t146550),(4,t146551),(6,t146552)])
theorem t107365_ok : checkTreeNode 11 72 10 [3,0,8,1,0,5,0,7,4,2] [] [] t107365 = true := by
  dsimp only [t107365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146549_ok,t146550_ok,t146551_ok,t146552_ok]
  decide +kernel
def t107364 : CertTree := (.branch false t146545 [(1,t146546),(2,t146547),(7,t146548)])
theorem t107364_ok : checkTreeNode 11 72 10 [3,0,0,1,8,5,7,0,4,2] [] [] t107364 = true := by
  dsimp only [t107364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146545_ok,t146546_ok,t146547_ok,t146548_ok]
  decide +kernel
def t107363 : CertTree := (.branch false t146541 [(1,t146542),(4,t146543),(7,t146544)])
theorem t107363_ok : checkTreeNode 11 72 10 [3,0,8,1,0,5,7,0,4,2] [] [] t107363 = true := by
  dsimp only [t107363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146541_ok,t146542_ok,t146543_ok,t146544_ok]
  decide +kernel
def t107362 : CertTree := (.branch false t146538 [(2,t146539),(4,t146540)])
theorem t107362_ok : checkTreeNode 11 72 10 [3,8,0,1,0,5,7,9,4,2] [] [] t107362 = true := by
  dsimp only [t107362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146538_ok,t146539_ok,t146540_ok]
  decide +kernel
def t107361 : CertTree := (.advance 3 5 t146537)
theorem t107361_ok : checkTreeNode 11 72 10 [3,8,0,1,9,5,7,0,4,2] [] [] t107361 = true := by
  dsimp only [t107361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146537_ok]
  decide +kernel
def t107360 : CertTree := (.advance 2 4 t146536)
theorem t107360_ok : checkTreeNode 11 72 10 [3,8,9,1,0,5,7,0,4,2] [] [] t107360 = true := by
  dsimp only [t107360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146536_ok]
  decide +kernel
def t107359 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107359_ok : checkTreeNode 11 72 10 [3,8,0,1,0,5,7,0,4,2] [9] [] t107359 = true := by
  decide +kernel
def t107358 : CertTree := (.conflictDup 3 6 7 9)
theorem t107358_ok : checkTreeNode 11 72 10 [3,0,0,1,7,5,0,9,4,2] [] [] t107358 = true := by
  decide +kernel
def t107357 : CertTree := (.branch false t146532 [(1,t146533),(2,t146534),(7,t146535)])
theorem t107357_ok : checkTreeNode 11 72 10 [3,0,0,1,7,5,9,0,4,2] [] [] t107357 = true := by
  dsimp only [t107357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146532_ok,t146533_ok,t146534_ok,t146535_ok]
  decide +kernel
def t107356 : CertTree := (.dual 2 [(1,p 0x4cf1ce60a1082)] [])
theorem t107356_ok : checkTreeNode 11 72 10 [3,0,9,1,7,5,0,0,4,2] [] [] t107356 = true := by
  decide +kernel
def t107355 : CertTree := (.conflictDup 0 2 4 6)
theorem t107355_ok : checkTreeNode 11 72 10 [3,9,0,1,7,5,0,0,4,2] [] [] t107355 = true := by
  decide +kernel
def t107354 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t107354_ok : checkTreeNode 11 72 10 [3,0,0,1,7,5,0,0,4,2] [9] [] t107354 = true := by
  decide +kernel
def t107353 : CertTree := (.branch false t146528 [(1,t146529),(4,t146530),(6,t146531)])
theorem t107353_ok : checkTreeNode 11 72 10 [3,0,7,1,0,5,0,9,4,2] [] [] t107353 = true := by
  dsimp only [t107353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146528_ok,t146529_ok,t146530_ok,t146531_ok]
  decide +kernel
def t107352 : CertTree := (.branch false t146524 [(1,t146525),(4,t146526),(7,t146527)])
theorem t107352_ok : checkTreeNode 11 72 10 [3,0,7,1,0,5,9,0,4,2] [] [] t107352 = true := by
  dsimp only [t107352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146524_ok,t146525_ok,t146526_ok,t146527_ok]
  decide +kernel
def t107351 : CertTree := (.advance 3 5 t146523)
theorem t107351_ok : checkTreeNode 11 72 10 [3,0,7,1,9,5,0,0,4,2] [] [] t107351 = true := by
  dsimp only [t107351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146523_ok]
  decide +kernel
def t107350 : CertTree := (.branch false t146519 [(4,t146520),(6,t146521),(7,t146522)])
theorem t107350_ok : checkTreeNode 11 72 10 [3,9,7,1,0,5,0,0,4,2] [] [] t107350 = true := by
  dsimp only [t107350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146519_ok,t146520_ok,t146521_ok,t146522_ok]
  decide +kernel
def t107349 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107349_ok : checkTreeNode 11 72 10 [3,0,7,1,0,5,0,0,4,2] [9] [] t107349 = true := by
  decide +kernel
def t107348 : CertTree := (.conflictDup 5 7 7 10)
theorem t107348_ok : checkTreeNode 11 72 10 [3,7,0,1,0,5,9,8,4,2] [] [] t107348 = true := by
  decide +kernel
def t107347 : CertTree := (.conflictDup 4 6 7 10)
theorem t107347_ok : checkTreeNode 11 72 10 [3,7,0,1,9,5,0,8,4,2] [] [] t107347 = true := by
  decide +kernel
def t107346 : CertTree := (.conflictDup 0 2 2 4)
theorem t107346_ok : checkTreeNode 11 72 10 [3,7,9,1,0,5,0,8,4,2] [] [] t107346 = true := by
  decide +kernel
def t107345 : CertTree := (.dual 9998 [(1034,p 0x1520e61e39482c418820c2),(345,p 0x111ce61a314824418820c2),(345,p 0x1e39cc34629020c6)] [])
theorem t107345_ok : checkTreeNode 11 72 10 [3,7,0,1,0,5,0,8,4,2] [9] [] t107345 = true := by
  decide +kernel
def t107344 : CertTree := (.conflictDup 5 7 7 9)
theorem t107344_ok : checkTreeNode 11 72 10 [3,7,0,1,0,5,8,9,4,2] [] [] t107344 = true := by
  decide +kernel
def t107343 : CertTree := (.conflictDup 0 2 3 5)
theorem t107343_ok : checkTreeNode 11 72 10 [3,7,0,1,9,5,8,0,4,2] [] [] t107343 = true := by
  decide +kernel
def t107342 : CertTree := (.conflictDup 0 2 2 4)
theorem t107342_ok : checkTreeNode 11 72 10 [3,7,9,1,0,5,8,0,4,2] [] [] t107342 = true := by
  decide +kernel
def t107341 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107341_ok : checkTreeNode 11 72 10 [3,7,0,1,0,5,8,0,4,2] [9] [] t107341 = true := by
  decide +kernel
def t107340 : CertTree := (.advance 0 2 t146518)
theorem t107340_ok : checkTreeNode 11 72 10 [3,7,0,1,8,5,0,0,4,2] [] [] t107340 = true := by
  dsimp only [t107340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146518_ok]
  decide +kernel
def t107339 : CertTree := (.advance 0 2 t146517)
theorem t107339_ok : checkTreeNode 11 72 10 [3,7,8,1,0,5,0,0,4,2] [] [] t107339 = true := by
  dsimp only [t107339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146517_ok]
  decide +kernel
def t107338 : CertTree := (.branch false t146513 [(2,t146514),(4,t146515),(5,t146516)])
theorem t107338_ok : checkTreeNode 11 72 10 [3,5,0,1,0,0,9,7,4,2] [] [] t107338 = true := by
  dsimp only [t107338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146513_ok,t146514_ok,t146515_ok,t146516_ok]
  decide +kernel
def t107337 : CertTree := (.branch false t146509 [(2,t146510),(4,t146511),(6,t146512)])
theorem t107337_ok : checkTreeNode 11 72 10 [3,5,0,1,0,9,0,7,4,2] [] [] t107337 = true := by
  dsimp only [t107337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146509_ok,t146510_ok,t146511_ok,t146512_ok]
  decide +kernel
def t107336 : CertTree := (.dual 2 [(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t107336_ok : checkTreeNode 11 72 10 [3,5,0,1,9,0,0,7,4,2] [] [] t107336 = true := by
  decide +kernel
def t107335 : CertTree := (.dual 10000 [(455,p 0x2a99a3148),(681,p 0x2689a3148),(1591,p 0x2269a2948),(228,p 0x79a314a),(227,p 0x1a294a)] [])
theorem t107335_ok : checkTreeNode 11 72 10 [3,5,9,1,0,0,0,7,4,2] [] [] t107335 = true := by
  decide +kernel
def t107334 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t107334_ok : checkTreeNode 11 72 10 [3,5,0,1,0,0,0,7,4,2] [9] [] t107334 = true := by
  decide +kernel
def t107333 : CertTree := (.branch false t146505 [(2,t146506),(4,t146507),(5,t146508)])
theorem t107333_ok : checkTreeNode 11 72 10 [3,5,0,1,0,0,7,9,4,2] [] [] t107333 = true := by
  dsimp only [t107333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146505_ok,t146506_ok,t146507_ok,t146508_ok]
  decide +kernel
def t107332 : CertTree := (.branch false t146501 [(2,t146502),(4,t146503),(7,t146504)])
theorem t107332_ok : checkTreeNode 11 72 10 [3,5,0,1,0,9,7,0,4,2] [] [] t107332 = true := by
  dsimp only [t107332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146501_ok,t146502_ok,t146503_ok,t146504_ok]
  decide +kernel
def t107331 : CertTree := (.advance 3 5 t146500)
theorem t107331_ok : checkTreeNode 11 72 10 [3,5,0,1,9,0,7,0,4,2] [] [] t107331 = true := by
  dsimp only [t107331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146500_ok]
  decide +kernel
def t107330 : CertTree := (.advance 2 4 t146499)
theorem t107330_ok : checkTreeNode 11 72 10 [3,5,9,1,0,0,7,0,4,2] [] [] t107330 = true := by
  dsimp only [t107330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146499_ok]
  decide +kernel
def t107329 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t107329_ok : checkTreeNode 11 72 10 [3,5,0,1,0,0,7,0,4,2] [9] [] t107329 = true := by
  decide +kernel
def t107328 : CertTree := (.branch false t146495 [(2,t146496),(4,t146497),(6,t146498)])
theorem t107328_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,0,9,4,2] [] [] t107328 = true := by
  dsimp only [t107328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146495_ok,t146496_ok,t146497_ok,t146498_ok]
  decide +kernel
def t107327 : CertTree := (.branch false t146491 [(2,t146492),(4,t146493),(7,t146494)])
theorem t107327_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,9,0,4,2] [] [] t107327 = true := by
  dsimp only [t107327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146491_ok,t146492_ok,t146493_ok,t146494_ok]
  decide +kernel
def t107326 : CertTree := (.advance 3 5 t146490)
theorem t107326_ok : checkTreeNode 11 72 10 [3,5,0,1,9,7,0,0,4,2] [] [] t107326 = true := by
  dsimp only [t107326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146490_ok]
  decide +kernel
def t107325 : CertTree := (.advance 2 4 t146489)
theorem t107325_ok : checkTreeNode 11 72 10 [3,5,9,1,0,7,0,0,4,2] [] [] t107325 = true := by
  dsimp only [t107325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146489_ok]
  decide +kernel
def t107324 : CertTree := (.dual 9998 [(1034,p 0x55520e61e39482c418820c2),(345,p 0x5511ce61a314824418820c2),(345,p 0xa9e39cc34629020c6)] [])
theorem t107324_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,0,0,4,2] [9] [] t107324 = true := by
  decide +kernel
def t67967 : CertTree := (.conflictDup 5 7 7 10)
theorem t67967_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,8,7,4,2] [] [] t67967 = true := by
  decide +kernel
def t67966 : CertTree := (.conflictDup 4 6 7 10)
theorem t67966_ok : checkTreeNode 11 72 9 [3,0,0,1,8,5,0,7,4,2] [] [] t67966 = true := by
  decide +kernel
def t67965 : CertTree := (.advance 2 4 t107365)
theorem t67965_ok : checkTreeNode 11 72 9 [3,0,8,1,0,5,0,7,4,2] [] [] t67965 = true := by
  dsimp only [t67965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107365_ok]
  decide +kernel
def t67964 : CertTree := (.conflictDup 0 2 7 9)
theorem t67964_ok : checkTreeNode 11 72 9 [3,8,0,1,0,5,0,7,4,2] [] [] t67964 = true := by
  decide +kernel
def t67963 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t67963_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,0,7,4,2] [8] [] t67963 = true := by
  decide +kernel
def t67962 : CertTree := (.conflictDup 5 7 7 9)
theorem t67962_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,7,8,4,2] [] [] t67962 = true := by
  decide +kernel
def t67961 : CertTree := (.advance 3 5 t107364)
theorem t67961_ok : checkTreeNode 11 72 9 [3,0,0,1,8,5,7,0,4,2] [] [] t67961 = true := by
  dsimp only [t67961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107364_ok]
  decide +kernel
def t67960 : CertTree := (.advance 2 4 t107363)
theorem t67960_ok : checkTreeNode 11 72 9 [3,0,8,1,0,5,7,0,4,2] [] [] t67960 = true := by
  dsimp only [t67960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107363_ok]
  decide +kernel
def t67959 : CertTree := (.branch false t107359 [(2,t107360),(4,t107361),(7,t107362)])
theorem t67959_ok : checkTreeNode 11 72 9 [3,8,0,1,0,5,7,0,4,2] [] [] t67959 = true := by
  dsimp only [t67959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107359_ok,t107360_ok,t107361_ok,t107362_ok]
  decide +kernel
def t67958 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t67958_ok : checkTreeNode 11 72 9 [3,0,0,1,0,5,7,0,4,2] [8] [] t67958 = true := by
  decide +kernel
def t67957 : CertTree := (.branch false t107354 [(1,t107355),(2,t107356),(6,t107357),(7,t107358)])
theorem t67957_ok : checkTreeNode 11 72 9 [3,0,0,1,7,5,0,0,4,2] [] [] t67957 = true := by
  dsimp only [t67957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107354_ok,t107355_ok,t107356_ok,t107357_ok,t107358_ok]
  decide +kernel
def t67956 : CertTree := (.branch false t107349 [(1,t107350),(4,t107351),(6,t107352),(7,t107353)])
theorem t67956_ok : checkTreeNode 11 72 9 [3,0,7,1,0,5,0,0,4,2] [] [] t67956 = true := by
  dsimp only [t67956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107349_ok,t107350_ok,t107351_ok,t107352_ok,t107353_ok]
  decide +kernel
def t67955 : CertTree := (.branch false t107345 [(2,t107346),(4,t107347),(6,t107348)])
theorem t67955_ok : checkTreeNode 11 72 9 [3,7,0,1,0,5,0,8,4,2] [] [] t67955 = true := by
  dsimp only [t67955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107345_ok,t107346_ok,t107347_ok,t107348_ok]
  decide +kernel
def t67954 : CertTree := (.branch false t107341 [(2,t107342),(4,t107343),(7,t107344)])
theorem t67954_ok : checkTreeNode 11 72 9 [3,7,0,1,0,5,8,0,4,2] [] [] t67954 = true := by
  dsimp only [t67954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107341_ok,t107342_ok,t107343_ok,t107344_ok]
  decide +kernel
def t67953 : CertTree := (.advance 3 5 t107340)
theorem t67953_ok : checkTreeNode 11 72 9 [3,7,0,1,8,5,0,0,4,2] [] [] t67953 = true := by
  dsimp only [t67953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107340_ok]
  decide +kernel
def t67952 : CertTree := (.advance 2 4 t107339)
theorem t67952_ok : checkTreeNode 11 72 9 [3,7,8,1,0,5,0,0,4,2] [] [] t67952 = true := by
  dsimp only [t67952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107339_ok]
  decide +kernel
def t67951 : CertTree := (.dual 10002 [(373,p 0x55528e622394834518828c2),(821,p 0x55520e61e31482c418820c2),(75,p 0x54f1ce61a31482c418820c2),(298,p 0x2108162948)] [])
theorem t67951_ok : checkTreeNode 11 72 9 [3,7,0,1,0,5,0,0,4,2] [8] [] t67951 = true := by
  decide +kernel
def t67950 : CertTree := (.branch false t107334 [(2,t107335),(4,t107336),(5,t107337),(6,t107338)])
theorem t67950_ok : checkTreeNode 11 72 9 [3,5,0,1,0,0,0,7,4,2] [] [] t67950 = true := by
  dsimp only [t67950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107334_ok,t107335_ok,t107336_ok,t107337_ok,t107338_ok]
  decide +kernel
def t67949 : CertTree := (.branch false t107329 [(2,t107330),(4,t107331),(5,t107332),(7,t107333)])
theorem t67949_ok : checkTreeNode 11 72 9 [3,5,0,1,0,0,7,0,4,2] [] [] t67949 = true := by
  dsimp only [t67949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107329_ok,t107330_ok,t107331_ok,t107332_ok,t107333_ok]
  decide +kernel
def t67948 : CertTree := (.branch false t107324 [(2,t107325),(4,t107326),(6,t107327),(7,t107328)])
theorem t67948_ok : checkTreeNode 11 72 9 [3,5,0,1,0,7,0,0,4,2] [] [] t67948 = true := by
  dsimp only [t67948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107324_ok,t107325_ok,t107326_ok,t107327_ok,t107328_ok]
  decide +kernel
def t36384 : CertTree := (.branch false t67963 [(1,t67964),(2,t67965),(4,t67966),(6,t67967)])
theorem t36384_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,0,7,4,2] [] [] t36384 = true := by
  dsimp only [t36384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67963_ok,t67964_ok,t67965_ok,t67966_ok,t67967_ok]
  decide +kernel
def t36383 : CertTree := (.branch false t67958 [(1,t67959),(2,t67960),(4,t67961),(7,t67962)])
theorem t36383_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,7,0,4,2] [] [] t36383 = true := by
  dsimp only [t36383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67958_ok,t67959_ok,t67960_ok,t67961_ok,t67962_ok]
  decide +kernel
def t36382 : CertTree := (.advance 3 5 t67957)
theorem t36382_ok : checkTreeNode 11 72 8 [3,0,0,1,7,5,0,0,4,2] [] [] t36382 = true := by
  dsimp only [t36382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67957_ok]
  decide +kernel
def t36381 : CertTree := (.advance 2 4 t67956)
theorem t36381_ok : checkTreeNode 11 72 8 [3,0,7,1,0,5,0,0,4,2] [] [] t36381 = true := by
  dsimp only [t36381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67956_ok]
  decide +kernel
def t36380 : CertTree := (.branch false t67951 [(2,t67952),(4,t67953),(6,t67954),(7,t67955)])
theorem t36380_ok : checkTreeNode 11 72 8 [3,7,0,1,0,5,0,0,4,2] [] [] t36380 = true := by
  dsimp only [t36380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67951_ok,t67952_ok,t67953_ok,t67954_ok,t67955_ok]
  decide +kernel
def t36379 : CertTree := (.dual 7 [(1,p 0xaaa41cc3c62905922082)] [])
theorem t36379_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,0,0,4,2] [7] [] t36379 = true := by
  decide +kernel
def t36378 : CertTree := (.advance 0 2 t67950)
theorem t36378_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,0,7,4,2] [] [] t36378 = true := by
  dsimp only [t36378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67950_ok]
  decide +kernel
def t36377 : CertTree := (.advance 0 2 t67949)
theorem t36377_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,7,0,4,2] [] [] t36377 = true := by
  dsimp only [t36377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67949_ok]
  decide +kernel
def t36376 : CertTree := (.advance 0 2 t67948)
theorem t36376_ok : checkTreeNode 11 72 8 [3,5,0,1,0,7,0,0,4,2] [] [] t36376 = true := by
  dsimp only [t36376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67948_ok]
  decide +kernel
def t36375 : CertTree := (.conflictDup 0 2 3 5)
theorem t36375_ok : checkTreeNode 11 72 8 [3,5,0,1,7,0,0,0,4,2] [] [] t36375 = true := by
  decide +kernel
def t36374 : CertTree := (.conflictDup 0 2 2 4)
theorem t36374_ok : checkTreeNode 11 72 8 [3,5,7,1,0,0,0,0,4,2] [] [] t36374 = true := by
  decide +kernel
def t36373 : CertTree := (.dual 7 [(1,p 0xaaa89e31482c418820c2)] [])
theorem t36373_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,0,0,4,2] [7] [] t36373 = true := by
  decide +kernel
def t16826 : CertTree := (.branch false t36379 [(1,t36380),(2,t36381),(4,t36382),(6,t36383),(7,t36384)])
theorem t16826_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,0,0,4,2] [] [] t16826 = true := by
  dsimp only [t16826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36379_ok,t36380_ok,t36381_ok,t36382_ok,t36383_ok,t36384_ok]
  decide +kernel
def t16825 : CertTree := (.branch false t36373 [(2,t36374),(4,t36375),(5,t36376),(6,t36377),(7,t36378)])
theorem t16825_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,0,0,4,2] [] [] t16825 = true := by
  dsimp only [t16825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36373_ok,t36374_ok,t36375_ok,t36376_ok,t36377_ok,t36378_ok]
  decide +kernel
def t5941 : CertTree := (.advance 8 10 t16826)
theorem t5941_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,0,0,4,2] [] [] t5941 = true := by
  dsimp only [t5941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16826_ok]
  decide +kernel
def t5940 : CertTree := (.conflictDup 3 5 8 10)
theorem t5940_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,0,0,4,2] [] [] t5940 = true := by
  decide +kernel
def t5939 : CertTree := (.conflictDup 2 4 8 10)
theorem t5939_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,0,0,4,2] [] [] t5939 = true := by
  decide +kernel
def t5938 : CertTree := (.advance 8 10 t16825)
theorem t5938_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,0,0,4,2] [] [] t5938 = true := by
  dsimp only [t5938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16825_ok]
  decide +kernel
end Pure11L72
