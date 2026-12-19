import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229208 : CertTree := (.conflictDup 1 3 6 8)
theorem t229208_ok : checkTreeNode 11 72 17 [1,4,16,10,8,3,14,6,7,2] [12] [] t229208 = true := by
  decide +kernel
def t229207 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229207_ok : checkTreeNode 11 72 17 [1,4,0,10,8,3,14,6,7,2] [16,12] [] t229207 = true := by
  decide +kernel
def t229206 : CertTree := (.conflictDup 1 5 6 10)
theorem t229206_ok : checkTreeNode 11 72 17 [1,4,8,14,7,3,16,6,9,2] [] [] t229206 = true := by
  decide +kernel
def t229205 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t229205_ok : checkTreeNode 11 72 17 [1,4,8,14,7,3,0,6,9,2] [16] [] t229205 = true := by
  decide +kernel
def t227115 : CertTree := (.branch false t229207 [(2,t229208)])
theorem t227115_ok : checkTreeNode 11 72 16 [1,4,0,10,8,3,14,6,7,2] [12] [] t227115 = true := by
  dsimp only [t227115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229207_ok,t229208_ok]
  decide +kernel
def t227114 : CertTree := (.branch false t229205 [(6,t229206)])
theorem t227114_ok : checkTreeNode 11 72 16 [1,4,8,14,7,3,0,6,9,2] [] [] t227114 = true := by
  dsimp only [t227114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229205_ok,t229206_ok]
  decide +kernel
def t223180 : CertTree := (.conflictDup 0 4 6 9)
theorem t223180_ok : checkTreeNode 11 72 15 [1,4,12,10,8,3,14,6,7,2] [] [] t223180 = true := by
  decide +kernel
def t223179 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t223179_ok : checkTreeNode 11 72 15 [1,4,12,10,8,3,0,6,7,2] [14] [] t223179 = true := by
  decide +kernel
def t223178 : CertTree := (.advance 7 10 t227115)
theorem t223178_ok : checkTreeNode 11 72 15 [1,4,0,10,8,3,14,6,7,2] [12] [] t223178 = true := by
  dsimp only [t223178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227115_ok]
  decide +kernel
def t223177 : CertTree := (.conflictDup 1 3 3 5)
theorem t223177_ok : checkTreeNode 11 72 15 [1,4,14,10,8,3,0,6,7,2] [12] [] t223177 = true := by
  decide +kernel
def t223176 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223176_ok : checkTreeNode 11 72 15 [1,4,0,10,8,3,0,6,7,2] [14,12] [] t223176 = true := by
  decide +kernel
def t223175 : CertTree := (.conflictDup 5 7 7 10)
theorem t223175_ok : checkTreeNode 11 72 15 [1,4,8,0,7,3,14,6,9,2] [] [] t223175 = true := by
  decide +kernel
def t223174 : CertTree := (.advance 7 9 t227114)
theorem t223174_ok : checkTreeNode 11 72 15 [1,4,8,14,7,3,0,6,9,2] [] [] t223174 = true := by
  dsimp only [t223174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227114_ok]
  decide +kernel
def t223173 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t223173_ok : checkTreeNode 11 72 15 [1,4,8,0,7,3,0,6,9,2] [14] [] t223173 = true := by
  decide +kernel
def t213839 : CertTree := (.branch false t223179 [(6,t223180)])
theorem t213839_ok : checkTreeNode 11 72 14 [1,4,12,10,8,3,0,6,7,2] [] [] t213839 = true := by
  dsimp only [t213839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223179_ok,t223180_ok]
  decide +kernel
def t213838 : CertTree := (.branch false t223176 [(2,t223177),(6,t223178)])
theorem t213838_ok : checkTreeNode 11 72 14 [1,4,0,10,8,3,0,6,7,2] [12] [] t213838 = true := by
  dsimp only [t213838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223176_ok,t223177_ok,t223178_ok]
  decide +kernel
def t213837 : CertTree := (.branch false t223173 [(3,t223174),(6,t223175)])
theorem t213837_ok : checkTreeNode 11 72 14 [1,4,8,0,7,3,0,6,9,2] [] [] t213837 = true := by
  dsimp only [t213837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223173_ok,t223174_ok,t223175_ok]
  decide +kernel
def t195228 : CertTree := (.conflictDup 4 6 7 10)
theorem t195228_ok : checkTreeNode 11 72 13 [1,4,0,10,12,3,8,6,7,2] [] [] t195228 = true := by
  decide +kernel
def t195227 : CertTree := (.conflictDup 1 4 5 10)
theorem t195227_ok : checkTreeNode 11 72 13 [1,4,12,10,0,3,8,6,7,2] [] [] t195227 = true := by
  decide +kernel
def t195226 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195226_ok : checkTreeNode 11 72 13 [1,4,0,10,0,3,8,6,7,2] [12] [] t195226 = true := by
  decide +kernel
def t195225 : CertTree := (.conflictDup 5 7 7 10)
theorem t195225_ok : checkTreeNode 11 72 13 [1,4,0,10,8,3,12,6,7,2] [] [] t195225 = true := by
  decide +kernel
def t195224 : CertTree := (.advance 7 9 t213839)
theorem t195224_ok : checkTreeNode 11 72 13 [1,4,12,10,8,3,0,6,7,2] [] [] t195224 = true := by
  dsimp only [t195224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213839_ok]
  decide +kernel
def t195223 : CertTree := (.advance 7 9 t213838)
theorem t195223_ok : checkTreeNode 11 72 13 [1,4,0,10,8,3,0,6,7,2] [12] [] t195223 = true := by
  dsimp only [t195223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213838_ok]
  decide +kernel
def t195222 : CertTree := (.conflictDup 5 7 7 10)
theorem t195222_ok : checkTreeNode 11 72 13 [1,4,0,8,11,3,12,6,7,2] [10] [] t195222 = true := by
  decide +kernel
def t195221 : CertTree := (.dual 4 [(2,p 0x1e39cc)] [])
theorem t195221_ok : checkTreeNode 11 72 13 [1,4,12,8,11,3,0,6,7,2] [10] [] t195221 = true := by
  decide +kernel
def t195220 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t195220_ok : checkTreeNode 11 72 13 [1,4,0,8,11,3,0,6,7,2] [12,10] [] t195220 = true := by
  decide +kernel
def t195219 : CertTree := (.conflictDup 3 6 7 10)
theorem t195219_ok : checkTreeNode 11 72 13 [1,4,0,9,8,3,7,6,12,2] [] [] t195219 = true := by
  decide +kernel
def t195218 : CertTree := (.conflictDup 1 3 5 8)
theorem t195218_ok : checkTreeNode 11 72 13 [1,4,12,9,8,3,7,6,0,2] [] [] t195218 = true := by
  decide +kernel
def t195217 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195217_ok : checkTreeNode 11 72 13 [1,4,0,9,8,3,7,6,0,2] [12] [] t195217 = true := by
  decide +kernel
def t195216 : CertTree := (.conflictDup 4 6 7 9)
theorem t195216_ok : checkTreeNode 11 72 13 [1,4,0,8,12,3,7,6,9,2] [] [] t195216 = true := by
  decide +kernel
def t195215 : CertTree := (.conflictDup 0 3 7 10)
theorem t195215_ok : checkTreeNode 11 72 13 [1,4,12,8,0,3,7,6,9,2] [] [] t195215 = true := by
  decide +kernel
def t195214 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195214_ok : checkTreeNode 11 72 13 [1,4,0,8,0,3,7,6,9,2] [12] [] t195214 = true := by
  decide +kernel
def t195213 : CertTree := (.conflictDup 6 8 8 10)
theorem t195213_ok : checkTreeNode 11 72 13 [1,4,0,9,7,3,8,6,12,2] [] [] t195213 = true := by
  decide +kernel
def t195212 : CertTree := (.conflictDup 0 3 5 8)
theorem t195212_ok : checkTreeNode 11 72 13 [1,4,12,9,7,3,8,6,0,2] [] [] t195212 = true := by
  decide +kernel
def t195211 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195211_ok : checkTreeNode 11 72 13 [1,4,0,9,7,3,8,6,0,2] [12] [] t195211 = true := by
  decide +kernel
def t195210 : CertTree := (.advance 0 3 t213837)
theorem t195210_ok : checkTreeNode 11 72 13 [1,4,8,0,7,3,0,6,9,2] [] [] t195210 = true := by
  dsimp only [t195210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213837_ok]
  decide +kernel
def t166449 : CertTree := (.branch false t195226 [(2,t195227),(4,t195228)])
theorem t166449_ok : checkTreeNode 11 72 12 [1,4,0,10,0,3,8,6,7,2] [] [] t166449 = true := by
  dsimp only [t166449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195226_ok,t195227_ok,t195228_ok]
  decide +kernel
def t166448 : CertTree := (.branch false t195223 [(2,t195224),(6,t195225)])
theorem t166448_ok : checkTreeNode 11 72 12 [1,4,0,10,8,3,0,6,7,2] [] [] t166448 = true := by
  dsimp only [t166448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195223_ok,t195224_ok,t195225_ok]
  decide +kernel
def t166447 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t166447_ok : checkTreeNode 11 72 12 [1,4,0,8,0,3,11,6,7,2] [10] [] t166447 = true := by
  decide +kernel
def t166446 : CertTree := (.branch false t195220 [(2,t195221),(6,t195222)])
theorem t166446_ok : checkTreeNode 11 72 12 [1,4,0,8,11,3,0,6,7,2] [10] [] t166446 = true := by
  dsimp only [t166446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195220_ok,t195221_ok,t195222_ok]
  decide +kernel
def t166445 : CertTree := (.conflictDup 1 3 7 10)
theorem t166445_ok : checkTreeNode 11 72 12 [1,4,11,8,0,3,0,6,7,2] [10] [] t166445 = true := by
  decide +kernel
def t166444 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166444_ok : checkTreeNode 11 72 12 [1,4,0,8,0,3,0,6,7,2] [11,10] [] t166444 = true := by
  decide +kernel
def t166443 : CertTree := (.branch false t195217 [(2,t195218),(8,t195219)])
theorem t166443_ok : checkTreeNode 11 72 12 [1,4,0,9,8,3,7,6,0,2] [] [] t166443 = true := by
  dsimp only [t166443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195217_ok,t195218_ok,t195219_ok]
  decide +kernel
def t166442 : CertTree := (.branch false t195214 [(2,t195215),(4,t195216)])
theorem t166442_ok : checkTreeNode 11 72 12 [1,4,0,8,0,3,7,6,9,2] [] [] t166442 = true := by
  dsimp only [t166442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195214_ok,t195215_ok,t195216_ok]
  decide +kernel
def t166441 : CertTree := (.conflictDup 6 8 8 10)
theorem t166441_ok : checkTreeNode 11 72 12 [1,4,0,8,9,3,7,6,11,2] [] [] t166441 = true := by
  decide +kernel
def t166440 : CertTree := (.conflictDup 0 3 5 8)
theorem t166440_ok : checkTreeNode 11 72 12 [1,4,11,8,9,3,7,6,0,2] [] [] t166440 = true := by
  decide +kernel
def t166439 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166439_ok : checkTreeNode 11 72 12 [1,4,0,8,9,3,7,6,0,2] [11] [] t166439 = true := by
  decide +kernel
def t166438 : CertTree := (.branch false t195211 [(2,t195212),(8,t195213)])
theorem t166438_ok : checkTreeNode 11 72 12 [1,4,0,9,7,3,8,6,0,2] [] [] t166438 = true := by
  dsimp only [t166438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195211_ok,t195212_ok,t195213_ok]
  decide +kernel
def t166437 : CertTree := (.conflictDup 1 3 8 10)
theorem t166437_ok : checkTreeNode 11 72 12 [1,4,9,8,7,3,0,6,11,2] [] [] t166437 = true := by
  decide +kernel
def t166436 : CertTree := (.conflictDup 2 4 6 8)
theorem t166436_ok : checkTreeNode 11 72 12 [1,4,9,8,7,3,11,6,0,2] [] [] t166436 = true := by
  decide +kernel
def t166435 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t166435_ok : checkTreeNode 11 72 12 [1,4,9,8,7,3,0,6,0,2] [11] [] t166435 = true := by
  decide +kernel
def t166434 : CertTree := (.advance 1 3 t195210)
theorem t166434_ok : checkTreeNode 11 72 12 [1,4,8,0,7,3,0,6,9,2] [] [] t166434 = true := by
  dsimp only [t166434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195210_ok]
  decide +kernel
def t166433 : CertTree := (.conflictDup 0 3 8 10)
theorem t166433_ok : checkTreeNode 11 72 12 [1,4,8,9,7,3,0,6,11,2] [] [] t166433 = true := by
  decide +kernel
def t166432 : CertTree := (.conflictDup 2 4 6 8)
theorem t166432_ok : checkTreeNode 11 72 12 [1,4,8,9,7,3,11,6,0,2] [] [] t166432 = true := by
  decide +kernel
def t166431 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t166431_ok : checkTreeNode 11 72 12 [1,4,8,9,7,3,0,6,0,2] [11] [] t166431 = true := by
  decide +kernel
def t166430 : CertTree := (.conflictDup 4 6 7 9)
theorem t166430_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,9,6,8,2] [] [] t166430 = true := by
  decide +kernel
def t166429 : CertTree := (.conflictDup 0 3 7 10)
theorem t166429_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,9,6,8,2] [] [] t166429 = true := by
  decide +kernel
def t166428 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t166428_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,9,6,8,2] [11] [] t166428 = true := by
  decide +kernel
def t129920 : CertTree := (.conflictDup 4 6 7 9)
theorem t129920_ok : checkTreeNode 11 72 11 [1,4,0,0,10,3,8,6,7,2] [] [] t129920 = true := by
  decide +kernel
def t129919 : CertTree := (.advance 5 7 t166449)
theorem t129919_ok : checkTreeNode 11 72 11 [1,4,0,10,0,3,8,6,7,2] [] [] t129919 = true := by
  dsimp only [t129919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166449_ok]
  decide +kernel
def t129918 : CertTree := (.conflictDup 0 3 7 10)
theorem t129918_ok : checkTreeNode 11 72 11 [1,4,10,0,0,3,8,6,7,2] [] [] t129918 = true := by
  decide +kernel
def t129917 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t129917_ok : checkTreeNode 11 72 11 [1,4,0,0,0,3,8,6,7,2] [10] [] t129917 = true := by
  decide +kernel
def t129916 : CertTree := (.conflictDup 5 7 7 9)
theorem t129916_ok : checkTreeNode 11 72 11 [1,4,0,0,8,3,10,6,7,2] [] [] t129916 = true := by
  decide +kernel
def t129915 : CertTree := (.advance 4 6 t166448)
theorem t129915_ok : checkTreeNode 11 72 11 [1,4,0,10,8,3,0,6,7,2] [] [] t129915 = true := by
  dsimp only [t129915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166448_ok]
  decide +kernel
def t129914 : CertTree := (.conflictDup 0 3 7 10)
theorem t129914_ok : checkTreeNode 11 72 11 [1,4,10,0,8,3,0,6,7,2] [] [] t129914 = true := by
  decide +kernel
def t129913 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t129913_ok : checkTreeNode 11 72 11 [1,4,0,0,8,3,0,6,7,2] [10] [] t129913 = true := by
  decide +kernel
def t129912 : CertTree := (.conflictDup 5 7 7 9)
theorem t129912_ok : checkTreeNode 11 72 11 [1,4,0,8,0,3,10,6,7,2] [] [] t129912 = true := by
  decide +kernel
def t129911 : CertTree := (.conflictDup 4 6 7 9)
theorem t129911_ok : checkTreeNode 11 72 11 [1,4,0,8,10,3,0,6,7,2] [] [] t129911 = true := by
  decide +kernel
def t129910 : CertTree := (.conflictDup 0 3 7 10)
theorem t129910_ok : checkTreeNode 11 72 11 [1,4,10,8,0,3,0,6,7,2] [] [] t129910 = true := by
  decide +kernel
def t129909 : CertTree := (.branch false t166444 [(2,t166445),(4,t166446),(6,t166447)])
theorem t129909_ok : checkTreeNode 11 72 11 [1,4,0,8,0,3,0,6,7,2] [10] [] t129909 = true := by
  dsimp only [t129909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166444_ok,t166445_ok,t166446_ok,t166447_ok]
  decide +kernel
def t129908 : CertTree := (.advance 4 6 t166443)
theorem t129908_ok : checkTreeNode 11 72 11 [1,4,0,9,8,3,7,6,0,2] [] [] t129908 = true := by
  dsimp only [t129908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166443_ok]
  decide +kernel
def t129907 : CertTree := (.advance 8 10 t166442)
theorem t129907_ok : checkTreeNode 11 72 11 [1,4,0,8,0,3,7,6,9,2] [] [] t129907 = true := by
  dsimp only [t129907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166442_ok]
  decide +kernel
def t129906 : CertTree := (.branch false t166439 [(2,t166440),(8,t166441)])
theorem t129906_ok : checkTreeNode 11 72 11 [1,4,0,8,9,3,7,6,0,2] [] [] t129906 = true := by
  dsimp only [t129906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166439_ok,t166440_ok,t166441_ok]
  decide +kernel
def t129905 : CertTree := (.advance 5 7 t166438)
theorem t129905_ok : checkTreeNode 11 72 11 [1,4,0,9,7,3,8,6,0,2] [] [] t129905 = true := by
  dsimp only [t129905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166438_ok]
  decide +kernel
def t129904 : CertTree := (.branch false t166435 [(6,t166436),(8,t166437)])
theorem t129904_ok : checkTreeNode 11 72 11 [1,4,9,8,7,3,0,6,0,2] [] [] t129904 = true := by
  dsimp only [t129904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166435_ok,t166436_ok,t166437_ok]
  decide +kernel
def t129903 : CertTree := (.advance 8 10 t166434)
theorem t129903_ok : checkTreeNode 11 72 11 [1,4,8,0,7,3,0,6,9,2] [] [] t129903 = true := by
  dsimp only [t129903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166434_ok]
  decide +kernel
def t129902 : CertTree := (.branch false t166431 [(6,t166432),(8,t166433)])
theorem t129902_ok : checkTreeNode 11 72 11 [1,4,8,9,7,3,0,6,0,2] [] [] t129902 = true := by
  dsimp only [t129902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166431_ok,t166432_ok,t166433_ok]
  decide +kernel
def t129901 : CertTree := (.branch false t166428 [(2,t166429),(4,t166430)])
theorem t129901_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,9,6,8,2] [] [] t129901 = true := by
  dsimp only [t129901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166428_ok,t166429_ok,t166430_ok]
  decide +kernel
def t129900 : CertTree := (.conflictDup 4 6 8 10)
theorem t129900_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,8,6,10,2] [] [] t129900 = true := by
  decide +kernel
def t129899 : CertTree := (.conflictDup 1 3 6 8)
theorem t129899_ok : checkTreeNode 11 72 11 [1,4,10,7,9,3,8,6,0,2] [] [] t129899 = true := by
  decide +kernel
def t129898 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t129898_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,8,6,0,2] [10] [] t129898 = true := by
  decide +kernel
def t129897 : CertTree := (.conflictDup 3 6 7 10)
theorem t129897_ok : checkTreeNode 11 72 11 [1,4,9,7,8,3,0,6,10,2] [] [] t129897 = true := by
  decide +kernel
def t129896 : CertTree := (.conflictDup 2 4 6 8)
theorem t129896_ok : checkTreeNode 11 72 11 [1,4,9,7,8,3,10,6,0,2] [] [] t129896 = true := by
  decide +kernel
def t129895 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t129895_ok : checkTreeNode 11 72 11 [1,4,9,7,8,3,0,6,0,2] [10] [] t129895 = true := by
  decide +kernel
def t90331 : CertTree := (.branch false t129917 [(2,t129918),(3,t129919),(4,t129920)])
theorem t90331_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,8,6,7,2] [] [] t90331 = true := by
  dsimp only [t90331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129917_ok,t129918_ok,t129919_ok,t129920_ok]
  decide +kernel
def t90330 : CertTree := (.branch false t129913 [(2,t129914),(3,t129915),(6,t129916)])
theorem t90330_ok : checkTreeNode 11 72 10 [1,4,0,0,8,3,0,6,7,2] [] [] t90330 = true := by
  dsimp only [t90330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129913_ok,t129914_ok,t129915_ok,t129916_ok]
  decide +kernel
def t90329 : CertTree := (.branch false t129909 [(2,t129910),(4,t129911),(6,t129912)])
theorem t90329_ok : checkTreeNode 11 72 10 [1,4,0,8,0,3,0,6,7,2] [] [] t90329 = true := by
  dsimp only [t90329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129909_ok,t129910_ok,t129911_ok,t129912_ok]
  decide +kernel
def t90328 : CertTree := (.conflictDup 4 6 8 10)
theorem t90328_ok : checkTreeNode 11 72 10 [1,4,0,0,8,3,7,6,9,2] [] [] t90328 = true := by
  decide +kernel
def t90327 : CertTree := (.advance 5 7 t129908)
theorem t90327_ok : checkTreeNode 11 72 10 [1,4,0,9,8,3,7,6,0,2] [] [] t90327 = true := by
  dsimp only [t90327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129908_ok]
  decide +kernel
def t90326 : CertTree := (.conflictDup 1 3 6 8)
theorem t90326_ok : checkTreeNode 11 72 10 [1,4,9,0,8,3,7,6,0,2] [] [] t90326 = true := by
  decide +kernel
def t90325 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t90325_ok : checkTreeNode 11 72 10 [1,4,0,0,8,3,7,6,0,2] [9] [] t90325 = true := by
  decide +kernel
def t90324 : CertTree := (.advance 5 7 t129907)
theorem t90324_ok : checkTreeNode 11 72 10 [1,4,0,8,0,3,7,6,9,2] [] [] t90324 = true := by
  dsimp only [t90324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129907_ok]
  decide +kernel
def t90323 : CertTree := (.advance 5 7 t129906)
theorem t90323_ok : checkTreeNode 11 72 10 [1,4,0,8,9,3,7,6,0,2] [] [] t90323 = true := by
  dsimp only [t90323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129906_ok]
  decide +kernel
def t90322 : CertTree := (.conflictDup 1 3 6 8)
theorem t90322_ok : checkTreeNode 11 72 10 [1,4,9,8,0,3,7,6,0,2] [] [] t90322 = true := by
  decide +kernel
def t90321 : CertTree := (.dual 10004 [(179,p 0x54a4a0524e292622394834518828c2),(535,p 0x54a4a0524e29262239482c418820c2),(179,p 0x2a525029271e31482c418820c2),(536,p 0x2a525029271e314824418820c2)] [])
theorem t90321_ok : checkTreeNode 11 72 10 [1,4,0,8,0,3,7,6,0,2] [9] [] t90321 = true := by
  decide +kernel
def t90320 : CertTree := (.conflictDup 5 7 8 10)
theorem t90320_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,8,6,9,2] [] [] t90320 = true := by
  decide +kernel
def t90319 : CertTree := (.advance 4 6 t129905)
theorem t90319_ok : checkTreeNode 11 72 10 [1,4,0,9,7,3,8,6,0,2] [] [] t90319 = true := by
  dsimp only [t90319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129905_ok]
  decide +kernel
def t90318 : CertTree := (.conflictDup 0 3 6 8)
theorem t90318_ok : checkTreeNode 11 72 10 [1,4,9,0,7,3,8,6,0,2] [] [] t90318 = true := by
  decide +kernel
def t90317 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t90317_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,8,6,0,2] [9] [] t90317 = true := by
  decide +kernel
def t90316 : CertTree := (.conflictDup 3 5 7 9)
theorem t90316_ok : checkTreeNode 11 72 10 [1,4,0,8,7,3,0,6,9,2] [] [] t90316 = true := by
  decide +kernel
def t90315 : CertTree := (.conflictDup 3 5 6 8)
theorem t90315_ok : checkTreeNode 11 72 10 [1,4,0,8,7,3,9,6,0,2] [] [] t90315 = true := by
  decide +kernel
def t90314 : CertTree := (.advance 4 6 t129904)
theorem t90314_ok : checkTreeNode 11 72 10 [1,4,9,8,7,3,0,6,0,2] [] [] t90314 = true := by
  dsimp only [t90314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129904_ok]
  decide +kernel
def t90313 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t90313_ok : checkTreeNode 11 72 10 [1,4,0,8,7,3,0,6,0,2] [9] [] t90313 = true := by
  decide +kernel
def t90312 : CertTree := (.advance 4 6 t129903)
theorem t90312_ok : checkTreeNode 11 72 10 [1,4,8,0,7,3,0,6,9,2] [] [] t90312 = true := by
  dsimp only [t90312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129903_ok]
  decide +kernel
def t90311 : CertTree := (.conflictDup 1 3 5 7)
theorem t90311_ok : checkTreeNode 11 72 10 [1,4,8,0,7,3,9,6,0,2] [] [] t90311 = true := by
  decide +kernel
def t90310 : CertTree := (.advance 4 6 t129902)
theorem t90310_ok : checkTreeNode 11 72 10 [1,4,8,9,7,3,0,6,0,2] [] [] t90310 = true := by
  dsimp only [t90310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129902_ok]
  decide +kernel
def t90309 : CertTree := (.dual 8 [(1,p 0x54a4a0890730739468841842082102),(1,p 0x52523c73982108),(1,p 0x14948739c2108)] [])
theorem t90309_ok : checkTreeNode 11 72 10 [1,4,8,0,7,3,0,6,0,2] [9] [] t90309 = true := by
  decide +kernel
def t90308 : CertTree := (.advance 8 10 t129901)
theorem t90308_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,9,6,8,2] [] [] t90308 = true := by
  dsimp only [t90308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129901_ok]
  decide +kernel
def t90307 : CertTree := (.conflictDup 3 5 7 10)
theorem t90307_ok : checkTreeNode 11 72 10 [1,4,0,7,9,3,0,6,8,2] [] [] t90307 = true := by
  decide +kernel
def t90306 : CertTree := (.conflictDup 2 4 7 10)
theorem t90306_ok : checkTreeNode 11 72 10 [1,4,9,7,0,3,0,6,8,2] [] [] t90306 = true := by
  decide +kernel
def t90305 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t90305_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,6,8,2] [9] [] t90305 = true := by
  decide +kernel
def t90304 : CertTree := (.conflictDup 5 7 8 10)
theorem t90304_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,8,6,9,2] [] [] t90304 = true := by
  decide +kernel
def t90303 : CertTree := (.branch false t129898 [(2,t129899),(8,t129900)])
theorem t90303_ok : checkTreeNode 11 72 10 [1,4,0,7,9,3,8,6,0,2] [] [] t90303 = true := by
  dsimp only [t90303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129898_ok,t129899_ok,t129900_ok]
  decide +kernel
def t90302 : CertTree := (.conflictDup 0 3 6 8)
theorem t90302_ok : checkTreeNode 11 72 10 [1,4,9,7,0,3,8,6,0,2] [] [] t90302 = true := by
  decide +kernel
def t90301 : CertTree := (.dual 10004 [(179,p 0x54a4a0524e292622394834518828c2),(535,p 0x54a4a0524e29262239482c418820c2),(179,p 0x2a525029271e31482c418820c2),(536,p 0x2a525029271e314824418820c2)] [])
theorem t90301_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,8,6,0,2] [9] [] t90301 = true := by
  decide +kernel
def t90300 : CertTree := (.conflictDup 4 6 8 10)
theorem t90300_ok : checkTreeNode 11 72 10 [1,4,0,7,8,3,0,6,9,2] [] [] t90300 = true := by
  decide +kernel
def t90299 : CertTree := (.conflictDup 3 5 6 8)
theorem t90299_ok : checkTreeNode 11 72 10 [1,4,0,7,8,3,9,6,0,2] [] [] t90299 = true := by
  decide +kernel
def t90298 : CertTree := (.branch false t129895 [(6,t129896),(8,t129897)])
theorem t90298_ok : checkTreeNode 11 72 10 [1,4,9,7,8,3,0,6,0,2] [] [] t90298 = true := by
  dsimp only [t90298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129895_ok,t129896_ok,t129897_ok]
  decide +kernel
def t90297 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t90297_ok : checkTreeNode 11 72 10 [1,4,0,7,8,3,0,6,0,2] [9] [] t90297 = true := by
  decide +kernel
def t90296 : CertTree := (.conflictDup 2 4 7 9)
theorem t90296_ok : checkTreeNode 11 72 10 [1,4,8,7,0,3,0,6,9,2] [] [] t90296 = true := by
  decide +kernel
def t90295 : CertTree := (.conflictDup 2 4 6 8)
theorem t90295_ok : checkTreeNode 11 72 10 [1,4,8,7,0,3,9,6,0,2] [] [] t90295 = true := by
  decide +kernel
def t90294 : CertTree := (.conflictDup 1 3 4 6)
theorem t90294_ok : checkTreeNode 11 72 10 [1,4,8,7,9,3,0,6,0,2] [] [] t90294 = true := by
  decide +kernel
def t90293 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90293_ok : checkTreeNode 11 72 10 [1,4,8,7,0,3,0,6,0,2] [9] [] t90293 = true := by
  decide +kernel
def t90292 : CertTree := (.conflictDup 0 3 5 7)
theorem t90292_ok : checkTreeNode 11 72 10 [1,4,7,0,0,3,9,6,8,2] [] [] t90292 = true := by
  decide +kernel
def t90291 : CertTree := (.conflictDup 0 3 4 6)
theorem t90291_ok : checkTreeNode 11 72 10 [1,4,7,0,9,3,0,6,8,2] [] [] t90291 = true := by
  decide +kernel
def t90290 : CertTree := (.conflictDup 2 4 7 10)
theorem t90290_ok : checkTreeNode 11 72 10 [1,4,7,9,0,3,0,6,8,2] [] [] t90290 = true := by
  decide +kernel
def t90289 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t90289_ok : checkTreeNode 11 72 10 [1,4,7,0,0,3,0,6,8,2] [9] [] t90289 = true := by
  decide +kernel
def t90288 : CertTree := (.conflictDup 1 3 8 10)
theorem t90288_ok : checkTreeNode 11 72 10 [1,4,7,8,0,3,0,6,9,2] [] [] t90288 = true := by
  decide +kernel
def t90287 : CertTree := (.conflictDup 2 4 6 8)
theorem t90287_ok : checkTreeNode 11 72 10 [1,4,7,8,0,3,9,6,0,2] [] [] t90287 = true := by
  decide +kernel
def t90286 : CertTree := (.conflictDup 0 3 4 6)
theorem t90286_ok : checkTreeNode 11 72 10 [1,4,7,8,9,3,0,6,0,2] [] [] t90286 = true := by
  decide +kernel
def t90285 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90285_ok : checkTreeNode 11 72 10 [1,4,7,8,0,3,0,6,0,2] [9] [] t90285 = true := by
  decide +kernel
def t54445 : CertTree := (.advance 8 10 t90331)
theorem t54445_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,8,6,7,2] [] [] t54445 = true := by
  dsimp only [t54445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90331_ok]
  decide +kernel
def t54444 : CertTree := (.advance 8 10 t90330)
theorem t54444_ok : checkTreeNode 11 72 9 [1,4,0,0,8,3,0,6,7,2] [] [] t54444 = true := by
  dsimp only [t54444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90330_ok]
  decide +kernel
def t54443 : CertTree := (.advance 8 10 t90329)
theorem t54443_ok : checkTreeNode 11 72 9 [1,4,0,8,0,3,0,6,7,2] [] [] t54443 = true := by
  dsimp only [t54443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90329_ok]
  decide +kernel
def t54442 : CertTree := (.conflictDup 0 3 7 9)
theorem t54442_ok : checkTreeNode 11 72 9 [1,4,8,0,0,3,0,6,7,2] [] [] t54442 = true := by
  decide +kernel
def t54441 : CertTree := (.dual 10000 [(1667,p 0x2239cc34b1c318818c2),(1666,p 0x1e39cc3491c318818c2),(1667,p 0x1ce7162108)] [])
theorem t54441_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,0,6,7,2] [8] [] t54441 = true := by
  decide +kernel
def t54440 : CertTree := (.conflictDup 5 7 8 10)
theorem t54440_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,7,6,8,2] [] [] t54440 = true := by
  decide +kernel
def t54439 : CertTree := (.branch false t90325 [(2,t90326),(3,t90327),(8,t90328)])
theorem t54439_ok : checkTreeNode 11 72 9 [1,4,0,0,8,3,7,6,0,2] [] [] t54439 = true := by
  dsimp only [t54439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90325_ok,t90326_ok,t90327_ok,t90328_ok]
  decide +kernel
def t54438 : CertTree := (.branch false t90321 [(2,t90322),(4,t90323),(8,t90324)])
theorem t54438_ok : checkTreeNode 11 72 9 [1,4,0,8,0,3,7,6,0,2] [] [] t54438 = true := by
  dsimp only [t54438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90321_ok,t90322_ok,t90323_ok,t90324_ok]
  decide +kernel
def t54437 : CertTree := (.conflictDup 0 3 6 8)
theorem t54437_ok : checkTreeNode 11 72 9 [1,4,8,0,0,3,7,6,0,2] [] [] t54437 = true := by
  decide +kernel
def t54436 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t54436_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,7,6,0,2] [8] [] t54436 = true := by
  decide +kernel
def t54435 : CertTree := (.conflictDup 4 6 8 10)
theorem t54435_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,0,6,8,2] [] [] t54435 = true := by
  decide +kernel
def t54434 : CertTree := (.branch false t90317 [(2,t90318),(3,t90319),(8,t90320)])
theorem t54434_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,8,6,0,2] [] [] t54434 = true := by
  dsimp only [t54434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90317_ok,t90318_ok,t90319_ok,t90320_ok]
  decide +kernel
def t54433 : CertTree := (.branch false t90313 [(2,t90314),(6,t90315),(8,t90316)])
theorem t54433_ok : checkTreeNode 11 72 9 [1,4,0,8,7,3,0,6,0,2] [] [] t54433 = true := by
  dsimp only [t54433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90313_ok,t90314_ok,t90315_ok,t90316_ok]
  decide +kernel
def t54432 : CertTree := (.branch false t90309 [(3,t90310),(6,t90311),(8,t90312)])
theorem t54432_ok : checkTreeNode 11 72 9 [1,4,8,0,7,3,0,6,0,2] [] [] t54432 = true := by
  dsimp only [t54432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90309_ok,t90310_ok,t90311_ok,t90312_ok]
  decide +kernel
def t54431 : CertTree := (.dual 4 [(1,p 0xa9494111ce60e728d24318818c2)] [])
theorem t54431_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,0,6,0,2] [8] [] t54431 = true := by
  decide +kernel
def t54430 : CertTree := (.branch false t90305 [(2,t90306),(4,t90307),(6,t90308)])
theorem t54430_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,0,6,8,2] [] [] t54430 = true := by
  dsimp only [t54430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90305_ok,t90306_ok,t90307_ok,t90308_ok]
  decide +kernel
def t54429 : CertTree := (.branch false t90301 [(2,t90302),(4,t90303),(8,t90304)])
theorem t54429_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,8,6,0,2] [] [] t54429 = true := by
  dsimp only [t54429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90301_ok,t90302_ok,t90303_ok,t90304_ok]
  decide +kernel
def t54428 : CertTree := (.branch false t90297 [(2,t90298),(6,t90299),(8,t90300)])
theorem t54428_ok : checkTreeNode 11 72 9 [1,4,0,7,8,3,0,6,0,2] [] [] t54428 = true := by
  dsimp only [t54428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90297_ok,t90298_ok,t90299_ok,t90300_ok]
  decide +kernel
def t54427 : CertTree := (.branch false t90293 [(4,t90294),(6,t90295),(8,t90296)])
theorem t54427_ok : checkTreeNode 11 72 9 [1,4,8,7,0,3,0,6,0,2] [] [] t54427 = true := by
  dsimp only [t54427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90293_ok,t90294_ok,t90295_ok,t90296_ok]
  decide +kernel
def t54426 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t54426_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,0,6,0,2] [8] [] t54426 = true := by
  decide +kernel
def t54425 : CertTree := (.branch false t90289 [(3,t90290),(4,t90291),(6,t90292)])
theorem t54425_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,0,6,8,2] [] [] t54425 = true := by
  dsimp only [t54425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90289_ok,t90290_ok,t90291_ok,t90292_ok]
  decide +kernel
def t54424 : CertTree := (.conflictDup 1 3 5 7)
theorem t54424_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,8,6,0,2] [] [] t54424 = true := by
  decide +kernel
def t54423 : CertTree := (.conflictDup 1 3 4 6)
theorem t54423_ok : checkTreeNode 11 72 9 [1,4,7,0,8,3,0,6,0,2] [] [] t54423 = true := by
  decide +kernel
def t54422 : CertTree := (.branch false t90285 [(4,t90286),(6,t90287),(8,t90288)])
theorem t54422_ok : checkTreeNode 11 72 9 [1,4,7,8,0,3,0,6,0,2] [] [] t54422 = true := by
  dsimp only [t54422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90285_ok,t90286_ok,t90287_ok,t90288_ok]
  decide +kernel
def t54421 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t54421_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,0,6,0,2] [8] [] t54421 = true := by
  decide +kernel
def t27966 : CertTree := (.branch false t54441 [(2,t54442),(3,t54443),(4,t54444),(6,t54445)])
theorem t27966_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,6,7,2] [] [] t27966 = true := by
  dsimp only [t27966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54441_ok,t54442_ok,t54443_ok,t54444_ok,t54445_ok]
  decide +kernel
def t27965 : CertTree := (.branch false t54436 [(2,t54437),(3,t54438),(4,t54439),(8,t54440)])
theorem t27965_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,7,6,0,2] [] [] t27965 = true := by
  dsimp only [t27965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54436_ok,t54437_ok,t54438_ok,t54439_ok,t54440_ok]
  decide +kernel
def t27964 : CertTree := (.branch false t54431 [(2,t54432),(3,t54433),(6,t54434),(8,t54435)])
theorem t27964_ok : checkTreeNode 11 72 8 [1,4,0,0,7,3,0,6,0,2] [] [] t27964 = true := by
  dsimp only [t27964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54431_ok,t54432_ok,t54433_ok,t54434_ok,t54435_ok]
  decide +kernel
def t27963 : CertTree := (.branch false t54426 [(2,t54427),(4,t54428),(6,t54429),(8,t54430)])
theorem t27963_ok : checkTreeNode 11 72 8 [1,4,0,7,0,3,0,6,0,2] [] [] t27963 = true := by
  dsimp only [t27963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54426_ok,t54427_ok,t54428_ok,t54429_ok,t54430_ok]
  decide +kernel
def t27962 : CertTree := (.branch false t54421 [(3,t54422),(4,t54423),(6,t54424),(8,t54425)])
theorem t27962_ok : checkTreeNode 11 72 8 [1,4,7,0,0,3,0,6,0,2] [] [] t27962 = true := by
  dsimp only [t27962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54421_ok,t54422_ok,t54423_ok,t54424_ok,t54425_ok]
  decide +kernel
def t27961 : CertTree := (.dual 4 [(1,p 0x1529282241cc34d24318818c2)] [])
theorem t27961_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,6,0,2] [7] [] t27961 = true := by
  decide +kernel
def t11582 : CertTree := (.branch false t27961 [(2,t27962),(3,t27963),(4,t27964),(6,t27965),(8,t27966)])
theorem t11582_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,0,6,0,2] [] [] t11582 = true := by
  dsimp only [t11582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27961_ok,t27962_ok,t27963_ok,t27964_ok,t27965_ok,t27966_ok]
  decide +kernel
end Pure11L72
