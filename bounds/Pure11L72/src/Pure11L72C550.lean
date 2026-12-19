import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198144 : CertTree := (.conflictDup 5 7 7 10)
theorem t198144_ok : checkTreeNode 11 72 13 [2,1,0,8,10,12,5,4,7,6] [] [] t198144 = true := by
  decide +kernel
def t198143 : CertTree := (.conflictDup 1 3 8 10)
theorem t198143_ok : checkTreeNode 11 72 13 [2,1,12,8,10,0,5,4,7,6] [] [] t198143 = true := by
  decide +kernel
def t198142 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198142_ok : checkTreeNode 11 72 13 [2,1,0,8,10,0,5,4,7,6] [12] [] t198142 = true := by
  decide +kernel
def t170370 : CertTree := (.branch false t198142 [(2,t198143),(5,t198144)])
theorem t170370_ok : checkTreeNode 11 72 12 [2,1,0,8,10,0,5,4,7,6] [] [] t170370 = true := by
  dsimp only [t170370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198142_ok,t198143_ok,t198144_ok]
  decide +kernel
def t170369 : CertTree := (.conflictDup 5 7 8 10)
theorem t170369_ok : checkTreeNode 11 72 12 [2,1,0,8,7,11,5,4,10,6] [] [] t170369 = true := by
  decide +kernel
def t170368 : CertTree := (.conflictDup 1 4 7 10)
theorem t170368_ok : checkTreeNode 11 72 12 [2,1,11,8,7,0,5,4,10,6] [] [] t170368 = true := by
  decide +kernel
def t170367 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170367_ok : checkTreeNode 11 72 12 [2,1,0,8,7,0,5,4,10,6] [11] [] t170367 = true := by
  decide +kernel
def t170366 : CertTree := (.conflictDup 3 5 7 10)
theorem t170366_ok : checkTreeNode 11 72 12 [2,1,0,7,11,10,5,4,8,6] [] [] t170366 = true := by
  decide +kernel
def t170365 : CertTree := (.conflictDup 0 3 8 10)
theorem t170365_ok : checkTreeNode 11 72 12 [2,1,11,7,0,10,5,4,8,6] [] [] t170365 = true := by
  decide +kernel
def t170364 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170364_ok : checkTreeNode 11 72 12 [2,1,0,7,0,10,5,4,8,6] [11] [] t170364 = true := by
  decide +kernel
def t170363 : CertTree := (.conflictDup 5 7 8 10)
theorem t170363_ok : checkTreeNode 11 72 12 [2,1,0,7,8,11,5,4,10,6] [] [] t170363 = true := by
  decide +kernel
def t170362 : CertTree := (.conflictDup 0 3 7 9)
theorem t170362_ok : checkTreeNode 11 72 12 [2,1,11,7,8,0,5,4,10,6] [] [] t170362 = true := by
  decide +kernel
def t170361 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170361_ok : checkTreeNode 11 72 12 [2,1,0,7,8,0,5,4,10,6] [11] [] t170361 = true := by
  decide +kernel
def t170360 : CertTree := (.conflictDup 4 6 6 9)
theorem t170360_ok : checkTreeNode 11 72 12 [2,1,0,10,6,11,5,4,8,7] [] [] t170360 = true := by
  decide +kernel
def t170359 : CertTree := (.conflictDup 1 3 7 9)
theorem t170359_ok : checkTreeNode 11 72 12 [2,1,11,10,6,0,5,4,8,7] [] [] t170359 = true := by
  decide +kernel
def t170358 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170358_ok : checkTreeNode 11 72 12 [2,1,0,10,6,0,5,4,8,7] [11] [] t170358 = true := by
  decide +kernel
def t170357 : CertTree := (.conflictDup 3 5 5 7)
theorem t170357_ok : checkTreeNode 11 72 12 [2,1,0,6,10,11,5,4,8,7] [] [] t170357 = true := by
  decide +kernel
def t170356 : CertTree := (.conflictDup 1 3 7 9)
theorem t170356_ok : checkTreeNode 11 72 12 [2,1,11,6,10,0,5,4,8,7] [] [] t170356 = true := by
  decide +kernel
def t170355 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170355_ok : checkTreeNode 11 72 12 [2,1,0,6,10,0,5,4,8,7] [11] [] t170355 = true := by
  decide +kernel
def t134236 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t134236_ok : checkTreeNode 11 72 11 [2,1,0,8,0,10,5,4,7,6] [] [] t134236 = true := by
  decide +kernel
def t134235 : CertTree := (.advance 7 9 t170370)
theorem t134235_ok : checkTreeNode 11 72 11 [2,1,0,8,10,0,5,4,7,6] [] [] t134235 = true := by
  dsimp only [t134235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170370_ok]
  decide +kernel
def t134234 : CertTree := (.conflictDup 0 3 8 10)
theorem t134234_ok : checkTreeNode 11 72 11 [2,1,10,8,0,0,5,4,7,6] [] [] t134234 = true := by
  decide +kernel
def t134233 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134233_ok : checkTreeNode 11 72 11 [2,1,0,8,0,0,5,4,7,6] [10] [] t134233 = true := by
  decide +kernel
def t134232 : CertTree := (.conflictDup 5 8 8 10)
theorem t134232_ok : checkTreeNode 11 72 11 [2,1,0,0,8,7,5,4,10,6] [] [] t134232 = true := by
  decide +kernel
def t134231 : CertTree := (.dual 10004 [(455,p 0xa94940a49c524c34518828c2),(909,p 0xa94940a49c4a4c24418820c2)] [])
theorem t134231_ok : checkTreeNode 11 72 11 [2,1,0,10,8,7,5,4,0,6] [] [] t134231 = true := by
  decide +kernel
def t134230 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t134230_ok : checkTreeNode 11 72 11 [2,1,10,0,8,7,5,4,0,6] [] [] t134230 = true := by
  decide +kernel
def t134229 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t134229_ok : checkTreeNode 11 72 11 [2,1,0,0,8,7,5,4,0,6] [10] [] t134229 = true := by
  decide +kernel
def t134228 : CertTree := (.conflictDup 5 8 8 10)
theorem t134228_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,5,4,10,6] [] [] t134228 = true := by
  decide +kernel
def t134227 : CertTree := (.dual 10004 [(455,p 0xa94940a49c524c34518828c2),(909,p 0xa94940a49c4a4c24418820c2)] [])
theorem t134227_ok : checkTreeNode 11 72 11 [2,1,0,8,10,7,5,4,0,6] [] [] t134227 = true := by
  decide +kernel
def t134226 : CertTree := (.dual 4 [(1,p 0x1529281a2948),(1,p 0x294a)] [])
theorem t134226_ok : checkTreeNode 11 72 11 [2,1,10,8,0,7,5,4,0,6] [] [] t134226 = true := by
  decide +kernel
def t134225 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t134225_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,5,4,0,6] [10] [] t134225 = true := by
  decide +kernel
def t134224 : CertTree := (.conflictDup 4 6 6 9)
theorem t134224_ok : checkTreeNode 11 72 11 [2,1,0,0,7,10,5,4,8,6] [] [] t134224 = true := by
  decide +kernel
def t134223 : CertTree := (.conflictDup 3 5 6 9)
theorem t134223_ok : checkTreeNode 11 72 11 [2,1,0,10,7,0,5,4,8,6] [] [] t134223 = true := by
  decide +kernel
def t134222 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t134222_ok : checkTreeNode 11 72 11 [2,1,10,0,7,0,5,4,8,6] [] [] t134222 = true := by
  decide +kernel
def t134221 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134221_ok : checkTreeNode 11 72 11 [2,1,0,0,7,0,5,4,8,6] [10] [] t134221 = true := by
  decide +kernel
def t134220 : CertTree := (.conflictDup 4 7 7 10)
theorem t134220_ok : checkTreeNode 11 72 11 [2,1,0,0,7,8,5,4,10,6] [] [] t134220 = true := by
  decide +kernel
def t134219 : CertTree := (.conflictDup 3 5 5 8)
theorem t134219_ok : checkTreeNode 11 72 11 [2,1,0,10,7,8,5,4,0,6] [] [] t134219 = true := by
  decide +kernel
def t134218 : CertTree := (.conflictDup 0 3 5 7)
theorem t134218_ok : checkTreeNode 11 72 11 [2,1,10,0,7,8,5,4,0,6] [] [] t134218 = true := by
  decide +kernel
def t134217 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t134217_ok : checkTreeNode 11 72 11 [2,1,0,0,7,8,5,4,0,6] [10] [] t134217 = true := by
  decide +kernel
def t134216 : CertTree := (.branch false t170367 [(2,t170368),(5,t170369)])
theorem t134216_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,5,4,10,6] [] [] t134216 = true := by
  dsimp only [t134216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170367_ok,t170368_ok,t170369_ok]
  decide +kernel
def t134215 : CertTree := (.conflictDup 3 5 5 7)
theorem t134215_ok : checkTreeNode 11 72 11 [2,1,0,8,7,10,5,4,0,6] [] [] t134215 = true := by
  decide +kernel
def t134214 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t134214_ok : checkTreeNode 11 72 11 [2,1,10,8,7,0,5,4,0,6] [] [] t134214 = true := by
  decide +kernel
def t134213 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t134213_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,5,4,0,6] [10] [] t134213 = true := by
  decide +kernel
def t134212 : CertTree := (.branch false t170364 [(2,t170365),(4,t170366)])
theorem t134212_ok : checkTreeNode 11 72 11 [2,1,0,7,0,10,5,4,8,6] [] [] t134212 = true := by
  dsimp only [t134212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170364_ok,t170365_ok,t170366_ok]
  decide +kernel
def t134211 : CertTree := (.conflictDup 3 5 6 9)
theorem t134211_ok : checkTreeNode 11 72 11 [2,1,0,7,10,0,5,4,8,6] [] [] t134211 = true := by
  decide +kernel
def t134210 : CertTree := (.conflictDup 1 4 7 10)
theorem t134210_ok : checkTreeNode 11 72 11 [2,1,10,7,0,0,5,4,8,6] [] [] t134210 = true := by
  decide +kernel
def t134209 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134209_ok : checkTreeNode 11 72 11 [2,1,0,7,0,0,5,4,8,6] [10] [] t134209 = true := by
  decide +kernel
def t134208 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t134208_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,5,4,10,6] [] [] t134208 = true := by
  decide +kernel
def t134207 : CertTree := (.conflictDup 3 5 5 8)
theorem t134207_ok : checkTreeNode 11 72 11 [2,1,0,7,10,8,5,4,0,6] [] [] t134207 = true := by
  decide +kernel
def t134206 : CertTree := (.conflictDup 2 4 5 8)
theorem t134206_ok : checkTreeNode 11 72 11 [2,1,10,7,0,8,5,4,0,6] [] [] t134206 = true := by
  decide +kernel
def t134205 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t134205_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,5,4,0,6] [10] [] t134205 = true := by
  decide +kernel
def t134204 : CertTree := (.branch false t170361 [(2,t170362),(5,t170363)])
theorem t134204_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,5,4,10,6] [] [] t134204 = true := by
  dsimp only [t134204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170361_ok,t170362_ok,t170363_ok]
  decide +kernel
def t134203 : CertTree := (.conflictDup 3 5 5 7)
theorem t134203_ok : checkTreeNode 11 72 11 [2,1,0,7,8,10,5,4,0,6] [] [] t134203 = true := by
  decide +kernel
def t134202 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t134202_ok : checkTreeNode 11 72 11 [2,1,10,7,8,0,5,4,0,6] [] [] t134202 = true := by
  decide +kernel
def t134201 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t134201_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,5,4,0,6] [10] [] t134201 = true := by
  decide +kernel
def t134200 : CertTree := (.conflictDup 5 7 8 10)
theorem t134200_ok : checkTreeNode 11 72 11 [2,1,0,0,6,10,5,4,8,7] [] [] t134200 = true := by
  decide +kernel
def t134199 : CertTree := (.branch false t170358 [(2,t170359),(5,t170360)])
theorem t134199_ok : checkTreeNode 11 72 11 [2,1,0,10,6,0,5,4,8,7] [] [] t134199 = true := by
  dsimp only [t134199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170358_ok,t170359_ok,t170360_ok]
  decide +kernel
def t134198 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t134198_ok : checkTreeNode 11 72 11 [2,1,10,0,6,0,5,4,8,7] [] [] t134198 = true := by
  decide +kernel
def t134197 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134197_ok : checkTreeNode 11 72 11 [2,1,0,0,6,0,5,4,8,7] [10] [] t134197 = true := by
  decide +kernel
def t134196 : CertTree := (.conflictDup 5 7 8 10)
theorem t134196_ok : checkTreeNode 11 72 11 [2,1,0,0,6,10,5,4,7,8] [] [] t134196 = true := by
  decide +kernel
def t134195 : CertTree := (.conflictDup 3 5 6 9)
theorem t134195_ok : checkTreeNode 11 72 11 [2,1,0,10,6,0,5,4,7,8] [] [] t134195 = true := by
  decide +kernel
def t134194 : CertTree := (.conflictDup 1 3 7 9)
theorem t134194_ok : checkTreeNode 11 72 11 [2,1,10,0,6,0,5,4,7,8] [] [] t134194 = true := by
  decide +kernel
def t134193 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t134193_ok : checkTreeNode 11 72 11 [2,1,0,0,6,0,5,4,7,8] [10] [] t134193 = true := by
  decide +kernel
def t134192 : CertTree := (.conflictDup 5 7 8 10)
theorem t134192_ok : checkTreeNode 11 72 11 [2,1,0,6,0,10,5,4,8,7] [] [] t134192 = true := by
  decide +kernel
def t134191 : CertTree := (.branch false t170355 [(2,t170356),(5,t170357)])
theorem t134191_ok : checkTreeNode 11 72 11 [2,1,0,6,10,0,5,4,8,7] [] [] t134191 = true := by
  dsimp only [t134191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170355_ok,t170356_ok,t170357_ok]
  decide +kernel
def t134190 : CertTree := (.conflictDup 0 4 7 10)
theorem t134190_ok : checkTreeNode 11 72 11 [2,1,10,6,0,0,5,4,8,7] [] [] t134190 = true := by
  decide +kernel
def t134189 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134189_ok : checkTreeNode 11 72 11 [2,1,0,6,0,0,5,4,8,7] [10] [] t134189 = true := by
  decide +kernel
def t95092 : CertTree := (.branch false t134233 [(2,t134234),(4,t134235),(5,t134236)])
theorem t95092_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,5,4,7,6] [] [] t95092 = true := by
  dsimp only [t95092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134233_ok,t134234_ok,t134235_ok,t134236_ok]
  decide +kernel
def t95091 : CertTree := (.branch false t134229 [(2,t134230),(3,t134231),(8,t134232)])
theorem t95091_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,5,4,0,6] [] [] t95091 = true := by
  dsimp only [t95091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134229_ok,t134230_ok,t134231_ok,t134232_ok]
  decide +kernel
def t95090 : CertTree := (.branch false t134225 [(2,t134226),(4,t134227),(8,t134228)])
theorem t95090_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,5,4,0,6] [] [] t95090 = true := by
  dsimp only [t95090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134225_ok,t134226_ok,t134227_ok,t134228_ok]
  decide +kernel
def t95089 : CertTree := (.branch false t134221 [(2,t134222),(3,t134223),(5,t134224)])
theorem t95089_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,5,4,8,6] [] [] t95089 = true := by
  dsimp only [t95089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134221_ok,t134222_ok,t134223_ok,t134224_ok]
  decide +kernel
def t95088 : CertTree := (.branch false t134217 [(2,t134218),(3,t134219),(8,t134220)])
theorem t95088_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,5,4,0,6] [] [] t95088 = true := by
  dsimp only [t95088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134217_ok,t134218_ok,t134219_ok,t134220_ok]
  decide +kernel
def t95087 : CertTree := (.branch false t134213 [(2,t134214),(5,t134215),(8,t134216)])
theorem t95087_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,5,4,0,6] [] [] t95087 = true := by
  dsimp only [t95087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134213_ok,t134214_ok,t134215_ok,t134216_ok]
  decide +kernel
def t95086 : CertTree := (.branch false t134209 [(2,t134210),(4,t134211),(5,t134212)])
theorem t95086_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,5,4,8,6] [] [] t95086 = true := by
  dsimp only [t95086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134209_ok,t134210_ok,t134211_ok,t134212_ok]
  decide +kernel
def t95085 : CertTree := (.branch false t134205 [(2,t134206),(4,t134207),(8,t134208)])
theorem t95085_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,5,4,0,6] [] [] t95085 = true := by
  dsimp only [t95085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134205_ok,t134206_ok,t134207_ok,t134208_ok]
  decide +kernel
def t95084 : CertTree := (.branch false t134201 [(2,t134202),(5,t134203),(8,t134204)])
theorem t95084_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,5,4,0,6] [] [] t95084 = true := by
  dsimp only [t95084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134201_ok,t134202_ok,t134203_ok,t134204_ok]
  decide +kernel
def t95083 : CertTree := (.branch false t134197 [(2,t134198),(3,t134199),(5,t134200)])
theorem t95083_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,5,4,8,7] [] [] t95083 = true := by
  dsimp only [t95083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134197_ok,t134198_ok,t134199_ok,t134200_ok]
  decide +kernel
def t95082 : CertTree := (.branch false t134193 [(2,t134194),(3,t134195),(5,t134196)])
theorem t95082_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,5,4,7,8] [] [] t95082 = true := by
  dsimp only [t95082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134193_ok,t134194_ok,t134195_ok,t134196_ok]
  decide +kernel
def t95081 : CertTree := (.branch false t134189 [(2,t134190),(4,t134191),(5,t134192)])
theorem t95081_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,5,4,8,7] [] [] t95081 = true := by
  dsimp only [t95081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134189_ok,t134190_ok,t134191_ok,t134192_ok]
  decide +kernel
def t57937 : CertTree := (.conflictDup 5 7 8 10)
theorem t57937_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,5,4,7,6] [] [] t57937 = true := by
  decide +kernel
def t57936 : CertTree := (.dual 10000 [(1667,p 0x88c628b1c318818c2),(1666,p 0xe630b1c318818c2),(3334,p 0x2108)] [])
theorem t57936_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,5,4,7,6] [] [] t57936 = true := by
  decide +kernel
def t57935 : CertTree := (.advance 6 8 t95092)
theorem t57935_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,5,4,7,6] [] [] t57935 = true := by
  dsimp only [t57935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95092_ok]
  decide +kernel
def t57934 : CertTree := (.conflictDup 0 3 7 9)
theorem t57934_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,5,4,7,6] [] [] t57934 = true := by
  decide +kernel
def t57933 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t57933_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,5,4,7,6] [8] [] t57933 = true := by
  decide +kernel
def t57932 : CertTree := (.conflictDup 5 7 7 9)
theorem t57932_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,5,4,8,6] [] [] t57932 = true := by
  decide +kernel
def t57931 : CertTree := (.advance 6 8 t95091)
theorem t57931_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,5,4,0,6] [] [] t57931 = true := by
  dsimp only [t57931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95091_ok]
  decide +kernel
def t57930 : CertTree := (.advance 6 8 t95090)
theorem t57930_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,5,4,0,6] [] [] t57930 = true := by
  dsimp only [t57930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95090_ok]
  decide +kernel
def t57929 : CertTree := (.conflictDup 1 3 6 8)
theorem t57929_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,5,4,0,6] [] [] t57929 = true := by
  decide +kernel
def t57928 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57928_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,5,4,0,6] [8] [] t57928 = true := by
  decide +kernel
def t57927 : CertTree := (.advance 6 8 t95089)
theorem t57927_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,4,8,6] [] [] t57927 = true := by
  dsimp only [t57927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95089_ok]
  decide +kernel
def t57926 : CertTree := (.advance 6 8 t95088)
theorem t57926_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,5,4,0,6] [] [] t57926 = true := by
  dsimp only [t57926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95088_ok]
  decide +kernel
def t57925 : CertTree := (.advance 6 8 t95087)
theorem t57925_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,5,4,0,6] [] [] t57925 = true := by
  dsimp only [t57925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95087_ok]
  decide +kernel
def t57924 : CertTree := (.conflictDup 1 3 6 8)
theorem t57924_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,5,4,0,6] [] [] t57924 = true := by
  decide +kernel
def t57923 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57923_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,4,0,6] [8] [] t57923 = true := by
  decide +kernel
def t57922 : CertTree := (.advance 6 8 t95086)
theorem t57922_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,4,8,6] [] [] t57922 = true := by
  dsimp only [t57922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95086_ok]
  decide +kernel
def t57921 : CertTree := (.advance 6 8 t95085)
theorem t57921_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,5,4,0,6] [] [] t57921 = true := by
  dsimp only [t57921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95085_ok]
  decide +kernel
def t57920 : CertTree := (.advance 6 8 t95084)
theorem t57920_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,5,4,0,6] [] [] t57920 = true := by
  dsimp only [t57920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95084_ok]
  decide +kernel
def t57919 : CertTree := (.conflictDup 1 3 6 8)
theorem t57919_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,5,4,0,6] [] [] t57919 = true := by
  decide +kernel
def t57918 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57918_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,4,0,6] [8] [] t57918 = true := by
  decide +kernel
def t57917 : CertTree := (.advance 6 8 t95083)
theorem t57917_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,4,8,7] [] [] t57917 = true := by
  dsimp only [t57917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95083_ok]
  decide +kernel
def t57916 : CertTree := (.dual 10001 [(833,p 0x2a5250292712930f2c518828c2),(834,p 0x15292812938b1c318818c2)] [])
theorem t57916_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,5,4,0,7] [] [] t57916 = true := by
  decide +kernel
def t57915 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2),(2,p 0x4a52)] [])
theorem t57915_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,5,4,0,7] [] [] t57915 = true := by
  decide +kernel
def t57914 : CertTree := (.conflictDup 1 3 6 8)
theorem t57914_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,5,4,0,7] [] [] t57914 = true := by
  decide +kernel
def t57913 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57913_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,4,0,7] [8] [] t57913 = true := by
  decide +kernel
def t57912 : CertTree := (.advance 6 8 t95082)
theorem t57912_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,4,7,8] [] [] t57912 = true := by
  dsimp only [t57912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95082_ok]
  decide +kernel
def t57911 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57911_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,5,4,7,0] [] [] t57911 = true := by
  decide +kernel
def t57910 : CertTree := (.dual 9999 [(370,p 0xa94a48a520528e4c931441882c518828c2),(741,p 0xa94a48a520528e4c831431882c518828c2)] [])
theorem t57910_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,5,4,7,0] [] [] t57910 = true := by
  decide +kernel
def t57909 : CertTree := (.conflictDup 0 3 7 9)
theorem t57909_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,5,4,7,0] [] [] t57909 = true := by
  decide +kernel
def t57908 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t57908_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,4,7,0] [8] [] t57908 = true := by
  decide +kernel
def t57907 : CertTree := (.advance 6 8 t95081)
theorem t57907_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,4,8,7] [] [] t57907 = true := by
  dsimp only [t57907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95081_ok]
  decide +kernel
def t57906 : CertTree := (.dual 10000 [(385,p 0x54a4a0524e25262239482c518820c2),(769,p 0x54a4a0524e252622394824418820c2),(384,p 0x2a525025271a294824418820c2)] [])
theorem t57906_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,5,4,0,7] [] [] t57906 = true := by
  decide +kernel
def t57905 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2),(2,p 0x4a52)] [])
theorem t57905_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,5,4,0,7] [] [] t57905 = true := by
  decide +kernel
def t57904 : CertTree := (.conflictDup 1 3 6 8)
theorem t57904_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,5,4,0,7] [] [] t57904 = true := by
  decide +kernel
def t57903 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57903_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,5,4,0,7] [8] [] t57903 = true := by
  decide +kernel
def t29687 : CertTree := (.branch false t57933 [(2,t57934),(3,t57935),(4,t57936),(5,t57937)])
theorem t29687_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,4,7,6] [] [] t29687 = true := by
  dsimp only [t29687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57933_ok,t57934_ok,t57935_ok,t57936_ok,t57937_ok]
  decide +kernel
def t29686 : CertTree := (.branch false t57928 [(2,t57929),(3,t57930),(4,t57931),(8,t57932)])
theorem t29686_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,5,4,0,6] [] [] t29686 = true := by
  dsimp only [t29686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57928_ok,t57929_ok,t57930_ok,t57931_ok,t57932_ok]
  decide +kernel
def t29685 : CertTree := (.branch false t57923 [(2,t57924),(3,t57925),(5,t57926),(8,t57927)])
theorem t29685_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,5,4,0,6] [] [] t29685 = true := by
  dsimp only [t29685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57923_ok,t57924_ok,t57925_ok,t57926_ok,t57927_ok]
  decide +kernel
def t29684 : CertTree := (.branch false t57918 [(2,t57919),(4,t57920),(5,t57921),(8,t57922)])
theorem t29684_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,5,4,0,6] [] [] t29684 = true := by
  dsimp only [t29684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57918_ok,t57919_ok,t57920_ok,t57921_ok,t57922_ok]
  decide +kernel
def t29683 : CertTree := (.dual 9998 [(833,p 0xa94940a49c9a268a41852082902),(834,p 0xa4a47962108),(833,p 0xa4a46962108),(833,p 0x94a46962108)] [])
theorem t29683_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,5,4,0,6] [] [] t29683 = true := by
  decide +kernel
def t29682 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t29682_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,4,0,6] [7] [] t29682 = true := by
  decide +kernel
def t29681 : CertTree := (.branch false t57913 [(2,t57914),(3,t57915),(5,t57916),(8,t57917)])
theorem t29681_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,5,4,0,7] [] [] t29681 = true := by
  dsimp only [t29681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57913_ok,t57914_ok,t57915_ok,t57916_ok,t57917_ok]
  decide +kernel
def t29680 : CertTree := (.branch false t57908 [(2,t57909),(3,t57910),(5,t57911),(9,t57912)])
theorem t29680_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,5,4,7,0] [] [] t29680 = true := by
  dsimp only [t29680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57908_ok,t57909_ok,t57910_ok,t57911_ok,t57912_ok]
  decide +kernel
def t29679 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t29679_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,5,4,0,0] [] [] t29679 = true := by
  decide +kernel
def t29678 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29678_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,5,4,0,0] [] [] t29678 = true := by
  decide +kernel
def t29677 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e54831478c41852082902),(2,p 0x1554a4a0524e44731468a41842082102),(2,p 0xaaa52503c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t29677_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,5,4,0,0] [] [] t29677 = true := by
  decide +kernel
def t29676 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t29676_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,5,4,0,0] [7] [] t29676 = true := by
  decide +kernel
def t29675 : CertTree := (.branch false t57903 [(2,t57904),(4,t57905),(5,t57906),(8,t57907)])
theorem t29675_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,5,4,0,7] [] [] t29675 = true := by
  dsimp only [t29675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57903_ok,t57904_ok,t57905_ok,t57906_ok,t57907_ok]
  decide +kernel
def t29674 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c89e314824418820c2),(1666,p 0xa528294a)] [])
theorem t29674_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,5,4,7,0] [] [] t29674 = true := by
  decide +kernel
def t29673 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t29673_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,5,4,0,0] [] [] t29673 = true := by
  decide +kernel
def t29672 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29672_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,5,4,0,0] [] [] t29672 = true := by
  decide +kernel
def t29671 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e5511ca40c51852882942),(2,p 0x55529281493913c62902946),(2,p 0x1554a4a079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t29671_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,5,4,0,0] [] [] t29671 = true := by
  decide +kernel
def t29670 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t29670_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,5,4,0,0] [7] [] t29670 = true := by
  decide +kernel
def t12283 : CertTree := (.branch false t29682 [(2,t29683),(3,t29684),(4,t29685),(5,t29686),(8,t29687)])
theorem t12283_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,5,4,0,6] [] [] t12283 = true := by
  dsimp only [t12283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29682_ok,t29683_ok,t29684_ok,t29685_ok,t29686_ok,t29687_ok]
  decide +kernel
def t12282 : CertTree := (.dual 9999 [(333,p 0x2a5292294814a39344d24418820c2),(667,p 0x2a5292294814a39334b24418820c2),(1333,p 0x15294914a40f34b1c318818c2),(2000,p 0x294a162108)] [])
theorem t12282_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,5,4,6,0] [] [] t12282 = true := by
  decide +kernel
def t12281 : CertTree := (.dual 9997 [(192,p 0x2aa94940a49c524c44f34518828c2),(577,p 0x2aa94940a49c524c44f24418820c2),(769,p 0x1554a4a04a4e44b24418820c2)] [])
theorem t12281_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,5,4,0,0] [] [] t12281 = true := by
  decide +kernel
def t12280 : CertTree := (.branch false t29676 [(2,t29677),(3,t29678),(5,t29679),(8,t29680),(9,t29681)])
theorem t12280_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,5,4,0,0] [] [] t12280 = true := by
  dsimp only [t12280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29676_ok,t29677_ok,t29678_ok,t29679_ok,t29680_ok,t29681_ok]
  decide +kernel
def t12279 : CertTree := (.branch false t29670 [(2,t29671),(4,t29672),(5,t29673),(8,t29674),(9,t29675)])
theorem t12279_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,5,4,0,0] [] [] t12279 = true := by
  dsimp only [t12279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29670_ok,t29671_ok,t29672_ok,t29673_ok,t29674_ok,t29675_ok]
  decide +kernel
def t12278 : CertTree := (.conflictDup 0 3 6 8)
theorem t12278_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,5,4,0,0] [] [] t12278 = true := by
  decide +kernel
def t12277 : CertTree := (.dual 30 [(1,p 0x555292814939544f34518828c2),(2,p 0x55529281493913cd2c418820c2),(2,p 0x2aa94940f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t12277_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,5,4,0,0] [6] [] t12277 = true := by
  decide +kernel
def t3839 : CertTree := (.branch false t12277 [(2,t12278),(3,t12279),(4,t12280),(5,t12281),(8,t12282),(9,t12283)])
theorem t3839_ok : checkTreeNode 11 72 6 [2,1,0,0,0,0,5,4,0,0] [] [] t3839 = true := by
  dsimp only [t3839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12277_ok,t12278_ok,t12279_ok,t12280_ok,t12281_ok,t12282_ok,t12283_ok]
  decide +kernel
end Pure11L72
