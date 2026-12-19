import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230466 : CertTree := (.conflictDup 3 7 7 10)
theorem t230466_ok : checkTreeNode 11 72 19 [1,4,10,12,7,6,3,8,18,2] [] [] t230466 = true := by
  decide +kernel
def t230465 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t230465_ok : checkTreeNode 11 72 19 [1,4,10,12,7,6,3,8,0,2] [18] [] t230465 = true := by
  decide +kernel
def t230105 : CertTree := (.branch false t230465 [(8,t230466)])
theorem t230105_ok : checkTreeNode 11 72 18 [1,4,10,12,7,6,3,8,0,2] [] [] t230105 = true := by
  dsimp only [t230105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230465_ok,t230466_ok]
  decide +kernel
def t229255 : CertTree := (.advance 5 8 t230105)
theorem t229255_ok : checkTreeNode 11 72 17 [1,4,10,12,7,6,3,8,0,2] [] [] t229255 = true := by
  dsimp only [t229255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230105_ok]
  decide +kernel
def t227214 : CertTree := (.conflictDup 2 4 7 10)
theorem t227214_ok : checkTreeNode 11 72 16 [1,4,7,15,8,10,3,6,14,2] [] [] t227214 = true := by
  decide +kernel
def t227213 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t227213_ok : checkTreeNode 11 72 16 [1,4,7,0,8,10,3,6,14,2] [15] [] t227213 = true := by
  decide +kernel
def t227212 : CertTree := (.advance 4 7 t229255)
theorem t227212_ok : checkTreeNode 11 72 16 [1,4,10,12,7,6,3,8,0,2] [] [] t227212 = true := by
  dsimp only [t227212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229255_ok]
  decide +kernel
def t223357 : CertTree := (.conflictDup 5 8 8 10)
theorem t223357_ok : checkTreeNode 11 72 15 [1,4,8,0,11,7,3,6,14,2] [] [] t223357 = true := by
  decide +kernel
def t223356 : CertTree := (.conflictDup 0 4 4 8)
theorem t223356_ok : checkTreeNode 11 72 15 [1,4,8,14,11,7,3,6,0,2] [] [] t223356 = true := by
  decide +kernel
def t223355 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t223355_ok : checkTreeNode 11 72 15 [1,4,8,0,11,7,3,6,0,2] [14] [] t223355 = true := by
  decide +kernel
def t223354 : CertTree := (.conflictDup 5 8 8 10)
theorem t223354_ok : checkTreeNode 11 72 15 [1,4,8,11,0,7,3,6,14,2] [] [] t223354 = true := by
  decide +kernel
def t223353 : CertTree := (.conflictDup 0 4 4 7)
theorem t223353_ok : checkTreeNode 11 72 15 [1,4,8,11,14,7,3,6,0,2] [] [] t223353 = true := by
  decide +kernel
def t223352 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t223352_ok : checkTreeNode 11 72 15 [1,4,8,11,0,7,3,6,0,2] [14] [] t223352 = true := by
  decide +kernel
def t223351 : CertTree := (.branch false t227213 [(3,t227214)])
theorem t223351_ok : checkTreeNode 11 72 15 [1,4,7,0,8,10,3,6,14,2] [] [] t223351 = true := by
  dsimp only [t223351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227213_ok,t227214_ok]
  decide +kernel
def t223350 : CertTree := (.conflictDup 2 4 4 7)
theorem t223350_ok : checkTreeNode 11 72 15 [1,4,7,14,8,10,3,6,0,2] [] [] t223350 = true := by
  decide +kernel
def t223349 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t223349_ok : checkTreeNode 11 72 15 [1,4,7,0,8,10,3,6,0,2] [14] [] t223349 = true := by
  decide +kernel
def t223348 : CertTree := (.conflictDup 5 7 8 10)
theorem t223348_ok : checkTreeNode 11 72 15 [1,4,7,8,10,13,3,6,14,2] [] [] t223348 = true := by
  decide +kernel
def t223347 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t223347_ok : checkTreeNode 11 72 15 [1,4,7,8,10,13,3,6,0,2] [14] [] t223347 = true := by
  decide +kernel
def t223346 : CertTree := (.conflictDup 5 8 8 10)
theorem t223346_ok : checkTreeNode 11 72 15 [1,4,8,11,0,6,3,7,14,2] [] [] t223346 = true := by
  decide +kernel
def t223345 : CertTree := (.conflictDup 1 4 4 7)
theorem t223345_ok : checkTreeNode 11 72 15 [1,4,8,11,14,6,3,7,0,2] [] [] t223345 = true := by
  decide +kernel
def t223344 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t223344_ok : checkTreeNode 11 72 15 [1,4,8,11,0,6,3,7,0,2] [14] [] t223344 = true := by
  decide +kernel
def t223343 : CertTree := (.conflictDup 2 4 6 10)
theorem t223343_ok : checkTreeNode 11 72 15 [1,4,14,11,7,6,3,12,8,2] [] [] t223343 = true := by
  decide +kernel
def t223342 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223342_ok : checkTreeNode 11 72 15 [1,4,0,11,7,6,3,12,8,2] [14] [] t223342 = true := by
  decide +kernel
def t223341 : CertTree := (.conflictDup 3 6 7 10)
theorem t223341_ok : checkTreeNode 11 72 15 [1,4,0,11,7,6,3,14,8,2] [12] [] t223341 = true := by
  decide +kernel
def t223340 : CertTree := (.conflictDup 1 3 3 5)
theorem t223340_ok : checkTreeNode 11 72 15 [1,4,14,11,7,6,3,0,8,2] [12] [] t223340 = true := by
  decide +kernel
def t223339 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223339_ok : checkTreeNode 11 72 15 [1,4,0,11,7,6,3,0,8,2] [14,12] [] t223339 = true := by
  decide +kernel
def t223338 : CertTree := (.advance 0 3 t227212)
theorem t223338_ok : checkTreeNode 11 72 15 [1,4,10,12,7,6,3,8,0,2] [] [] t223338 = true := by
  dsimp only [t223338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227212_ok]
  decide +kernel
def t214245 : CertTree := (.branch false t223355 [(3,t223356),(8,t223357)])
theorem t214245_ok : checkTreeNode 11 72 14 [1,4,8,0,11,7,3,6,0,2] [] [] t214245 = true := by
  dsimp only [t214245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223355_ok,t223356_ok,t223357_ok]
  decide +kernel
def t214244 : CertTree := (.branch false t223352 [(4,t223353),(8,t223354)])
theorem t214244_ok : checkTreeNode 11 72 14 [1,4,8,11,0,7,3,6,0,2] [] [] t214244 = true := by
  dsimp only [t214244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223352_ok,t223353_ok,t223354_ok]
  decide +kernel
def t214243 : CertTree := (.conflictDup 1 3 6 9)
theorem t214243_ok : checkTreeNode 11 72 14 [1,4,13,7,11,12,3,6,8,2] [] [] t214243 = true := by
  decide +kernel
def t214242 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t214242_ok : checkTreeNode 11 72 14 [1,4,0,7,11,12,3,6,8,2] [13] [] t214242 = true := by
  decide +kernel
def t214241 : CertTree := (.conflictDup 4 6 6 10)
theorem t214241_ok : checkTreeNode 11 72 14 [1,4,0,7,13,8,3,6,10,2] [] [] t214241 = true := by
  decide +kernel
def t214240 : CertTree := (.conflictDup 0 3 7 10)
theorem t214240_ok : checkTreeNode 11 72 14 [1,4,13,7,0,8,3,6,10,2] [] [] t214240 = true := by
  decide +kernel
def t214239 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214239_ok : checkTreeNode 11 72 14 [1,4,0,7,0,8,3,6,10,2] [13] [] t214239 = true := by
  decide +kernel
def t214238 : CertTree := (.branch false t223349 [(3,t223350),(8,t223351)])
theorem t214238_ok : checkTreeNode 11 72 14 [1,4,7,0,8,10,3,6,0,2] [] [] t214238 = true := by
  dsimp only [t214238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223349_ok,t223350_ok,t223351_ok]
  decide +kernel
def t214237 : CertTree := (.conflictDup 1 4 7 10)
theorem t214237_ok : checkTreeNode 11 72 14 [1,4,7,10,8,0,3,6,13,2] [] [] t214237 = true := by
  decide +kernel
def t214236 : CertTree := (.conflictDup 0 4 5 8)
theorem t214236_ok : checkTreeNode 11 72 14 [1,4,7,10,8,13,3,6,0,2] [] [] t214236 = true := by
  decide +kernel
def t214235 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214235_ok : checkTreeNode 11 72 14 [1,4,7,10,8,0,3,6,0,2] [13] [] t214235 = true := by
  decide +kernel
def t214234 : CertTree := (.conflictDup 2 4 8 10)
theorem t214234_ok : checkTreeNode 11 72 14 [1,4,7,8,10,0,3,6,13,2] [] [] t214234 = true := by
  decide +kernel
def t214233 : CertTree := (.branch false t223347 [(8,t223348)])
theorem t214233_ok : checkTreeNode 11 72 14 [1,4,7,8,10,13,3,6,0,2] [] [] t214233 = true := by
  dsimp only [t214233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223347_ok,t223348_ok]
  decide +kernel
def t214232 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t214232_ok : checkTreeNode 11 72 14 [1,4,7,8,10,0,3,6,0,2] [13] [] t214232 = true := by
  decide +kernel
def t214231 : CertTree := (.branch false t223344 [(4,t223345),(8,t223346)])
theorem t214231_ok : checkTreeNode 11 72 14 [1,4,8,11,0,6,3,7,0,2] [] [] t214231 = true := by
  dsimp only [t214231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223344_ok,t223345_ok,t223346_ok]
  decide +kernel
def t214230 : CertTree := (.branch false t223342 [(2,t223343)])
theorem t214230_ok : checkTreeNode 11 72 14 [1,4,0,11,7,6,3,12,8,2] [] [] t214230 = true := by
  dsimp only [t214230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223342_ok,t223343_ok]
  decide +kernel
def t214229 : CertTree := (.branch false t223339 [(2,t223340),(7,t223341)])
theorem t214229_ok : checkTreeNode 11 72 14 [1,4,0,11,7,6,3,0,8,2] [12] [] t214229 = true := by
  dsimp only [t214229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223339_ok,t223340_ok,t223341_ok]
  decide +kernel
def t214228 : CertTree := (.advance 1 3 t223338)
theorem t214228_ok : checkTreeNode 11 72 14 [1,4,10,12,7,6,3,8,0,2] [] [] t214228 = true := by
  dsimp only [t214228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223338_ok]
  decide +kernel
def t214227 : CertTree := (.conflictDup 3 6 6 9)
theorem t214227_ok : checkTreeNode 11 72 14 [1,4,0,7,11,6,3,13,8,2] [12] [] t214227 = true := by
  decide +kernel
def t214226 : CertTree := (.conflictDup 2 4 4 7)
theorem t214226_ok : checkTreeNode 11 72 14 [1,4,13,7,11,6,3,0,8,2] [12] [] t214226 = true := by
  decide +kernel
def t214225 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214225_ok : checkTreeNode 11 72 14 [1,4,0,7,11,6,3,0,8,2] [13,12] [] t214225 = true := by
  decide +kernel
def t214224 : CertTree := (.conflictDup 0 4 7 10)
theorem t214224_ok : checkTreeNode 11 72 14 [1,4,11,7,0,6,3,13,8,2] [12] [] t214224 = true := by
  decide +kernel
def t214223 : CertTree := (.conflictDup 1 4 4 7)
theorem t214223_ok : checkTreeNode 11 72 14 [1,4,11,7,13,6,3,0,8,2] [12] [] t214223 = true := by
  decide +kernel
def t214222 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214222_ok : checkTreeNode 11 72 14 [1,4,11,7,0,6,3,0,8,2] [13,12] [] t214222 = true := by
  decide +kernel
def t214221 : CertTree := (.conflictDup 4 7 7 9)
theorem t214221_ok : checkTreeNode 11 72 14 [1,4,0,7,12,6,3,13,8,2] [11] [] t214221 = true := by
  decide +kernel
def t214220 : CertTree := (.conflictDup 0 3 4 6)
theorem t214220_ok : checkTreeNode 11 72 14 [1,4,13,7,12,6,3,0,8,2] [11] [] t214220 = true := by
  decide +kernel
def t214219 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214219_ok : checkTreeNode 11 72 14 [1,4,0,7,12,6,3,0,8,2] [13,11] [] t214219 = true := by
  decide +kernel
def t214218 : CertTree := (.conflictDup 1 4 7 10)
theorem t214218_ok : checkTreeNode 11 72 14 [1,4,12,7,0,6,3,13,8,2] [11] [] t214218 = true := by
  decide +kernel
def t214217 : CertTree := (.conflictDup 2 4 4 6)
theorem t214217_ok : checkTreeNode 11 72 14 [1,4,12,7,13,6,3,0,8,2] [11] [] t214217 = true := by
  decide +kernel
def t214216 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214216_ok : checkTreeNode 11 72 14 [1,4,12,7,0,6,3,0,8,2] [13,11] [] t214216 = true := by
  decide +kernel
def t214215 : CertTree := (.conflictDup 3 5 7 10)
theorem t214215_ok : checkTreeNode 11 72 14 [1,4,0,7,13,6,3,8,10,2] [] [] t214215 = true := by
  decide +kernel
def t214214 : CertTree := (.conflictDup 2 4 7 10)
theorem t214214_ok : checkTreeNode 11 72 14 [1,4,13,7,0,6,3,8,10,2] [] [] t214214 = true := by
  decide +kernel
def t214213 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t214213_ok : checkTreeNode 11 72 14 [1,4,0,7,0,6,3,8,10,2] [13] [] t214213 = true := by
  decide +kernel
def t195870 : CertTree := (.conflictDup 4 7 7 9)
theorem t195870_ok : checkTreeNode 11 72 13 [1,4,0,11,8,7,3,6,12,2] [] [] t195870 = true := by
  decide +kernel
def t195869 : CertTree := (.conflictDup 1 3 5 8)
theorem t195869_ok : checkTreeNode 11 72 13 [1,4,12,11,8,7,3,6,0,2] [] [] t195869 = true := by
  decide +kernel
def t195868 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195868_ok : checkTreeNode 11 72 13 [1,4,0,11,8,7,3,6,0,2] [12] [] t195868 = true := by
  decide +kernel
def t195867 : CertTree := (.conflictDup 4 6 7 10)
theorem t195867_ok : checkTreeNode 11 72 13 [1,4,0,8,12,7,3,6,11,2] [] [] t195867 = true := by
  decide +kernel
def t195866 : CertTree := (.conflictDup 0 3 7 9)
theorem t195866_ok : checkTreeNode 11 72 13 [1,4,12,8,0,7,3,6,11,2] [] [] t195866 = true := by
  decide +kernel
def t195865 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195865_ok : checkTreeNode 11 72 13 [1,4,0,8,0,7,3,6,11,2] [12] [] t195865 = true := by
  decide +kernel
def t195864 : CertTree := (.conflictDup 4 6 7 9)
theorem t195864_ok : checkTreeNode 11 72 13 [1,4,0,8,11,7,3,6,12,2] [] [] t195864 = true := by
  decide +kernel
def t195863 : CertTree := (.conflictDup 1 3 5 8)
theorem t195863_ok : checkTreeNode 11 72 13 [1,4,12,8,11,7,3,6,0,2] [] [] t195863 = true := by
  decide +kernel
def t195862 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195862_ok : checkTreeNode 11 72 13 [1,4,0,8,11,7,3,6,0,2] [12] [] t195862 = true := by
  decide +kernel
def t195861 : CertTree := (.advance 0 3 t214245)
theorem t195861_ok : checkTreeNode 11 72 13 [1,4,8,0,11,7,3,6,0,2] [] [] t195861 = true := by
  dsimp only [t195861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214245_ok]
  decide +kernel
def t195860 : CertTree := (.advance 0 3 t214244)
theorem t195860_ok : checkTreeNode 11 72 13 [1,4,8,11,0,7,3,6,0,2] [] [] t195860 = true := by
  dsimp only [t195860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214244_ok]
  decide +kernel
def t195859 : CertTree := (.conflictDup 4 6 6 10)
theorem t195859_ok : checkTreeNode 11 72 13 [1,4,0,11,7,12,3,6,8,2] [] [] t195859 = true := by
  decide +kernel
def t195858 : CertTree := (.conflictDup 1 3 7 10)
theorem t195858_ok : checkTreeNode 11 72 13 [1,4,12,11,7,0,3,6,8,2] [] [] t195858 = true := by
  decide +kernel
def t195857 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t195857_ok : checkTreeNode 11 72 13 [1,4,0,11,7,0,3,6,8,2] [12] [] t195857 = true := by
  decide +kernel
def t195856 : CertTree := (.branch false t214242 [(2,t214243)])
theorem t195856_ok : checkTreeNode 11 72 13 [1,4,0,7,11,12,3,6,8,2] [] [] t195856 = true := by
  dsimp only [t195856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214242_ok,t214243_ok]
  decide +kernel
def t195855 : CertTree := (.conflictDup 1 3 7 10)
theorem t195855_ok : checkTreeNode 11 72 13 [1,4,12,7,11,0,3,6,8,2] [] [] t195855 = true := by
  decide +kernel
def t195854 : CertTree := (.dual 11 [(1,p 0x44731431882c418820c2),(1,p 0x22398a24318818c2)] [])
theorem t195854_ok : checkTreeNode 11 72 13 [1,4,0,7,11,0,3,6,8,2] [12] [] t195854 = true := by
  decide +kernel
def t195853 : CertTree := (.branch false t214239 [(2,t214240),(4,t214241)])
theorem t195853_ok : checkTreeNode 11 72 13 [1,4,0,7,0,8,3,6,10,2] [] [] t195853 = true := by
  dsimp only [t195853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214239_ok,t214240_ok,t214241_ok]
  decide +kernel
def t195852 : CertTree := (.advance 5 7 t214238)
theorem t195852_ok : checkTreeNode 11 72 13 [1,4,7,0,8,10,3,6,0,2] [] [] t195852 = true := by
  dsimp only [t195852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214238_ok]
  decide +kernel
def t195851 : CertTree := (.branch false t214235 [(5,t214236),(8,t214237)])
theorem t195851_ok : checkTreeNode 11 72 13 [1,4,7,10,8,0,3,6,0,2] [] [] t195851 = true := by
  dsimp only [t195851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214235_ok,t214236_ok,t214237_ok]
  decide +kernel
def t195850 : CertTree := (.branch false t214232 [(5,t214233),(8,t214234)])
theorem t195850_ok : checkTreeNode 11 72 13 [1,4,7,8,10,0,3,6,0,2] [] [] t195850 = true := by
  dsimp only [t195850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214232_ok,t214233_ok,t214234_ok]
  decide +kernel
def t195849 : CertTree := (.conflictDup 4 6 8 10)
theorem t195849_ok : checkTreeNode 11 72 13 [1,4,0,11,8,6,3,7,12,2] [] [] t195849 = true := by
  decide +kernel
def t195848 : CertTree := (.conflictDup 1 3 5 8)
theorem t195848_ok : checkTreeNode 11 72 13 [1,4,12,11,8,6,3,7,0,2] [] [] t195848 = true := by
  decide +kernel
def t195847 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195847_ok : checkTreeNode 11 72 13 [1,4,0,11,8,6,3,7,0,2] [12] [] t195847 = true := by
  decide +kernel
def t195846 : CertTree := (.conflictDup 3 5 7 10)
theorem t195846_ok : checkTreeNode 11 72 13 [1,4,0,8,12,6,3,7,11,2] [] [] t195846 = true := by
  decide +kernel
def t195845 : CertTree := (.conflictDup 2 4 7 10)
theorem t195845_ok : checkTreeNode 11 72 13 [1,4,12,8,0,6,3,7,11,2] [] [] t195845 = true := by
  decide +kernel
def t195844 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195844_ok : checkTreeNode 11 72 13 [1,4,0,8,0,6,3,7,11,2] [12] [] t195844 = true := by
  decide +kernel
def t195843 : CertTree := (.conflictDup 3 5 7 9)
theorem t195843_ok : checkTreeNode 11 72 13 [1,4,0,8,11,6,3,7,12,2] [] [] t195843 = true := by
  decide +kernel
def t195842 : CertTree := (.conflictDup 1 3 5 8)
theorem t195842_ok : checkTreeNode 11 72 13 [1,4,12,8,11,6,3,7,0,2] [] [] t195842 = true := by
  decide +kernel
def t195841 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195841_ok : checkTreeNode 11 72 13 [1,4,0,8,11,6,3,7,0,2] [12] [] t195841 = true := by
  decide +kernel
def t195840 : CertTree := (.advance 0 3 t214231)
theorem t195840_ok : checkTreeNode 11 72 13 [1,4,8,11,0,6,3,7,0,2] [] [] t195840 = true := by
  dsimp only [t195840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214231_ok]
  decide +kernel
def t195839 : CertTree := (.conflictDup 3 5 7 9)
theorem t195839_ok : checkTreeNode 11 72 13 [1,4,0,12,7,6,3,11,8,2] [] [] t195839 = true := by
  decide +kernel
def t195838 : CertTree := (.conflictDup 1 3 4 7)
theorem t195838_ok : checkTreeNode 11 72 13 [1,4,12,0,7,6,3,11,8,2] [] [] t195838 = true := by
  decide +kernel
def t195837 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t195837_ok : checkTreeNode 11 72 13 [1,4,0,0,7,6,3,11,8,2] [12] [] t195837 = true := by
  decide +kernel
def t195836 : CertTree := (.advance 4 6 t214230)
theorem t195836_ok : checkTreeNode 11 72 13 [1,4,0,11,7,6,3,12,8,2] [] [] t195836 = true := by
  dsimp only [t195836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214230_ok]
  decide +kernel
def t195835 : CertTree := (.conflictDup 1 3 4 7)
theorem t195835_ok : checkTreeNode 11 72 13 [1,4,12,11,7,6,3,0,8,2] [] [] t195835 = true := by
  decide +kernel
def t195834 : CertTree := (.advance 4 6 t214229)
theorem t195834_ok : checkTreeNode 11 72 13 [1,4,0,11,7,6,3,0,8,2] [12] [] t195834 = true := by
  dsimp only [t195834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214229_ok]
  decide +kernel
def t195833 : CertTree := (.conflictDup 1 3 8 10)
theorem t195833_ok : checkTreeNode 11 72 13 [1,4,10,0,7,6,3,8,12,2] [] [] t195833 = true := by
  decide +kernel
def t195832 : CertTree := (.advance 4 6 t214228)
theorem t195832_ok : checkTreeNode 11 72 13 [1,4,10,12,7,6,3,8,0,2] [] [] t195832 = true := by
  dsimp only [t195832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214228_ok]
  decide +kernel
def t195831 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t195831_ok : checkTreeNode 11 72 13 [1,4,10,0,7,6,3,8,0,2] [12] [] t195831 = true := by
  decide +kernel
def t195830 : CertTree := (.conflictDup 4 7 7 10)
theorem t195830_ok : checkTreeNode 11 72 13 [1,4,0,7,12,6,3,11,8,2] [] [] t195830 = true := by
  decide +kernel
def t195829 : CertTree := (.conflictDup 2 4 7 9)
theorem t195829_ok : checkTreeNode 11 72 13 [1,4,12,7,0,6,3,11,8,2] [] [] t195829 = true := by
  decide +kernel
def t195828 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t195828_ok : checkTreeNode 11 72 13 [1,4,0,7,0,6,3,11,8,2] [12] [] t195828 = true := by
  decide +kernel
def t195827 : CertTree := (.conflictDup 4 7 7 9)
theorem t195827_ok : checkTreeNode 11 72 13 [1,4,0,7,11,6,3,12,8,2] [] [] t195827 = true := by
  decide +kernel
def t195826 : CertTree := (.conflictDup 0 3 4 6)
theorem t195826_ok : checkTreeNode 11 72 13 [1,4,12,7,11,6,3,0,8,2] [] [] t195826 = true := by
  decide +kernel
def t195825 : CertTree := (.branch false t214225 [(2,t214226),(7,t214227)])
theorem t195825_ok : checkTreeNode 11 72 13 [1,4,0,7,11,6,3,0,8,2] [12] [] t195825 = true := by
  dsimp only [t195825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214225_ok,t214226_ok,t214227_ok]
  decide +kernel
def t195824 : CertTree := (.conflictDup 1 4 7 10)
theorem t195824_ok : checkTreeNode 11 72 13 [1,4,11,7,0,6,3,12,8,2] [] [] t195824 = true := by
  decide +kernel
def t195823 : CertTree := (.conflictDup 2 4 4 6)
theorem t195823_ok : checkTreeNode 11 72 13 [1,4,11,7,12,6,3,0,8,2] [] [] t195823 = true := by
  decide +kernel
def t195822 : CertTree := (.branch false t214222 [(4,t214223),(7,t214224)])
theorem t195822_ok : checkTreeNode 11 72 13 [1,4,11,7,0,6,3,0,8,2] [12] [] t195822 = true := by
  dsimp only [t195822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214222_ok,t214223_ok,t214224_ok]
  decide +kernel
def t195821 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t195821_ok : checkTreeNode 11 72 13 [1,4,0,7,0,6,3,12,8,2] [11] [] t195821 = true := by
  decide +kernel
def t195820 : CertTree := (.branch false t214219 [(2,t214220),(7,t214221)])
theorem t195820_ok : checkTreeNode 11 72 13 [1,4,0,7,12,6,3,0,8,2] [11] [] t195820 = true := by
  dsimp only [t195820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214219_ok,t214220_ok,t214221_ok]
  decide +kernel
def t195819 : CertTree := (.branch false t214216 [(4,t214217),(7,t214218)])
theorem t195819_ok : checkTreeNode 11 72 13 [1,4,12,7,0,6,3,0,8,2] [11] [] t195819 = true := by
  dsimp only [t195819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214216_ok,t214217_ok,t214218_ok]
  decide +kernel
def t195818 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t195818_ok : checkTreeNode 11 72 13 [1,4,0,7,0,6,3,0,8,2] [12,11] [] t195818 = true := by
  decide +kernel
def t195817 : CertTree := (.branch false t214213 [(2,t214214),(4,t214215)])
theorem t195817_ok : checkTreeNode 11 72 13 [1,4,0,7,0,6,3,8,10,2] [] [] t195817 = true := by
  dsimp only [t195817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214213_ok,t214214_ok,t214215_ok]
  decide +kernel
def t167176 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t167176_ok : checkTreeNode 11 72 12 [1,4,0,0,8,7,3,6,11,2] [] [] t167176 = true := by
  decide +kernel
def t167175 : CertTree := (.branch false t195868 [(2,t195869),(8,t195870)])
theorem t167175_ok : checkTreeNode 11 72 12 [1,4,0,11,8,7,3,6,0,2] [] [] t167175 = true := by
  dsimp only [t167175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195868_ok,t195869_ok,t195870_ok]
  decide +kernel
def t167174 : CertTree := (.conflictDup 0 3 5 8)
theorem t167174_ok : checkTreeNode 11 72 12 [1,4,11,0,8,7,3,6,0,2] [] [] t167174 = true := by
  decide +kernel
def t167173 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t167173_ok : checkTreeNode 11 72 12 [1,4,0,0,8,7,3,6,0,2] [11] [] t167173 = true := by
  decide +kernel
def t167172 : CertTree := (.branch false t195865 [(2,t195866),(4,t195867)])
theorem t167172_ok : checkTreeNode 11 72 12 [1,4,0,8,0,7,3,6,11,2] [] [] t167172 = true := by
  dsimp only [t167172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195865_ok,t195866_ok,t195867_ok]
  decide +kernel
def t167171 : CertTree := (.branch false t195862 [(2,t195863),(8,t195864)])
theorem t167171_ok : checkTreeNode 11 72 12 [1,4,0,8,11,7,3,6,0,2] [] [] t167171 = true := by
  dsimp only [t167171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195862_ok,t195863_ok,t195864_ok]
  decide +kernel
def t167170 : CertTree := (.conflictDup 0 3 5 8)
theorem t167170_ok : checkTreeNode 11 72 12 [1,4,11,8,0,7,3,6,0,2] [] [] t167170 = true := by
  decide +kernel
def t167169 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t167169_ok : checkTreeNode 11 72 12 [1,4,0,8,0,7,3,6,0,2] [11] [] t167169 = true := by
  decide +kernel
def t167168 : CertTree := (.conflictDup 0 3 8 10)
theorem t167168_ok : checkTreeNode 11 72 12 [1,4,8,0,0,7,3,6,11,2] [] [] t167168 = true := by
  decide +kernel
def t167167 : CertTree := (.advance 1 3 t195861)
theorem t167167_ok : checkTreeNode 11 72 12 [1,4,8,0,11,7,3,6,0,2] [] [] t167167 = true := by
  dsimp only [t167167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195861_ok]
  decide +kernel
def t167166 : CertTree := (.advance 1 3 t195860)
theorem t167166_ok : checkTreeNode 11 72 12 [1,4,8,11,0,7,3,6,0,2] [] [] t167166 = true := by
  dsimp only [t167166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195860_ok]
  decide +kernel
def t167165 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t167165_ok : checkTreeNode 11 72 12 [1,4,8,0,0,7,3,6,0,2] [11] [] t167165 = true := by
  decide +kernel
def t167164 : CertTree := (.conflictDup 5 7 7 9)
theorem t167164_ok : checkTreeNode 11 72 12 [1,4,0,0,7,11,3,6,8,2] [] [] t167164 = true := by
  decide +kernel
def t167163 : CertTree := (.branch false t195857 [(2,t195858),(5,t195859)])
theorem t167163_ok : checkTreeNode 11 72 12 [1,4,0,11,7,0,3,6,8,2] [] [] t167163 = true := by
  dsimp only [t167163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195857_ok,t195858_ok,t195859_ok]
  decide +kernel
def t167162 : CertTree := (.conflictDup 0 3 7 10)
theorem t167162_ok : checkTreeNode 11 72 12 [1,4,11,0,7,0,3,6,8,2] [] [] t167162 = true := by
  decide +kernel
def t167161 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t167161_ok : checkTreeNode 11 72 12 [1,4,0,0,7,0,3,6,8,2] [11] [] t167161 = true := by
  decide +kernel
def t167160 : CertTree := (.conflictDup 4 6 7 10)
theorem t167160_ok : checkTreeNode 11 72 12 [1,4,0,8,7,11,3,6,10,2] [] [] t167160 = true := by
  decide +kernel
def t167159 : CertTree := (.conflictDup 0 3 7 9)
theorem t167159_ok : checkTreeNode 11 72 12 [1,4,11,8,7,0,3,6,10,2] [] [] t167159 = true := by
  decide +kernel
def t167158 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t167158_ok : checkTreeNode 11 72 12 [1,4,0,8,7,0,3,6,10,2] [11] [] t167158 = true := by
  decide +kernel
def t167157 : CertTree := (.conflictDup 5 7 8 10)
theorem t167157_ok : checkTreeNode 11 72 12 [1,4,0,8,7,10,3,6,11,2] [] [] t167157 = true := by
  decide +kernel
def t167156 : CertTree := (.conflictDup 2 4 5 8)
theorem t167156_ok : checkTreeNode 11 72 12 [1,4,11,8,7,10,3,6,0,2] [] [] t167156 = true := by
  decide +kernel
def t167155 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167155_ok : checkTreeNode 11 72 12 [1,4,0,8,7,10,3,6,0,2] [11] [] t167155 = true := by
  decide +kernel
def t167154 : CertTree := (.conflictDup 0 3 8 10)
theorem t167154_ok : checkTreeNode 11 72 12 [1,4,8,10,7,0,3,6,11,2] [] [] t167154 = true := by
  decide +kernel
def t167153 : CertTree := (.conflictDup 2 4 4 6)
theorem t167153_ok : checkTreeNode 11 72 12 [1,4,8,10,7,11,3,6,0,2] [] [] t167153 = true := by
  decide +kernel
def t167152 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167152_ok : checkTreeNode 11 72 12 [1,4,8,10,7,0,3,6,0,2] [11] [] t167152 = true := by
  decide +kernel
def t167151 : CertTree := (.conflictDup 5 7 7 9)
theorem t167151_ok : checkTreeNode 11 72 12 [1,4,0,7,0,11,3,6,8,2] [] [] t167151 = true := by
  decide +kernel
def t167150 : CertTree := (.branch false t195854 [(2,t195855),(5,t195856)])
theorem t167150_ok : checkTreeNode 11 72 12 [1,4,0,7,11,0,3,6,8,2] [] [] t167150 = true := by
  dsimp only [t167150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195854_ok,t195855_ok,t195856_ok]
  decide +kernel
def t167149 : CertTree := (.conflictDup 0 3 7 10)
theorem t167149_ok : checkTreeNode 11 72 12 [1,4,11,7,0,0,3,6,8,2] [] [] t167149 = true := by
  decide +kernel
def t167148 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t167148_ok : checkTreeNode 11 72 12 [1,4,0,7,0,0,3,6,8,2] [11] [] t167148 = true := by
  decide +kernel
def t167147 : CertTree := (.advance 8 10 t195853)
theorem t167147_ok : checkTreeNode 11 72 12 [1,4,0,7,0,8,3,6,10,2] [] [] t167147 = true := by
  dsimp only [t167147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195853_ok]
  decide +kernel
def t167146 : CertTree := (.conflictDup 4 6 6 9)
theorem t167146_ok : checkTreeNode 11 72 12 [1,4,0,7,8,11,3,6,10,2] [] [] t167146 = true := by
  decide +kernel
def t167145 : CertTree := (.conflictDup 2 4 7 10)
theorem t167145_ok : checkTreeNode 11 72 12 [1,4,11,7,8,0,3,6,10,2] [] [] t167145 = true := by
  decide +kernel
def t167144 : CertTree := (.dual 10001 [(333,p 0x44831431882c418820c2),(1000,p 0x44731431882c418820c2),(334,p 0x111cc50e18c4)] [])
theorem t167144_ok : checkTreeNode 11 72 12 [1,4,0,7,8,0,3,6,10,2] [11] [] t167144 = true := by
  decide +kernel
def t167143 : CertTree := (.conflictDup 5 7 8 10)
theorem t167143_ok : checkTreeNode 11 72 12 [1,4,0,7,8,10,3,6,11,2] [] [] t167143 = true := by
  decide +kernel
def t167142 : CertTree := (.conflictDup 2 4 4 6)
theorem t167142_ok : checkTreeNode 11 72 12 [1,4,11,7,8,10,3,6,0,2] [] [] t167142 = true := by
  decide +kernel
def t167141 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167141_ok : checkTreeNode 11 72 12 [1,4,0,7,8,10,3,6,0,2] [11] [] t167141 = true := by
  decide +kernel
def t167140 : CertTree := (.conflictDup 0 3 8 10)
theorem t167140_ok : checkTreeNode 11 72 12 [1,4,8,7,10,0,3,6,11,2] [] [] t167140 = true := by
  decide +kernel
def t167139 : CertTree := (.conflictDup 0 4 5 8)
theorem t167139_ok : checkTreeNode 11 72 12 [1,4,8,7,10,11,3,6,0,2] [] [] t167139 = true := by
  decide +kernel
def t167138 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167138_ok : checkTreeNode 11 72 12 [1,4,8,7,10,0,3,6,0,2] [11] [] t167138 = true := by
  decide +kernel
def t167137 : CertTree := (.advance 0 3 t195852)
theorem t167137_ok : checkTreeNode 11 72 12 [1,4,7,0,8,10,3,6,0,2] [] [] t167137 = true := by
  dsimp only [t167137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195852_ok]
  decide +kernel
def t167136 : CertTree := (.advance 0 3 t195851)
theorem t167136_ok : checkTreeNode 11 72 12 [1,4,7,10,8,0,3,6,0,2] [] [] t167136 = true := by
  dsimp only [t167136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195851_ok]
  decide +kernel
def t167135 : CertTree := (.advance 0 3 t195850)
theorem t167135_ok : checkTreeNode 11 72 12 [1,4,7,8,10,0,3,6,0,2] [] [] t167135 = true := by
  dsimp only [t167135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195850_ok]
  decide +kernel
def t167134 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t167134_ok : checkTreeNode 11 72 12 [1,4,0,0,8,6,3,7,11,2] [] [] t167134 = true := by
  decide +kernel
def t167133 : CertTree := (.branch false t195847 [(2,t195848),(8,t195849)])
theorem t167133_ok : checkTreeNode 11 72 12 [1,4,0,11,8,6,3,7,0,2] [] [] t167133 = true := by
  dsimp only [t167133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195847_ok,t195848_ok,t195849_ok]
  decide +kernel
def t167132 : CertTree := (.conflictDup 0 3 5 8)
theorem t167132_ok : checkTreeNode 11 72 12 [1,4,11,0,8,6,3,7,0,2] [] [] t167132 = true := by
  decide +kernel
def t167131 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t167131_ok : checkTreeNode 11 72 12 [1,4,0,0,8,6,3,7,0,2] [11] [] t167131 = true := by
  decide +kernel
def t167130 : CertTree := (.branch false t195844 [(2,t195845),(4,t195846)])
theorem t167130_ok : checkTreeNode 11 72 12 [1,4,0,8,0,6,3,7,11,2] [] [] t167130 = true := by
  dsimp only [t167130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195844_ok,t195845_ok,t195846_ok]
  decide +kernel
def t167129 : CertTree := (.branch false t195841 [(2,t195842),(8,t195843)])
theorem t167129_ok : checkTreeNode 11 72 12 [1,4,0,8,11,6,3,7,0,2] [] [] t167129 = true := by
  dsimp only [t167129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195841_ok,t195842_ok,t195843_ok]
  decide +kernel
def t167128 : CertTree := (.conflictDup 0 3 5 8)
theorem t167128_ok : checkTreeNode 11 72 12 [1,4,11,8,0,6,3,7,0,2] [] [] t167128 = true := by
  decide +kernel
def t167127 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t167127_ok : checkTreeNode 11 72 12 [1,4,0,8,0,6,3,7,0,2] [11] [] t167127 = true := by
  decide +kernel
def t167126 : CertTree := (.conflictDup 0 3 8 10)
theorem t167126_ok : checkTreeNode 11 72 12 [1,4,8,0,0,6,3,7,11,2] [] [] t167126 = true := by
  decide +kernel
def t167125 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t167125_ok : checkTreeNode 11 72 12 [1,4,8,0,11,6,3,7,0,2] [] [] t167125 = true := by
  decide +kernel
def t167124 : CertTree := (.advance 1 3 t195840)
theorem t167124_ok : checkTreeNode 11 72 12 [1,4,8,11,0,6,3,7,0,2] [] [] t167124 = true := by
  dsimp only [t167124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195840_ok]
  decide +kernel
def t167123 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t167123_ok : checkTreeNode 11 72 12 [1,4,8,0,0,6,3,7,0,2] [11] [] t167123 = true := by
  decide +kernel
def t167122 : CertTree := (.branch false t195837 [(2,t195838),(3,t195839)])
theorem t167122_ok : checkTreeNode 11 72 12 [1,4,0,0,7,6,3,11,8,2] [] [] t167122 = true := by
  dsimp only [t167122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195837_ok,t195838_ok,t195839_ok]
  decide +kernel
def t167121 : CertTree := (.branch false t195834 [(2,t195835),(7,t195836)])
theorem t167121_ok : checkTreeNode 11 72 12 [1,4,0,11,7,6,3,0,8,2] [] [] t167121 = true := by
  dsimp only [t167121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195834_ok,t195835_ok,t195836_ok]
  decide +kernel
def t167120 : CertTree := (.conflictDup 0 3 4 7)
theorem t167120_ok : checkTreeNode 11 72 12 [1,4,11,0,7,6,3,0,8,2] [] [] t167120 = true := by
  decide +kernel
def t167119 : CertTree := (.dual 10000 [(769,p 0x15290710830b24318818c2),(2308,p 0x890838b1c318818c2)] [])
theorem t167119_ok : checkTreeNode 11 72 12 [1,4,0,0,7,6,3,0,8,2] [11] [] t167119 = true := by
  decide +kernel
def t167118 : CertTree := (.branch false t195831 [(3,t195832),(8,t195833)])
theorem t167118_ok : checkTreeNode 11 72 12 [1,4,10,0,7,6,3,8,0,2] [] [] t167118 = true := by
  dsimp only [t167118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195831_ok,t195832_ok,t195833_ok]
  decide +kernel
def t167117 : CertTree := (.conflictDup 3 6 7 9)
theorem t167117_ok : checkTreeNode 11 72 12 [1,4,0,8,7,6,3,11,10,2] [] [] t167117 = true := by
  decide +kernel
def t167116 : CertTree := (.conflictDup 0 3 4 7)
theorem t167116_ok : checkTreeNode 11 72 12 [1,4,11,8,7,6,3,0,10,2] [] [] t167116 = true := by
  decide +kernel
def t167115 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t167115_ok : checkTreeNode 11 72 12 [1,4,0,8,7,6,3,0,10,2] [11] [] t167115 = true := by
  decide +kernel
def t167114 : CertTree := (.branch false t195828 [(2,t195829),(4,t195830)])
theorem t167114_ok : checkTreeNode 11 72 12 [1,4,0,7,0,6,3,11,8,2] [] [] t167114 = true := by
  dsimp only [t167114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195828_ok,t195829_ok,t195830_ok]
  decide +kernel
def t167113 : CertTree := (.branch false t195825 [(2,t195826),(7,t195827)])
theorem t167113_ok : checkTreeNode 11 72 12 [1,4,0,7,11,6,3,0,8,2] [] [] t167113 = true := by
  dsimp only [t167113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195825_ok,t195826_ok,t195827_ok]
  decide +kernel
def t167112 : CertTree := (.branch false t195822 [(4,t195823),(7,t195824)])
theorem t167112_ok : checkTreeNode 11 72 12 [1,4,11,7,0,6,3,0,8,2] [] [] t167112 = true := by
  dsimp only [t167112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195822_ok,t195823_ok,t195824_ok]
  decide +kernel
def t167111 : CertTree := (.branch false t195818 [(2,t195819),(4,t195820),(7,t195821)])
theorem t167111_ok : checkTreeNode 11 72 12 [1,4,0,7,0,6,3,0,8,2] [11] [] t167111 = true := by
  dsimp only [t167111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195818_ok,t195819_ok,t195820_ok,t195821_ok]
  decide +kernel
def t167110 : CertTree := (.advance 8 10 t195817)
theorem t167110_ok : checkTreeNode 11 72 12 [1,4,0,7,0,6,3,8,10,2] [] [] t167110 = true := by
  dsimp only [t167110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195817_ok]
  decide +kernel
def t167109 : CertTree := (.conflictDup 3 6 7 9)
theorem t167109_ok : checkTreeNode 11 72 12 [1,4,0,7,8,6,3,11,10,2] [] [] t167109 = true := by
  decide +kernel
def t167108 : CertTree := (.conflictDup 1 3 3 5)
theorem t167108_ok : checkTreeNode 11 72 12 [1,4,11,7,8,6,3,0,10,2] [] [] t167108 = true := by
  decide +kernel
def t167107 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t167107_ok : checkTreeNode 11 72 12 [1,4,0,7,8,6,3,0,10,2] [11] [] t167107 = true := by
  decide +kernel
def t167106 : CertTree := (.conflictDup 6 8 8 10)
theorem t167106_ok : checkTreeNode 11 72 12 [1,4,0,7,8,6,3,10,11,2] [] [] t167106 = true := by
  decide +kernel
def t167105 : CertTree := (.conflictDup 1 3 3 5)
theorem t167105_ok : checkTreeNode 11 72 12 [1,4,11,7,8,6,3,10,0,2] [] [] t167105 = true := by
  decide +kernel
def t167104 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167104_ok : checkTreeNode 11 72 12 [1,4,0,7,8,6,3,10,0,2] [11] [] t167104 = true := by
  decide +kernel
def t130620 : CertTree := (.branch false t167173 [(2,t167174),(3,t167175),(8,t167176)])
theorem t130620_ok : checkTreeNode 11 72 11 [1,4,0,0,8,7,3,6,0,2] [] [] t130620 = true := by
  dsimp only [t130620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167173_ok,t167174_ok,t167175_ok,t167176_ok]
  decide +kernel
def t130619 : CertTree := (.branch false t167169 [(2,t167170),(4,t167171),(8,t167172)])
theorem t130619_ok : checkTreeNode 11 72 11 [1,4,0,8,0,7,3,6,0,2] [] [] t130619 = true := by
  dsimp only [t130619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167169_ok,t167170_ok,t167171_ok,t167172_ok]
  decide +kernel
def t130618 : CertTree := (.branch false t167165 [(3,t167166),(4,t167167),(8,t167168)])
theorem t130618_ok : checkTreeNode 11 72 11 [1,4,8,0,0,7,3,6,0,2] [] [] t130618 = true := by
  dsimp only [t130618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167165_ok,t167166_ok,t167167_ok,t167168_ok]
  decide +kernel
def t130617 : CertTree := (.branch false t167161 [(2,t167162),(3,t167163),(5,t167164)])
theorem t130617_ok : checkTreeNode 11 72 11 [1,4,0,0,7,0,3,6,8,2] [] [] t130617 = true := by
  dsimp only [t130617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167161_ok,t167162_ok,t167163_ok,t167164_ok]
  decide +kernel
def t130616 : CertTree := (.conflictDup 4 7 7 10)
theorem t130616_ok : checkTreeNode 11 72 11 [1,4,0,0,7,8,3,6,10,2] [] [] t130616 = true := by
  decide +kernel
def t130615 : CertTree := (.conflictDup 3 5 5 8)
theorem t130615_ok : checkTreeNode 11 72 11 [1,4,0,10,7,8,3,6,0,2] [] [] t130615 = true := by
  decide +kernel
def t130614 : CertTree := (.conflictDup 0 3 4 6)
theorem t130614_ok : checkTreeNode 11 72 11 [1,4,10,0,7,8,3,6,0,2] [] [] t130614 = true := by
  decide +kernel
def t130613 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t130613_ok : checkTreeNode 11 72 11 [1,4,0,0,7,8,3,6,0,2] [10] [] t130613 = true := by
  decide +kernel
def t130612 : CertTree := (.branch false t167158 [(2,t167159),(5,t167160)])
theorem t130612_ok : checkTreeNode 11 72 11 [1,4,0,8,7,0,3,6,10,2] [] [] t130612 = true := by
  dsimp only [t130612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167158_ok,t167159_ok,t167160_ok]
  decide +kernel
def t130611 : CertTree := (.branch false t167155 [(2,t167156),(8,t167157)])
theorem t130611_ok : checkTreeNode 11 72 11 [1,4,0,8,7,10,3,6,0,2] [] [] t130611 = true := by
  dsimp only [t130611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167155_ok,t167156_ok,t167157_ok]
  decide +kernel
def t130610 : CertTree := (.conflictDup 0 3 3 5)
theorem t130610_ok : checkTreeNode 11 72 11 [1,4,10,8,7,0,3,6,0,2] [] [] t130610 = true := by
  decide +kernel
def t130609 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t130609_ok : checkTreeNode 11 72 11 [1,4,0,8,7,0,3,6,0,2] [10] [] t130609 = true := by
  decide +kernel
def t130608 : CertTree := (.conflictDup 1 3 8 10)
theorem t130608_ok : checkTreeNode 11 72 11 [1,4,8,0,7,0,3,6,10,2] [] [] t130608 = true := by
  decide +kernel
def t130607 : CertTree := (.conflictDup 0 3 5 7)
theorem t130607_ok : checkTreeNode 11 72 11 [1,4,8,0,7,10,3,6,0,2] [] [] t130607 = true := by
  decide +kernel
def t130606 : CertTree := (.branch false t167152 [(5,t167153),(8,t167154)])
theorem t130606_ok : checkTreeNode 11 72 11 [1,4,8,10,7,0,3,6,0,2] [] [] t130606 = true := by
  dsimp only [t130606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167152_ok,t167153_ok,t167154_ok]
  decide +kernel
def t130605 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t130605_ok : checkTreeNode 11 72 11 [1,4,8,0,7,0,3,6,0,2] [10] [] t130605 = true := by
  decide +kernel
def t130604 : CertTree := (.branch false t167148 [(2,t167149),(4,t167150),(5,t167151)])
theorem t130604_ok : checkTreeNode 11 72 11 [1,4,0,7,0,0,3,6,8,2] [] [] t130604 = true := by
  dsimp only [t130604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167148_ok,t167149_ok,t167150_ok,t167151_ok]
  decide +kernel
def t130603 : CertTree := (.advance 5 7 t167147)
theorem t130603_ok : checkTreeNode 11 72 11 [1,4,0,7,0,8,3,6,10,2] [] [] t130603 = true := by
  dsimp only [t130603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167147_ok]
  decide +kernel
def t130602 : CertTree := (.conflictDup 3 5 5 8)
theorem t130602_ok : checkTreeNode 11 72 11 [1,4,0,7,10,8,3,6,0,2] [] [] t130602 = true := by
  decide +kernel
def t130601 : CertTree := (.conflictDup 2 4 5 8)
theorem t130601_ok : checkTreeNode 11 72 11 [1,4,10,7,0,8,3,6,0,2] [] [] t130601 = true := by
  decide +kernel
def t130600 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t130600_ok : checkTreeNode 11 72 11 [1,4,0,7,0,8,3,6,0,2] [10] [] t130600 = true := by
  decide +kernel
def t130599 : CertTree := (.branch false t167144 [(2,t167145),(5,t167146)])
theorem t130599_ok : checkTreeNode 11 72 11 [1,4,0,7,8,0,3,6,10,2] [] [] t130599 = true := by
  dsimp only [t130599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167144_ok,t167145_ok,t167146_ok]
  decide +kernel
def t130598 : CertTree := (.branch false t167141 [(2,t167142),(8,t167143)])
theorem t130598_ok : checkTreeNode 11 72 11 [1,4,0,7,8,10,3,6,0,2] [] [] t130598 = true := by
  dsimp only [t130598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167141_ok,t167142_ok,t167143_ok]
  decide +kernel
def t130597 : CertTree := (.conflictDup 0 3 3 5)
theorem t130597_ok : checkTreeNode 11 72 11 [1,4,10,7,8,0,3,6,0,2] [] [] t130597 = true := by
  decide +kernel
def t130596 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t130596_ok : checkTreeNode 11 72 11 [1,4,0,7,8,0,3,6,0,2] [10] [] t130596 = true := by
  decide +kernel
def t130595 : CertTree := (.conflictDup 1 3 8 10)
theorem t130595_ok : checkTreeNode 11 72 11 [1,4,8,7,0,0,3,6,10,2] [] [] t130595 = true := by
  decide +kernel
def t130594 : CertTree := (.conflictDup 1 4 5 8)
theorem t130594_ok : checkTreeNode 11 72 11 [1,4,8,7,0,10,3,6,0,2] [] [] t130594 = true := by
  decide +kernel
def t130593 : CertTree := (.branch false t167138 [(5,t167139),(8,t167140)])
theorem t130593_ok : checkTreeNode 11 72 11 [1,4,8,7,10,0,3,6,0,2] [] [] t130593 = true := by
  dsimp only [t130593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167138_ok,t167139_ok,t167140_ok]
  decide +kernel
def t130592 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t130592_ok : checkTreeNode 11 72 11 [1,4,8,7,0,0,3,6,0,2] [10] [] t130592 = true := by
  decide +kernel
def t130591 : CertTree := (.conflictDup 0 3 8 10)
theorem t130591_ok : checkTreeNode 11 72 11 [1,4,7,0,8,0,3,6,10,2] [] [] t130591 = true := by
  decide +kernel
def t130590 : CertTree := (.advance 1 3 t167137)
theorem t130590_ok : checkTreeNode 11 72 11 [1,4,7,0,8,10,3,6,0,2] [] [] t130590 = true := by
  dsimp only [t130590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167137_ok]
  decide +kernel
def t130589 : CertTree := (.advance 1 3 t167136)
theorem t130589_ok : checkTreeNode 11 72 11 [1,4,7,10,8,0,3,6,0,2] [] [] t130589 = true := by
  dsimp only [t130589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167136_ok]
  decide +kernel
def t130588 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t130588_ok : checkTreeNode 11 72 11 [1,4,7,0,8,0,3,6,0,2] [10] [] t130588 = true := by
  decide +kernel
def t130587 : CertTree := (.conflictDup 0 3 8 10)
theorem t130587_ok : checkTreeNode 11 72 11 [1,4,7,8,0,0,3,6,10,2] [] [] t130587 = true := by
  decide +kernel
def t130586 : CertTree := (.conflictDup 1 4 5 8)
theorem t130586_ok : checkTreeNode 11 72 11 [1,4,7,8,0,10,3,6,0,2] [] [] t130586 = true := by
  decide +kernel
def t130585 : CertTree := (.advance 1 3 t167135)
theorem t130585_ok : checkTreeNode 11 72 11 [1,4,7,8,10,0,3,6,0,2] [] [] t130585 = true := by
  dsimp only [t130585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167135_ok]
  decide +kernel
def t130584 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t130584_ok : checkTreeNode 11 72 11 [1,4,7,8,0,0,3,6,0,2] [10] [] t130584 = true := by
  decide +kernel
def t130583 : CertTree := (.branch false t167131 [(2,t167132),(3,t167133),(8,t167134)])
theorem t130583_ok : checkTreeNode 11 72 11 [1,4,0,0,8,6,3,7,0,2] [] [] t130583 = true := by
  dsimp only [t130583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167131_ok,t167132_ok,t167133_ok,t167134_ok]
  decide +kernel
def t130582 : CertTree := (.branch false t167127 [(2,t167128),(4,t167129),(8,t167130)])
theorem t130582_ok : checkTreeNode 11 72 11 [1,4,0,8,0,6,3,7,0,2] [] [] t130582 = true := by
  dsimp only [t130582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167127_ok,t167128_ok,t167129_ok,t167130_ok]
  decide +kernel
def t130581 : CertTree := (.branch false t167123 [(3,t167124),(4,t167125),(8,t167126)])
theorem t130581_ok : checkTreeNode 11 72 11 [1,4,8,0,0,6,3,7,0,2] [] [] t130581 = true := by
  dsimp only [t130581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167123_ok,t167124_ok,t167125_ok,t167126_ok]
  decide +kernel
def t130580 : CertTree := (.branch false t167119 [(2,t167120),(3,t167121),(7,t167122)])
theorem t130580_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,3,0,8,2] [] [] t130580 = true := by
  dsimp only [t130580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167119_ok,t167120_ok,t167121_ok,t167122_ok]
  decide +kernel
def t130579 : CertTree := (.dual 10000 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2),(1667,p 0x2108)] [])
theorem t130579_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,3,8,10,2] [] [] t130579 = true := by
  decide +kernel
def t130578 : CertTree := (.conflictDup 3 5 5 8)
theorem t130578_ok : checkTreeNode 11 72 11 [1,4,0,10,7,6,3,8,0,2] [] [] t130578 = true := by
  decide +kernel
def t130577 : CertTree := (.advance 6 8 t167118)
theorem t130577_ok : checkTreeNode 11 72 11 [1,4,10,0,7,6,3,8,0,2] [] [] t130577 = true := by
  dsimp only [t130577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167118_ok]
  decide +kernel
def t130576 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t130576_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,3,8,0,2] [10] [] t130576 = true := by
  decide +kernel
def t130575 : CertTree := (.branch false t167115 [(2,t167116),(7,t167117)])
theorem t130575_ok : checkTreeNode 11 72 11 [1,4,0,8,7,6,3,0,10,2] [] [] t130575 = true := by
  dsimp only [t130575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167115_ok,t167116_ok,t167117_ok]
  decide +kernel
def t130574 : CertTree := (.conflictDup 4 6 6 8)
theorem t130574_ok : checkTreeNode 11 72 11 [1,4,0,8,7,6,3,10,0,2] [] [] t130574 = true := by
  decide +kernel
def t130573 : CertTree := (.conflictDup 0 3 3 5)
theorem t130573_ok : checkTreeNode 11 72 11 [1,4,10,8,7,6,3,0,0,2] [] [] t130573 = true := by
  decide +kernel
def t130572 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t130572_ok : checkTreeNode 11 72 11 [1,4,0,8,7,6,3,0,0,2] [10] [] t130572 = true := by
  decide +kernel
def t130571 : CertTree := (.branch false t167111 [(2,t167112),(4,t167113),(7,t167114)])
theorem t130571_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,3,0,8,2] [] [] t130571 = true := by
  dsimp only [t130571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167111_ok,t167112_ok,t167113_ok,t167114_ok]
  decide +kernel
def t130570 : CertTree := (.advance 6 8 t167110)
theorem t130570_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,3,8,10,2] [] [] t130570 = true := by
  dsimp only [t130570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167110_ok]
  decide +kernel
def t130569 : CertTree := (.conflictDup 3 5 5 8)
theorem t130569_ok : checkTreeNode 11 72 11 [1,4,0,7,10,6,3,8,0,2] [] [] t130569 = true := by
  decide +kernel
def t130568 : CertTree := (.conflictDup 2 4 5 8)
theorem t130568_ok : checkTreeNode 11 72 11 [1,4,10,7,0,6,3,8,0,2] [] [] t130568 = true := by
  decide +kernel
def t130567 : CertTree := (.dual 5000 [(156,p 0x54a4a0524e292622394834518828c2),(469,p 0x54a4a0524e292622394824418820c2)] [])
theorem t130567_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,3,8,0,2] [10] [] t130567 = true := by
  decide +kernel
def t130566 : CertTree := (.branch false t167107 [(2,t167108),(7,t167109)])
theorem t130566_ok : checkTreeNode 11 72 11 [1,4,0,7,8,6,3,0,10,2] [] [] t130566 = true := by
  dsimp only [t130566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167107_ok,t167108_ok,t167109_ok]
  decide +kernel
def t130565 : CertTree := (.branch false t167104 [(2,t167105),(8,t167106)])
theorem t130565_ok : checkTreeNode 11 72 11 [1,4,0,7,8,6,3,10,0,2] [] [] t130565 = true := by
  dsimp only [t130565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167104_ok,t167105_ok,t167106_ok]
  decide +kernel
def t130564 : CertTree := (.conflictDup 2 4 4 7)
theorem t130564_ok : checkTreeNode 11 72 11 [1,4,10,7,8,6,3,0,0,2] [] [] t130564 = true := by
  decide +kernel
def t130563 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t130563_ok : checkTreeNode 11 72 11 [1,4,0,7,8,6,3,0,0,2] [10] [] t130563 = true := by
  decide +kernel
def t130562 : CertTree := (.conflictDup 1 3 8 10)
theorem t130562_ok : checkTreeNode 11 72 11 [1,4,8,7,0,6,3,0,10,2] [] [] t130562 = true := by
  decide +kernel
def t130561 : CertTree := (.conflictDup 0 3 6 8)
theorem t130561_ok : checkTreeNode 11 72 11 [1,4,8,7,0,6,3,10,0,2] [] [] t130561 = true := by
  decide +kernel
def t130560 : CertTree := (.conflictDup 1 4 4 7)
theorem t130560_ok : checkTreeNode 11 72 11 [1,4,8,7,10,6,3,0,0,2] [] [] t130560 = true := by
  decide +kernel
def t130559 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t130559_ok : checkTreeNode 11 72 11 [1,4,8,7,0,6,3,0,0,2] [10] [] t130559 = true := by
  decide +kernel
def t130558 : CertTree := (.conflictDup 0 3 8 10)
theorem t130558_ok : checkTreeNode 11 72 11 [1,4,7,0,8,6,3,0,10,2] [] [] t130558 = true := by
  decide +kernel
def t130557 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t130557_ok : checkTreeNode 11 72 11 [1,4,7,0,8,6,3,10,0,2] [] [] t130557 = true := by
  decide +kernel
def t130556 : CertTree := (.conflictDup 2 4 4 7)
theorem t130556_ok : checkTreeNode 11 72 11 [1,4,7,10,8,6,3,0,0,2] [] [] t130556 = true := by
  decide +kernel
def t130555 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t130555_ok : checkTreeNode 11 72 11 [1,4,7,0,8,6,3,0,0,2] [10] [] t130555 = true := by
  decide +kernel
def t130554 : CertTree := (.conflictDup 0 3 8 10)
theorem t130554_ok : checkTreeNode 11 72 11 [1,4,7,8,0,6,3,0,10,2] [] [] t130554 = true := by
  decide +kernel
def t130553 : CertTree := (.conflictDup 1 4 5 8)
theorem t130553_ok : checkTreeNode 11 72 11 [1,4,7,8,0,6,3,10,0,2] [] [] t130553 = true := by
  decide +kernel
def t130552 : CertTree := (.conflictDup 1 4 4 7)
theorem t130552_ok : checkTreeNode 11 72 11 [1,4,7,8,10,6,3,0,0,2] [] [] t130552 = true := by
  decide +kernel
def t130551 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t130551_ok : checkTreeNode 11 72 11 [1,4,7,8,0,6,3,0,0,2] [10] [] t130551 = true := by
  decide +kernel
def t90966 : CertTree := (.advance 5 7 t130620)
theorem t90966_ok : checkTreeNode 11 72 10 [1,4,0,0,8,7,3,6,0,2] [] [] t90966 = true := by
  dsimp only [t90966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130620_ok]
  decide +kernel
def t90965 : CertTree := (.advance 5 7 t130619)
theorem t90965_ok : checkTreeNode 11 72 10 [1,4,0,8,0,7,3,6,0,2] [] [] t90965 = true := by
  dsimp only [t90965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130619_ok]
  decide +kernel
def t90964 : CertTree := (.advance 5 7 t130618)
theorem t90964_ok : checkTreeNode 11 72 10 [1,4,8,0,0,7,3,6,0,2] [] [] t90964 = true := by
  dsimp only [t90964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130618_ok]
  decide +kernel
def t90963 : CertTree := (.advance 8 10 t130617)
theorem t90963_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,3,6,8,2] [] [] t90963 = true := by
  dsimp only [t90963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130617_ok]
  decide +kernel
def t90962 : CertTree := (.branch false t130613 [(2,t130614),(3,t130615),(8,t130616)])
theorem t90962_ok : checkTreeNode 11 72 10 [1,4,0,0,7,8,3,6,0,2] [] [] t90962 = true := by
  dsimp only [t90962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130613_ok,t130614_ok,t130615_ok,t130616_ok]
  decide +kernel
def t90961 : CertTree := (.branch false t130609 [(2,t130610),(5,t130611),(8,t130612)])
theorem t90961_ok : checkTreeNode 11 72 10 [1,4,0,8,7,0,3,6,0,2] [] [] t90961 = true := by
  dsimp only [t90961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130609_ok,t130610_ok,t130611_ok,t130612_ok]
  decide +kernel
def t90960 : CertTree := (.branch false t130605 [(3,t130606),(5,t130607),(8,t130608)])
theorem t90960_ok : checkTreeNode 11 72 10 [1,4,8,0,7,0,3,6,0,2] [] [] t90960 = true := by
  dsimp only [t90960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130605_ok,t130606_ok,t130607_ok,t130608_ok]
  decide +kernel
def t90959 : CertTree := (.advance 8 10 t130604)
theorem t90959_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,3,6,8,2] [] [] t90959 = true := by
  dsimp only [t90959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130604_ok]
  decide +kernel
def t90958 : CertTree := (.branch false t130600 [(2,t130601),(4,t130602),(8,t130603)])
theorem t90958_ok : checkTreeNode 11 72 10 [1,4,0,7,0,8,3,6,0,2] [] [] t90958 = true := by
  dsimp only [t90958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130600_ok,t130601_ok,t130602_ok,t130603_ok]
  decide +kernel
def t90957 : CertTree := (.branch false t130596 [(2,t130597),(5,t130598),(8,t130599)])
theorem t90957_ok : checkTreeNode 11 72 10 [1,4,0,7,8,0,3,6,0,2] [] [] t90957 = true := by
  dsimp only [t90957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130596_ok,t130597_ok,t130598_ok,t130599_ok]
  decide +kernel
def t90956 : CertTree := (.branch false t130592 [(4,t130593),(5,t130594),(8,t130595)])
theorem t90956_ok : checkTreeNode 11 72 10 [1,4,8,7,0,0,3,6,0,2] [] [] t90956 = true := by
  dsimp only [t90956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130592_ok,t130593_ok,t130594_ok,t130595_ok]
  decide +kernel
def t90955 : CertTree := (.branch false t130588 [(3,t130589),(5,t130590),(8,t130591)])
theorem t90955_ok : checkTreeNode 11 72 10 [1,4,7,0,8,0,3,6,0,2] [] [] t90955 = true := by
  dsimp only [t90955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130588_ok,t130589_ok,t130590_ok,t130591_ok]
  decide +kernel
def t90954 : CertTree := (.branch false t130584 [(4,t130585),(5,t130586),(8,t130587)])
theorem t90954_ok : checkTreeNode 11 72 10 [1,4,7,8,0,0,3,6,0,2] [] [] t90954 = true := by
  dsimp only [t90954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130584_ok,t130585_ok,t130586_ok,t130587_ok]
  decide +kernel
def t90953 : CertTree := (.advance 6 8 t130583)
theorem t90953_ok : checkTreeNode 11 72 10 [1,4,0,0,8,6,3,7,0,2] [] [] t90953 = true := by
  dsimp only [t90953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130583_ok]
  decide +kernel
def t90952 : CertTree := (.advance 6 8 t130582)
theorem t90952_ok : checkTreeNode 11 72 10 [1,4,0,8,0,6,3,7,0,2] [] [] t90952 = true := by
  dsimp only [t90952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130582_ok]
  decide +kernel
def t90951 : CertTree := (.advance 6 8 t130581)
theorem t90951_ok : checkTreeNode 11 72 10 [1,4,8,0,0,6,3,7,0,2] [] [] t90951 = true := by
  dsimp only [t90951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130581_ok]
  decide +kernel
def t90950 : CertTree := (.advance 8 10 t130580)
theorem t90950_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,3,0,8,2] [] [] t90950 = true := by
  dsimp only [t90950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130580_ok]
  decide +kernel
def t90949 : CertTree := (.branch false t130576 [(2,t130577),(3,t130578),(8,t130579)])
theorem t90949_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,3,8,0,2] [] [] t90949 = true := by
  dsimp only [t90949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130576_ok,t130577_ok,t130578_ok,t130579_ok]
  decide +kernel
def t90948 : CertTree := (.branch false t130572 [(2,t130573),(7,t130574),(8,t130575)])
theorem t90948_ok : checkTreeNode 11 72 10 [1,4,0,8,7,6,3,0,0,2] [] [] t90948 = true := by
  dsimp only [t90948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130572_ok,t130573_ok,t130574_ok,t130575_ok]
  decide +kernel
def t90947 : CertTree := (.advance 8 10 t130571)
theorem t90947_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,3,0,8,2] [] [] t90947 = true := by
  dsimp only [t90947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130571_ok]
  decide +kernel
def t90946 : CertTree := (.branch false t130567 [(2,t130568),(4,t130569),(8,t130570)])
theorem t90946_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,3,8,0,2] [] [] t90946 = true := by
  dsimp only [t90946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130567_ok,t130568_ok,t130569_ok,t130570_ok]
  decide +kernel
def t90945 : CertTree := (.branch false t130563 [(2,t130564),(7,t130565),(8,t130566)])
theorem t90945_ok : checkTreeNode 11 72 10 [1,4,0,7,8,6,3,0,0,2] [] [] t90945 = true := by
  dsimp only [t90945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130563_ok,t130564_ok,t130565_ok,t130566_ok]
  decide +kernel
def t90944 : CertTree := (.branch false t130559 [(4,t130560),(7,t130561),(8,t130562)])
theorem t90944_ok : checkTreeNode 11 72 10 [1,4,8,7,0,6,3,0,0,2] [] [] t90944 = true := by
  dsimp only [t90944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130559_ok,t130560_ok,t130561_ok,t130562_ok]
  decide +kernel
def t90943 : CertTree := (.branch false t130555 [(3,t130556),(7,t130557),(8,t130558)])
theorem t90943_ok : checkTreeNode 11 72 10 [1,4,7,0,8,6,3,0,0,2] [] [] t90943 = true := by
  dsimp only [t90943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130555_ok,t130556_ok,t130557_ok,t130558_ok]
  decide +kernel
def t90942 : CertTree := (.branch false t130551 [(4,t130552),(7,t130553),(8,t130554)])
theorem t90942_ok : checkTreeNode 11 72 10 [1,4,7,8,0,6,3,0,0,2] [] [] t90942 = true := by
  dsimp only [t90942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130551_ok,t130552_ok,t130553_ok,t130554_ok]
  decide +kernel
def t54910 : CertTree := (.conflictDup 5 7 8 10)
theorem t54910_ok : checkTreeNode 11 72 9 [1,4,0,0,0,7,3,6,8,2] [] [] t54910 = true := by
  decide +kernel
def t54909 : CertTree := (.advance 6 8 t90966)
theorem t54909_ok : checkTreeNode 11 72 9 [1,4,0,0,8,7,3,6,0,2] [] [] t54909 = true := by
  dsimp only [t54909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90966_ok]
  decide +kernel
def t54908 : CertTree := (.advance 6 8 t90965)
theorem t54908_ok : checkTreeNode 11 72 9 [1,4,0,8,0,7,3,6,0,2] [] [] t54908 = true := by
  dsimp only [t54908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90965_ok]
  decide +kernel
def t54907 : CertTree := (.advance 6 8 t90964)
theorem t54907_ok : checkTreeNode 11 72 9 [1,4,8,0,0,7,3,6,0,2] [] [] t54907 = true := by
  dsimp only [t54907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90964_ok]
  decide +kernel
def t54906 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t54906_ok : checkTreeNode 11 72 9 [1,4,0,0,0,7,3,6,0,2] [8] [] t54906 = true := by
  decide +kernel
def t54905 : CertTree := (.advance 6 8 t90963)
theorem t54905_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,3,6,8,2] [] [] t54905 = true := by
  dsimp only [t54905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90963_ok]
  decide +kernel
def t54904 : CertTree := (.advance 6 8 t90962)
theorem t54904_ok : checkTreeNode 11 72 9 [1,4,0,0,7,8,3,6,0,2] [] [] t54904 = true := by
  dsimp only [t54904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90962_ok]
  decide +kernel
def t54903 : CertTree := (.advance 6 8 t90961)
theorem t54903_ok : checkTreeNode 11 72 9 [1,4,0,8,7,0,3,6,0,2] [] [] t54903 = true := by
  dsimp only [t54903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90961_ok]
  decide +kernel
def t54902 : CertTree := (.advance 6 8 t90960)
theorem t54902_ok : checkTreeNode 11 72 9 [1,4,8,0,7,0,3,6,0,2] [] [] t54902 = true := by
  dsimp only [t54902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90960_ok]
  decide +kernel
def t54901 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t54901_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,3,6,0,2] [8] [] t54901 = true := by
  decide +kernel
def t54900 : CertTree := (.advance 6 8 t90959)
theorem t54900_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,3,6,8,2] [] [] t54900 = true := by
  dsimp only [t54900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90959_ok]
  decide +kernel
def t54899 : CertTree := (.advance 6 8 t90958)
theorem t54899_ok : checkTreeNode 11 72 9 [1,4,0,7,0,8,3,6,0,2] [] [] t54899 = true := by
  dsimp only [t54899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90958_ok]
  decide +kernel
def t54898 : CertTree := (.advance 6 8 t90957)
theorem t54898_ok : checkTreeNode 11 72 9 [1,4,0,7,8,0,3,6,0,2] [] [] t54898 = true := by
  dsimp only [t54898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90957_ok]
  decide +kernel
def t54897 : CertTree := (.advance 6 8 t90956)
theorem t54897_ok : checkTreeNode 11 72 9 [1,4,8,7,0,0,3,6,0,2] [] [] t54897 = true := by
  dsimp only [t54897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90956_ok]
  decide +kernel
def t54896 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t54896_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,3,6,0,2] [8] [] t54896 = true := by
  decide +kernel
def t54895 : CertTree := (.dual 8 [(1,p 0x226962106),(1,p 0x1a5922106),(3,p 0x6962108)] [])
theorem t54895_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,3,6,8,2] [] [] t54895 = true := by
  decide +kernel
def t54894 : CertTree := (.conflictDup 1 3 5 7)
theorem t54894_ok : checkTreeNode 11 72 9 [1,4,7,0,0,8,3,6,0,2] [] [] t54894 = true := by
  decide +kernel
def t54893 : CertTree := (.advance 6 8 t90955)
theorem t54893_ok : checkTreeNode 11 72 9 [1,4,7,0,8,0,3,6,0,2] [] [] t54893 = true := by
  dsimp only [t54893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90955_ok]
  decide +kernel
def t54892 : CertTree := (.advance 6 8 t90954)
theorem t54892_ok : checkTreeNode 11 72 9 [1,4,7,8,0,0,3,6,0,2] [] [] t54892 = true := by
  dsimp only [t54892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90954_ok]
  decide +kernel
def t54891 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t54891_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,3,6,0,2] [8] [] t54891 = true := by
  decide +kernel
def t54890 : CertTree := (.conflictDup 6 8 8 10)
theorem t54890_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,3,7,8,2] [] [] t54890 = true := by
  decide +kernel
def t54889 : CertTree := (.advance 5 7 t90953)
theorem t54889_ok : checkTreeNode 11 72 9 [1,4,0,0,8,6,3,7,0,2] [] [] t54889 = true := by
  dsimp only [t54889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90953_ok]
  decide +kernel
def t54888 : CertTree := (.advance 5 7 t90952)
theorem t54888_ok : checkTreeNode 11 72 9 [1,4,0,8,0,6,3,7,0,2] [] [] t54888 = true := by
  dsimp only [t54888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90952_ok]
  decide +kernel
def t54887 : CertTree := (.advance 5 7 t90951)
theorem t54887_ok : checkTreeNode 11 72 9 [1,4,8,0,0,6,3,7,0,2] [] [] t54887 = true := by
  dsimp only [t54887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90951_ok]
  decide +kernel
def t54886 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t54886_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,3,7,0,2] [8] [] t54886 = true := by
  decide +kernel
def t54885 : CertTree := (.advance 5 7 t90950)
theorem t54885_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,3,0,8,2] [] [] t54885 = true := by
  dsimp only [t54885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90950_ok]
  decide +kernel
def t54884 : CertTree := (.advance 5 7 t90949)
theorem t54884_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,3,8,0,2] [] [] t54884 = true := by
  dsimp only [t54884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90949_ok]
  decide +kernel
def t54883 : CertTree := (.advance 5 7 t90948)
theorem t54883_ok : checkTreeNode 11 72 9 [1,4,0,8,7,6,3,0,0,2] [] [] t54883 = true := by
  dsimp only [t54883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90948_ok]
  decide +kernel
def t54882 : CertTree := (.conflictDup 0 3 4 6)
theorem t54882_ok : checkTreeNode 11 72 9 [1,4,8,0,7,6,3,0,0,2] [] [] t54882 = true := by
  decide +kernel
def t54881 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t54881_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,3,0,0,2] [8] [] t54881 = true := by
  decide +kernel
def t54880 : CertTree := (.advance 5 7 t90947)
theorem t54880_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,3,0,8,2] [] [] t54880 = true := by
  dsimp only [t54880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90947_ok]
  decide +kernel
def t54879 : CertTree := (.advance 5 7 t90946)
theorem t54879_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,3,8,0,2] [] [] t54879 = true := by
  dsimp only [t54879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90946_ok]
  decide +kernel
def t54878 : CertTree := (.advance 5 7 t90945)
theorem t54878_ok : checkTreeNode 11 72 9 [1,4,0,7,8,6,3,0,0,2] [] [] t54878 = true := by
  dsimp only [t54878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90945_ok]
  decide +kernel
def t54877 : CertTree := (.advance 5 7 t90944)
theorem t54877_ok : checkTreeNode 11 72 9 [1,4,8,7,0,6,3,0,0,2] [] [] t54877 = true := by
  dsimp only [t54877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90944_ok]
  decide +kernel
def t54876 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t54876_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,3,0,0,2] [8] [] t54876 = true := by
  decide +kernel
def t54875 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t54875_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,3,0,8,2] [] [] t54875 = true := by
  decide +kernel
def t54874 : CertTree := (.conflictDup 1 3 6 8)
theorem t54874_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,3,8,0,2] [] [] t54874 = true := by
  decide +kernel
def t54873 : CertTree := (.advance 5 7 t90943)
theorem t54873_ok : checkTreeNode 11 72 9 [1,4,7,0,8,6,3,0,0,2] [] [] t54873 = true := by
  dsimp only [t54873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90943_ok]
  decide +kernel
def t54872 : CertTree := (.advance 5 7 t90942)
theorem t54872_ok : checkTreeNode 11 72 9 [1,4,7,8,0,6,3,0,0,2] [] [] t54872 = true := by
  dsimp only [t54872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90942_ok]
  decide +kernel
def t54871 : CertTree := (.dual 8 [(1,p 0xaaa520e21061e68a41842082102),(1,p 0x1521081a2108)] [])
theorem t54871_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,3,0,0,2] [8] [] t54871 = true := by
  decide +kernel
def t28245 : CertTree := (.conflictDup 6 8 8 10)
theorem t28245_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,3,6,7,2] [] [] t28245 = true := by
  decide +kernel
def t28244 : CertTree := (.branch false t54906 [(2,t54907),(3,t54908),(4,t54909),(8,t54910)])
theorem t28244_ok : checkTreeNode 11 72 8 [1,4,0,0,0,7,3,6,0,2] [] [] t28244 = true := by
  dsimp only [t28244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54906_ok,t54907_ok,t54908_ok,t54909_ok,t54910_ok]
  decide +kernel
def t28243 : CertTree := (.branch false t54901 [(2,t54902),(3,t54903),(5,t54904),(8,t54905)])
theorem t28243_ok : checkTreeNode 11 72 8 [1,4,0,0,7,0,3,6,0,2] [] [] t28243 = true := by
  dsimp only [t28243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54901_ok,t54902_ok,t54903_ok,t54904_ok,t54905_ok]
  decide +kernel
def t28242 : CertTree := (.branch false t54896 [(2,t54897),(4,t54898),(5,t54899),(8,t54900)])
theorem t28242_ok : checkTreeNode 11 72 8 [1,4,0,7,0,0,3,6,0,2] [] [] t28242 = true := by
  dsimp only [t28242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54896_ok,t54897_ok,t54898_ok,t54899_ok,t54900_ok]
  decide +kernel
def t28241 : CertTree := (.branch false t54891 [(3,t54892),(4,t54893),(5,t54894),(8,t54895)])
theorem t28241_ok : checkTreeNode 11 72 8 [1,4,7,0,0,0,3,6,0,2] [] [] t28241 = true := by
  dsimp only [t28241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54891_ok,t54892_ok,t54893_ok,t54894_ok,t54895_ok]
  decide +kernel
def t28240 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t28240_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,3,6,0,2] [7] [] t28240 = true := by
  decide +kernel
def t28239 : CertTree := (.conflictDup 5 7 8 10)
theorem t28239_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,3,0,7,2] [] [] t28239 = true := by
  decide +kernel
def t28238 : CertTree := (.branch false t54886 [(2,t54887),(3,t54888),(4,t54889),(8,t54890)])
theorem t28238_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,3,7,0,2] [] [] t28238 = true := by
  dsimp only [t28238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54886_ok,t54887_ok,t54888_ok,t54889_ok,t54890_ok]
  decide +kernel
def t28237 : CertTree := (.branch false t54881 [(2,t54882),(3,t54883),(7,t54884),(8,t54885)])
theorem t28237_ok : checkTreeNode 11 72 8 [1,4,0,0,7,6,3,0,0,2] [] [] t28237 = true := by
  dsimp only [t28237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54881_ok,t54882_ok,t54883_ok,t54884_ok,t54885_ok]
  decide +kernel
def t28236 : CertTree := (.branch false t54876 [(2,t54877),(4,t54878),(7,t54879),(8,t54880)])
theorem t28236_ok : checkTreeNode 11 72 8 [1,4,0,7,0,6,3,0,0,2] [] [] t28236 = true := by
  dsimp only [t28236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54876_ok,t54877_ok,t54878_ok,t54879_ok,t54880_ok]
  decide +kernel
def t28235 : CertTree := (.branch false t54871 [(3,t54872),(4,t54873),(7,t54874),(8,t54875)])
theorem t28235_ok : checkTreeNode 11 72 8 [1,4,7,0,0,6,3,0,0,2] [] [] t28235 = true := by
  dsimp only [t28235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54871_ok,t54872_ok,t54873_ok,t54874_ok,t54875_ok]
  decide +kernel
def t28234 : CertTree := (.dual 10000 [(1154,p 0x1554a41c420c3cf24418820c2),(384,p 0xaa2420e3cb1c318818c2),(385,p 0x2a42103491c318818c2),(769,p 0x54842059218c6)] [])
theorem t28234_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,3,0,0,2] [7] [] t28234 = true := by
  decide +kernel
def t11737 : CertTree := (.branch false t28240 [(2,t28241),(3,t28242),(4,t28243),(5,t28244),(8,t28245)])
theorem t11737_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,3,6,0,2] [] [] t11737 = true := by
  dsimp only [t11737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28240_ok,t28241_ok,t28242_ok,t28243_ok,t28244_ok,t28245_ok]
  decide +kernel
def t11736 : CertTree := (.branch false t28234 [(2,t28235),(3,t28236),(4,t28237),(7,t28238),(8,t28239)])
theorem t11736_ok : checkTreeNode 11 72 7 [1,4,0,0,0,6,3,0,0,2] [] [] t11736 = true := by
  dsimp only [t11736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28234_ok,t28235_ok,t28236_ok,t28237_ok,t28238_ok,t28239_ok]
  decide +kernel
end Pure11L72
