import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210406 : CertTree := (.conflictDup 2 4 7 10)
theorem t210406_ok : checkTreeNode 12 85 17 [1,6,16,10,4,8,9,11,13,2,3] [] [] t210406 = true := by
  decide +kernel
def t210405 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210405_ok : checkTreeNode 12 85 17 [1,6,0,10,4,8,9,11,13,2,3] [16] [] t210405 = true := by
  decide +kernel
def t210404 : CertTree := (.conflictDup 2 4 7 9)
theorem t210404_ok : checkTreeNode 12 85 17 [1,6,16,8,4,10,9,11,13,2,3] [] [] t210404 = true := by
  decide +kernel
def t210403 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210403_ok : checkTreeNode 12 85 17 [1,6,0,8,4,10,9,11,13,2,3] [16] [] t210403 = true := by
  decide +kernel
def t208852 : CertTree := (.branch false t210405 [(2,t210406)])
theorem t208852_ok : checkTreeNode 12 85 16 [1,6,0,10,4,8,9,11,13,2,3] [] [] t208852 = true := by
  dsimp only [t208852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210405_ok,t210406_ok]
  decide +kernel
def t208851 : CertTree := (.conflictDup 0 3 7 10)
theorem t208851_ok : checkTreeNode 12 85 16 [1,6,15,8,4,14,10,9,11,2,3] [] [] t208851 = true := by
  decide +kernel
def t208850 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208850_ok : checkTreeNode 12 85 16 [1,6,0,8,4,14,10,9,11,2,3] [15] [] t208850 = true := by
  decide +kernel
def t208849 : CertTree := (.branch false t210403 [(2,t210404)])
theorem t208849_ok : checkTreeNode 12 85 16 [1,6,0,8,4,10,9,11,13,2,3] [] [] t208849 = true := by
  dsimp only [t208849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210403_ok,t210404_ok]
  decide +kernel
def t203648 : CertTree := (.conflictDup 3 5 8 11)
theorem t203648_ok : checkTreeNode 12 85 15 [1,6,10,14,4,8,11,9,13,2,3] [] [] t203648 = true := by
  decide +kernel
def t203647 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t203647_ok : checkTreeNode 12 85 15 [1,6,10,0,4,8,11,9,13,2,3] [14] [] t203647 = true := by
  decide +kernel
def t203646 : CertTree := (.advance 8 10 t208852)
theorem t203646_ok : checkTreeNode 12 85 15 [1,6,0,10,4,8,9,11,13,2,3] [] [] t203646 = true := by
  dsimp only [t203646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208852_ok]
  decide +kernel
def t203645 : CertTree := (.conflictDup 1 4 7 10)
theorem t203645_ok : checkTreeNode 12 85 15 [1,6,11,9,4,8,0,10,14,2,3] [] [] t203645 = true := by
  decide +kernel
def t203644 : CertTree := (.conflictDup 2 5 6 8)
theorem t203644_ok : checkTreeNode 12 85 15 [1,6,11,9,4,8,14,10,0,2,3] [] [] t203644 = true := by
  decide +kernel
def t203643 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203643_ok : checkTreeNode 12 85 15 [1,6,11,9,4,8,0,10,0,2,3] [14] [] t203643 = true := by
  decide +kernel
def t203642 : CertTree := (.branch false t208850 [(2,t208851)])
theorem t203642_ok : checkTreeNode 12 85 15 [1,6,0,8,4,14,10,9,11,2,3] [] [] t203642 = true := by
  dsimp only [t203642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208850_ok,t208851_ok]
  decide +kernel
def t203641 : CertTree := (.conflictDup 2 4 7 10)
theorem t203641_ok : checkTreeNode 12 85 15 [1,6,14,8,4,0,10,9,11,2,3] [] [] t203641 = true := by
  decide +kernel
def t203640 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203640_ok : checkTreeNode 12 85 15 [1,6,0,8,4,0,10,9,11,2,3] [14] [] t203640 = true := by
  decide +kernel
def t203639 : CertTree := (.conflictDup 3 6 7 11)
theorem t203639_ok : checkTreeNode 12 85 15 [1,6,0,8,4,14,9,10,11,2,3] [] [] t203639 = true := by
  decide +kernel
def t203638 : CertTree := (.conflictDup 2 5 7 11)
theorem t203638_ok : checkTreeNode 12 85 15 [1,6,14,8,4,0,9,10,11,2,3] [] [] t203638 = true := by
  decide +kernel
def t203637 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203637_ok : checkTreeNode 12 85 15 [1,6,0,8,4,0,9,10,11,2,3] [14] [] t203637 = true := by
  decide +kernel
def t203636 : CertTree := (.advance 8 10 t208849)
theorem t203636_ok : checkTreeNode 12 85 15 [1,6,0,8,4,10,9,11,13,2,3] [] [] t203636 = true := by
  dsimp only [t203636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208849_ok]
  decide +kernel
def t191252 : CertTree := (.conflictDup 5 7 8 11)
theorem t191252_ok : checkTreeNode 12 85 14 [1,6,0,11,4,8,10,9,13,2,3] [] [] t191252 = true := by
  decide +kernel
def t191251 : CertTree := (.conflictDup 1 3 6 8)
theorem t191251_ok : checkTreeNode 12 85 14 [1,6,13,11,4,8,10,9,0,2,3] [] [] t191251 = true := by
  decide +kernel
def t191250 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191250_ok : checkTreeNode 12 85 14 [1,6,0,11,4,8,10,9,0,2,3] [13] [] t191250 = true := by
  decide +kernel
def t191249 : CertTree := (.conflictDup 3 6 7 9)
theorem t191249_ok : checkTreeNode 12 85 14 [1,6,0,10,4,8,11,9,13,2,3] [] [] t191249 = true := by
  decide +kernel
def t191248 : CertTree := (.conflictDup 0 3 6 8)
theorem t191248_ok : checkTreeNode 12 85 14 [1,6,13,10,4,8,11,9,0,2,3] [] [] t191248 = true := by
  decide +kernel
def t191247 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191247_ok : checkTreeNode 12 85 14 [1,6,0,10,4,8,11,9,0,2,3] [13] [] t191247 = true := by
  decide +kernel
def t191246 : CertTree := (.conflictDup 0 3 8 11)
theorem t191246_ok : checkTreeNode 12 85 14 [1,6,11,10,4,8,0,9,13,2,3] [] [] t191246 = true := by
  decide +kernel
def t191245 : CertTree := (.conflictDup 3 6 6 8)
theorem t191245_ok : checkTreeNode 12 85 14 [1,6,11,10,4,8,13,9,0,2,3] [] [] t191245 = true := by
  decide +kernel
def t191244 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191244_ok : checkTreeNode 12 85 14 [1,6,11,10,4,8,0,9,0,2,3] [13] [] t191244 = true := by
  decide +kernel
def t191243 : CertTree := (.branch false t203647 [(3,t203648)])
theorem t191243_ok : checkTreeNode 12 85 14 [1,6,10,0,4,8,11,9,13,2,3] [] [] t191243 = true := by
  dsimp only [t191243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203647_ok,t203648_ok]
  decide +kernel
def t191242 : CertTree := (.conflictDup 2 4 4 7)
theorem t191242_ok : checkTreeNode 12 85 14 [1,6,10,13,4,8,11,9,0,2,3] [] [] t191242 = true := by
  decide +kernel
def t191241 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191241_ok : checkTreeNode 12 85 14 [1,6,10,0,4,8,11,9,0,2,3] [13] [] t191241 = true := by
  decide +kernel
def t191240 : CertTree := (.conflictDup 3 5 8 10)
theorem t191240_ok : checkTreeNode 12 85 14 [1,6,10,11,4,8,0,9,13,2,3] [] [] t191240 = true := by
  decide +kernel
def t191239 : CertTree := (.conflictDup 2 4 5 7)
theorem t191239_ok : checkTreeNode 12 85 14 [1,6,10,11,4,8,13,9,0,2,3] [] [] t191239 = true := by
  decide +kernel
def t191238 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191238_ok : checkTreeNode 12 85 14 [1,6,10,11,4,8,0,9,0,2,3] [13] [] t191238 = true := by
  decide +kernel
def t191237 : CertTree := (.conflictDup 3 5 8 10)
theorem t191237_ok : checkTreeNode 12 85 14 [1,6,0,11,4,8,9,10,13,2,3] [] [] t191237 = true := by
  decide +kernel
def t191236 : CertTree := (.conflictDup 1 3 6 8)
theorem t191236_ok : checkTreeNode 12 85 14 [1,6,13,11,4,8,9,10,0,2,3] [] [] t191236 = true := by
  decide +kernel
def t191235 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191235_ok : checkTreeNode 12 85 14 [1,6,0,11,4,8,9,10,0,2,3] [13] [] t191235 = true := by
  decide +kernel
def t191234 : CertTree := (.advance 3 5 t203646)
theorem t191234_ok : checkTreeNode 12 85 14 [1,6,0,10,4,8,9,11,13,2,3] [] [] t191234 = true := by
  dsimp only [t191234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203646_ok]
  decide +kernel
def t191233 : CertTree := (.conflictDup 0 3 6 8)
theorem t191233_ok : checkTreeNode 12 85 14 [1,6,13,10,4,8,9,11,0,2,3] [] [] t191233 = true := by
  decide +kernel
def t191232 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191232_ok : checkTreeNode 12 85 14 [1,6,0,10,4,8,9,11,0,2,3] [13] [] t191232 = true := by
  decide +kernel
def t191231 : CertTree := (.branch false t203643 [(6,t203644),(8,t203645)])
theorem t191231_ok : checkTreeNode 12 85 14 [1,6,11,9,4,8,0,10,0,2,3] [] [] t191231 = true := by
  dsimp only [t191231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203643_ok,t203644_ok,t203645_ok]
  decide +kernel
def t191230 : CertTree := (.conflictDup 1 3 8 10)
theorem t191230_ok : checkTreeNode 12 85 14 [1,6,9,0,4,8,11,10,13,2,3] [] [] t191230 = true := by
  decide +kernel
def t191229 : CertTree := (.conflictDup 0 4 5 8)
theorem t191229_ok : checkTreeNode 12 85 14 [1,6,9,13,4,8,11,10,0,2,3] [] [] t191229 = true := by
  decide +kernel
def t191228 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191228_ok : checkTreeNode 12 85 14 [1,6,9,0,4,8,11,10,0,2,3] [13] [] t191228 = true := by
  decide +kernel
def t191227 : CertTree := (.conflictDup 5 7 8 11)
theorem t191227_ok : checkTreeNode 12 85 14 [1,6,9,0,4,8,10,11,13,2,3] [] [] t191227 = true := by
  decide +kernel
def t191226 : CertTree := (.conflictDup 0 4 5 8)
theorem t191226_ok : checkTreeNode 12 85 14 [1,6,9,13,4,8,10,11,0,2,3] [] [] t191226 = true := by
  decide +kernel
def t191225 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191225_ok : checkTreeNode 12 85 14 [1,6,9,0,4,8,10,11,0,2,3] [13] [] t191225 = true := by
  decide +kernel
def t191224 : CertTree := (.branch false t203640 [(2,t203641),(5,t203642)])
theorem t191224_ok : checkTreeNode 12 85 14 [1,6,0,8,4,0,10,9,11,2,3] [] [] t191224 = true := by
  dsimp only [t191224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203640_ok,t203641_ok,t203642_ok]
  decide +kernel
def t191223 : CertTree := (.conflictDup 4 6 8 10)
theorem t191223_ok : checkTreeNode 12 85 14 [1,6,0,8,4,11,10,9,13,2,3] [] [] t191223 = true := by
  decide +kernel
def t191222 : CertTree := (.conflictDup 1 3 6 8)
theorem t191222_ok : checkTreeNode 12 85 14 [1,6,13,8,4,11,10,9,0,2,3] [] [] t191222 = true := by
  decide +kernel
def t191221 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191221_ok : checkTreeNode 12 85 14 [1,6,0,8,4,11,10,9,0,2,3] [13] [] t191221 = true := by
  decide +kernel
def t191220 : CertTree := (.conflictDup 3 6 7 9)
theorem t191220_ok : checkTreeNode 12 85 14 [1,6,0,8,4,10,11,9,13,2,3] [] [] t191220 = true := by
  decide +kernel
def t191219 : CertTree := (.conflictDup 0 3 6 8)
theorem t191219_ok : checkTreeNode 12 85 14 [1,6,13,8,4,10,11,9,0,2,3] [] [] t191219 = true := by
  decide +kernel
def t191218 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191218_ok : checkTreeNode 12 85 14 [1,6,0,8,4,10,11,9,0,2,3] [13] [] t191218 = true := by
  decide +kernel
def t191217 : CertTree := (.branch false t203637 [(2,t203638),(5,t203639)])
theorem t191217_ok : checkTreeNode 12 85 14 [1,6,0,8,4,0,9,10,11,2,3] [] [] t191217 = true := by
  dsimp only [t191217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203637_ok,t203638_ok,t203639_ok]
  decide +kernel
def t191216 : CertTree := (.conflictDup 4 6 8 10)
theorem t191216_ok : checkTreeNode 12 85 14 [1,6,0,8,4,11,9,10,13,2,3] [] [] t191216 = true := by
  decide +kernel
def t191215 : CertTree := (.conflictDup 1 3 6 8)
theorem t191215_ok : checkTreeNode 12 85 14 [1,6,13,8,4,11,9,10,0,2,3] [] [] t191215 = true := by
  decide +kernel
def t191214 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191214_ok : checkTreeNode 12 85 14 [1,6,0,8,4,11,9,10,0,2,3] [13] [] t191214 = true := by
  decide +kernel
def t191213 : CertTree := (.advance 4 6 t203636)
theorem t191213_ok : checkTreeNode 12 85 14 [1,6,0,8,4,10,9,11,13,2,3] [] [] t191213 = true := by
  dsimp only [t191213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203636_ok]
  decide +kernel
def t191212 : CertTree := (.conflictDup 0 3 6 8)
theorem t191212_ok : checkTreeNode 12 85 14 [1,6,13,8,4,10,9,11,0,2,3] [] [] t191212 = true := by
  decide +kernel
def t191211 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191211_ok : checkTreeNode 12 85 14 [1,6,0,8,4,10,9,11,0,2,3] [13] [] t191211 = true := by
  decide +kernel
def t191210 : CertTree := (.conflictDup 2 4 8 11)
theorem t191210_ok : checkTreeNode 12 85 14 [1,6,10,8,4,0,9,11,13,2,3] [] [] t191210 = true := by
  decide +kernel
def t191209 : CertTree := (.conflictDup 2 5 5 7)
theorem t191209_ok : checkTreeNode 12 85 14 [1,6,10,8,4,13,9,11,0,2,3] [] [] t191209 = true := by
  decide +kernel
def t191208 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191208_ok : checkTreeNode 12 85 14 [1,6,10,8,4,0,9,11,0,2,3] [13] [] t191208 = true := by
  decide +kernel
def t166530 : CertTree := (.branch false t191250 [(2,t191251),(8,t191252)])
theorem t166530_ok : checkTreeNode 12 85 13 [1,6,0,11,4,8,10,9,0,2,3] [] [] t166530 = true := by
  dsimp only [t166530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191250_ok,t191251_ok,t191252_ok]
  decide +kernel
def t166529 : CertTree := (.branch false t191247 [(2,t191248),(8,t191249)])
theorem t166529_ok : checkTreeNode 12 85 13 [1,6,0,10,4,8,11,9,0,2,3] [] [] t166529 = true := by
  dsimp only [t166529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191247_ok,t191248_ok,t191249_ok]
  decide +kernel
def t166528 : CertTree := (.branch false t191244 [(6,t191245),(8,t191246)])
theorem t166528_ok : checkTreeNode 12 85 13 [1,6,11,10,4,8,0,9,0,2,3] [] [] t166528 = true := by
  dsimp only [t166528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191244_ok,t191245_ok,t191246_ok]
  decide +kernel
def t166527 : CertTree := (.branch false t191241 [(3,t191242),(8,t191243)])
theorem t166527_ok : checkTreeNode 12 85 13 [1,6,10,0,4,8,11,9,0,2,3] [] [] t166527 = true := by
  dsimp only [t166527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191241_ok,t191242_ok,t191243_ok]
  decide +kernel
def t166526 : CertTree := (.branch false t191238 [(6,t191239),(8,t191240)])
theorem t166526_ok : checkTreeNode 12 85 13 [1,6,10,11,4,8,0,9,0,2,3] [] [] t166526 = true := by
  dsimp only [t166526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191238_ok,t191239_ok,t191240_ok]
  decide +kernel
def t166525 : CertTree := (.branch false t191235 [(2,t191236),(8,t191237)])
theorem t166525_ok : checkTreeNode 12 85 13 [1,6,0,11,4,8,9,10,0,2,3] [] [] t166525 = true := by
  dsimp only [t166525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191235_ok,t191236_ok,t191237_ok]
  decide +kernel
def t166524 : CertTree := (.branch false t191232 [(2,t191233),(8,t191234)])
theorem t166524_ok : checkTreeNode 12 85 13 [1,6,0,10,4,8,9,11,0,2,3] [] [] t166524 = true := by
  dsimp only [t166524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191232_ok,t191233_ok,t191234_ok]
  decide +kernel
def t166523 : CertTree := (.advance 3 5 t191231)
theorem t166523_ok : checkTreeNode 12 85 13 [1,6,11,9,4,8,0,10,0,2,3] [] [] t166523 = true := by
  dsimp only [t166523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191231_ok]
  decide +kernel
def t166522 : CertTree := (.branch false t191228 [(3,t191229),(8,t191230)])
theorem t166522_ok : checkTreeNode 12 85 13 [1,6,9,0,4,8,11,10,0,2,3] [] [] t166522 = true := by
  dsimp only [t166522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191228_ok,t191229_ok,t191230_ok]
  decide +kernel
def t166521 : CertTree := (.branch false t191225 [(3,t191226),(8,t191227)])
theorem t166521_ok : checkTreeNode 12 85 13 [1,6,9,0,4,8,10,11,0,2,3] [] [] t166521 = true := by
  dsimp only [t166521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191225_ok,t191226_ok,t191227_ok]
  decide +kernel
def t166520 : CertTree := (.advance 8 10 t191224)
theorem t166520_ok : checkTreeNode 12 85 13 [1,6,0,8,4,0,10,9,11,2,3] [] [] t166520 = true := by
  dsimp only [t166520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191224_ok]
  decide +kernel
def t166519 : CertTree := (.branch false t191221 [(2,t191222),(8,t191223)])
theorem t166519_ok : checkTreeNode 12 85 13 [1,6,0,8,4,11,10,9,0,2,3] [] [] t166519 = true := by
  dsimp only [t166519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191221_ok,t191222_ok,t191223_ok]
  decide +kernel
def t166518 : CertTree := (.branch false t191218 [(2,t191219),(8,t191220)])
theorem t166518_ok : checkTreeNode 12 85 13 [1,6,0,8,4,10,11,9,0,2,3] [] [] t166518 = true := by
  dsimp only [t166518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191218_ok,t191219_ok,t191220_ok]
  decide +kernel
def t166517 : CertTree := (.advance 8 10 t191217)
theorem t166517_ok : checkTreeNode 12 85 13 [1,6,0,8,4,0,9,10,11,2,3] [] [] t166517 = true := by
  dsimp only [t166517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191217_ok]
  decide +kernel
def t166516 : CertTree := (.branch false t191214 [(2,t191215),(8,t191216)])
theorem t166516_ok : checkTreeNode 12 85 13 [1,6,0,8,4,11,9,10,0,2,3] [] [] t166516 = true := by
  dsimp only [t166516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191214_ok,t191215_ok,t191216_ok]
  decide +kernel
def t166515 : CertTree := (.branch false t191211 [(2,t191212),(8,t191213)])
theorem t166515_ok : checkTreeNode 12 85 13 [1,6,0,8,4,10,9,11,0,2,3] [] [] t166515 = true := by
  dsimp only [t166515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191211_ok,t191212_ok,t191213_ok]
  decide +kernel
def t166514 : CertTree := (.branch false t191208 [(5,t191209),(8,t191210)])
theorem t166514_ok : checkTreeNode 12 85 13 [1,6,10,8,4,0,9,11,0,2,3] [] [] t166514 = true := by
  dsimp only [t166514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191208_ok,t191209_ok,t191210_ok]
  decide +kernel
def t166513 : CertTree := (.conflictDup 4 6 8 11)
theorem t166513_ok : checkTreeNode 12 85 13 [1,6,8,0,4,12,10,9,11,2,3] [] [] t166513 = true := by
  decide +kernel
def t166512 : CertTree := (.conflictDup 3 5 8 11)
theorem t166512_ok : checkTreeNode 12 85 13 [1,6,8,12,4,0,10,9,11,2,3] [] [] t166512 = true := by
  decide +kernel
def t166511 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t166511_ok : checkTreeNode 12 85 13 [1,6,8,0,4,0,10,9,11,2,3] [12] [] t166511 = true := by
  decide +kernel
def t166510 : CertTree := (.conflictDup 4 6 8 11)
theorem t166510_ok : checkTreeNode 12 85 13 [1,6,8,0,4,12,9,10,11,2,3] [] [] t166510 = true := by
  decide +kernel
def t166509 : CertTree := (.conflictDup 3 5 8 11)
theorem t166509_ok : checkTreeNode 12 85 13 [1,6,8,12,4,0,9,10,11,2,3] [] [] t166509 = true := by
  decide +kernel
def t166508 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t166508_ok : checkTreeNode 12 85 13 [1,6,8,0,4,0,9,10,11,2,3] [12] [] t166508 = true := by
  decide +kernel
def t166507 : CertTree := (.conflictDup 1 3 8 10)
theorem t166507_ok : checkTreeNode 12 85 13 [1,6,8,0,4,9,11,10,12,2,3] [] [] t166507 = true := by
  decide +kernel
def t166506 : CertTree := (.conflictDup 1 5 5 8)
theorem t166506_ok : checkTreeNode 12 85 13 [1,6,8,12,4,9,11,10,0,2,3] [] [] t166506 = true := by
  decide +kernel
def t166505 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166505_ok : checkTreeNode 12 85 13 [1,6,8,0,4,9,11,10,0,2,3] [12] [] t166505 = true := by
  decide +kernel
def t166504 : CertTree := (.conflictDup 1 3 8 10)
theorem t166504_ok : checkTreeNode 12 85 13 [1,6,8,0,4,9,10,11,12,2,3] [] [] t166504 = true := by
  decide +kernel
def t166503 : CertTree := (.conflictDup 1 5 5 8)
theorem t166503_ok : checkTreeNode 12 85 13 [1,6,8,12,4,9,10,11,0,2,3] [] [] t166503 = true := by
  decide +kernel
def t166502 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166502_ok : checkTreeNode 12 85 13 [1,6,8,0,4,9,10,11,0,2,3] [12] [] t166502 = true := by
  decide +kernel
def t130638 : CertTree := (.conflictDup 4 7 7 10)
theorem t130638_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,10,9,11,2,3] [] [] t130638 = true := by
  decide +kernel
def t130637 : CertTree := (.advance 4 6 t166530)
theorem t130637_ok : checkTreeNode 12 85 12 [1,6,0,11,4,8,10,9,0,2,3] [] [] t130637 = true := by
  dsimp only [t130637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166530_ok]
  decide +kernel
def t130636 : CertTree := (.conflictDup 0 3 5 7)
theorem t130636_ok : checkTreeNode 12 85 12 [1,6,11,0,4,8,10,9,0,2,3] [] [] t130636 = true := by
  decide +kernel
def t130635 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130635_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,10,9,0,2,3] [11] [] t130635 = true := by
  decide +kernel
def t130634 : CertTree := (.conflictDup 3 6 7 10)
theorem t130634_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,0,9,11,2,3] [] [] t130634 = true := by
  decide +kernel
def t130633 : CertTree := (.advance 4 6 t166529)
theorem t130633_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,11,9,0,2,3] [] [] t130633 = true := by
  dsimp only [t130633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166529_ok]
  decide +kernel
def t130632 : CertTree := (.advance 4 6 t166528)
theorem t130632_ok : checkTreeNode 12 85 12 [1,6,11,10,4,8,0,9,0,2,3] [] [] t130632 = true := by
  dsimp only [t130632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166528_ok]
  decide +kernel
def t130631 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130631_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,0,9,0,2,3] [11] [] t130631 = true := by
  decide +kernel
def t130630 : CertTree := (.conflictDup 1 3 8 11)
theorem t130630_ok : checkTreeNode 12 85 12 [1,6,10,0,4,8,0,9,11,2,3] [] [] t130630 = true := by
  decide +kernel
def t130629 : CertTree := (.advance 4 6 t166527)
theorem t130629_ok : checkTreeNode 12 85 12 [1,6,10,0,4,8,11,9,0,2,3] [] [] t130629 = true := by
  dsimp only [t130629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166527_ok]
  decide +kernel
def t130628 : CertTree := (.advance 4 6 t166526)
theorem t130628_ok : checkTreeNode 12 85 12 [1,6,10,11,4,8,0,9,0,2,3] [] [] t130628 = true := by
  dsimp only [t130628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166526_ok]
  decide +kernel
def t130627 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130627_ok : checkTreeNode 12 85 12 [1,6,10,0,4,8,0,9,0,2,3] [11] [] t130627 = true := by
  decide +kernel
def t130626 : CertTree := (.conflictDup 4 7 7 9)
theorem t130626_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,9,10,11,2,3] [] [] t130626 = true := by
  decide +kernel
def t130625 : CertTree := (.advance 4 6 t166525)
theorem t130625_ok : checkTreeNode 12 85 12 [1,6,0,11,4,8,9,10,0,2,3] [] [] t130625 = true := by
  dsimp only [t130625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166525_ok]
  decide +kernel
def t130624 : CertTree := (.conflictDup 1 3 5 7)
theorem t130624_ok : checkTreeNode 12 85 12 [1,6,11,0,4,8,9,10,0,2,3] [] [] t130624 = true := by
  decide +kernel
def t130623 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130623_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,9,10,0,2,3] [11] [] t130623 = true := by
  decide +kernel
def t130622 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t130622_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,9,0,11,2,3] [] [] t130622 = true := by
  decide +kernel
def t130621 : CertTree := (.advance 4 6 t166524)
theorem t130621_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,9,11,0,2,3] [] [] t130621 = true := by
  dsimp only [t130621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166524_ok]
  decide +kernel
def t130620 : CertTree := (.conflictDup 1 3 5 7)
theorem t130620_ok : checkTreeNode 12 85 12 [1,6,11,10,4,8,9,0,0,2,3] [] [] t130620 = true := by
  decide +kernel
def t130619 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130619_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,9,0,0,2,3] [11] [] t130619 = true := by
  decide +kernel
def t130618 : CertTree := (.conflictDup 3 5 8 10)
theorem t130618_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,0,10,11,2,3] [] [] t130618 = true := by
  decide +kernel
def t130617 : CertTree := (.conflictDup 3 6 6 8)
theorem t130617_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,11,10,0,2,3] [] [] t130617 = true := by
  decide +kernel
def t130616 : CertTree := (.advance 4 6 t166523)
theorem t130616_ok : checkTreeNode 12 85 12 [1,6,11,9,4,8,0,10,0,2,3] [] [] t130616 = true := by
  dsimp only [t130616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166523_ok]
  decide +kernel
def t130615 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130615_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,0,10,0,2,3] [11] [] t130615 = true := by
  decide +kernel
def t130614 : CertTree := (.conflictDup 3 5 8 10)
theorem t130614_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,10,0,11,2,3] [] [] t130614 = true := by
  decide +kernel
def t130613 : CertTree := (.conflictDup 3 6 6 8)
theorem t130613_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,10,11,0,2,3] [] [] t130613 = true := by
  decide +kernel
def t130612 : CertTree := (.conflictDup 0 3 5 7)
theorem t130612_ok : checkTreeNode 12 85 12 [1,6,11,9,4,8,10,0,0,2,3] [] [] t130612 = true := by
  decide +kernel
def t130611 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130611_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,10,0,0,2,3] [11] [] t130611 = true := by
  decide +kernel
def t130610 : CertTree := (.conflictDup 0 3 8 11)
theorem t130610_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,0,10,11,2,3] [] [] t130610 = true := by
  decide +kernel
def t130609 : CertTree := (.advance 4 6 t166522)
theorem t130609_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,11,10,0,2,3] [] [] t130609 = true := by
  dsimp only [t130609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166522_ok]
  decide +kernel
def t130608 : CertTree := (.conflictDup 1 3 3 5)
theorem t130608_ok : checkTreeNode 12 85 12 [1,6,9,11,4,8,0,10,0,2,3] [] [] t130608 = true := by
  decide +kernel
def t130607 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130607_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,0,10,0,2,3] [11] [] t130607 = true := by
  decide +kernel
def t130606 : CertTree := (.conflictDup 0 3 8 11)
theorem t130606_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,10,0,11,2,3] [] [] t130606 = true := by
  decide +kernel
def t130605 : CertTree := (.advance 4 6 t166521)
theorem t130605_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,10,11,0,2,3] [] [] t130605 = true := by
  dsimp only [t130605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166521_ok]
  decide +kernel
def t130604 : CertTree := (.conflictDup 1 3 3 5)
theorem t130604_ok : checkTreeNode 12 85 12 [1,6,9,11,4,8,10,0,0,2,3] [] [] t130604 = true := by
  decide +kernel
def t130603 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t130603_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,10,0,0,2,3] [11] [] t130603 = true := by
  decide +kernel
def t130602 : CertTree := (.advance 3 5 t166520)
theorem t130602_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,10,9,11,2,3] [] [] t130602 = true := by
  dsimp only [t130602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166520_ok]
  decide +kernel
def t130601 : CertTree := (.advance 3 5 t166519)
theorem t130601_ok : checkTreeNode 12 85 12 [1,6,0,8,4,11,10,9,0,2,3] [] [] t130601 = true := by
  dsimp only [t130601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166519_ok]
  decide +kernel
def t130600 : CertTree := (.conflictDup 2 4 6 8)
theorem t130600_ok : checkTreeNode 12 85 12 [1,6,11,8,4,0,10,9,0,2,3] [] [] t130600 = true := by
  decide +kernel
def t130599 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130599_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,10,9,0,2,3] [11] [] t130599 = true := by
  decide +kernel
def t130598 : CertTree := (.conflictDup 3 6 7 10)
theorem t130598_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,0,9,11,2,3] [] [] t130598 = true := by
  decide +kernel
def t130597 : CertTree := (.advance 3 5 t166518)
theorem t130597_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,11,9,0,2,3] [] [] t130597 = true := by
  dsimp only [t130597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166518_ok]
  decide +kernel
def t130596 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t130596_ok : checkTreeNode 12 85 12 [1,6,11,8,4,10,0,9,0,2,3] [] [] t130596 = true := by
  decide +kernel
def t130595 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130595_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,0,9,0,2,3] [11] [] t130595 = true := by
  decide +kernel
def t130594 : CertTree := (.advance 3 5 t166517)
theorem t130594_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,9,10,11,2,3] [] [] t130594 = true := by
  dsimp only [t130594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166517_ok]
  decide +kernel
def t130593 : CertTree := (.advance 3 5 t166516)
theorem t130593_ok : checkTreeNode 12 85 12 [1,6,0,8,4,11,9,10,0,2,3] [] [] t130593 = true := by
  dsimp only [t130593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166516_ok]
  decide +kernel
def t130592 : CertTree := (.conflictDup 2 4 6 8)
theorem t130592_ok : checkTreeNode 12 85 12 [1,6,11,8,4,0,9,10,0,2,3] [] [] t130592 = true := by
  decide +kernel
def t130591 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130591_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,9,10,0,2,3] [11] [] t130591 = true := by
  decide +kernel
def t130590 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t130590_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,9,0,11,2,3] [] [] t130590 = true := by
  decide +kernel
def t130589 : CertTree := (.advance 3 5 t166515)
theorem t130589_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,9,11,0,2,3] [] [] t130589 = true := by
  dsimp only [t130589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166515_ok]
  decide +kernel
def t130588 : CertTree := (.conflictDup 2 4 5 7)
theorem t130588_ok : checkTreeNode 12 85 12 [1,6,11,8,4,10,9,0,0,2,3] [] [] t130588 = true := by
  decide +kernel
def t130587 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130587_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,9,0,0,2,3] [11] [] t130587 = true := by
  decide +kernel
def t130586 : CertTree := (.conflictDup 1 3 8 11)
theorem t130586_ok : checkTreeNode 12 85 12 [1,6,10,8,4,0,9,0,11,2,3] [] [] t130586 = true := by
  decide +kernel
def t130585 : CertTree := (.advance 3 5 t166514)
theorem t130585_ok : checkTreeNode 12 85 12 [1,6,10,8,4,0,9,11,0,2,3] [] [] t130585 = true := by
  dsimp only [t130585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166514_ok]
  decide +kernel
def t130584 : CertTree := (.conflictDup 1 4 4 7)
theorem t130584_ok : checkTreeNode 12 85 12 [1,6,10,8,4,11,9,0,0,2,3] [] [] t130584 = true := by
  decide +kernel
def t130583 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t130583_ok : checkTreeNode 12 85 12 [1,6,10,8,4,0,9,0,0,2,3] [11] [] t130583 = true := by
  decide +kernel
def t130582 : CertTree := (.conflictDup 4 6 8 10)
theorem t130582_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,0,10,11,2,3] [] [] t130582 = true := by
  decide +kernel
def t130581 : CertTree := (.conflictDup 3 6 6 8)
theorem t130581_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,11,10,0,2,3] [] [] t130581 = true := by
  decide +kernel
def t130580 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t130580_ok : checkTreeNode 12 85 12 [1,6,11,8,4,9,0,10,0,2,3] [] [] t130580 = true := by
  decide +kernel
def t130579 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130579_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,0,10,0,2,3] [11] [] t130579 = true := by
  decide +kernel
def t130578 : CertTree := (.conflictDup 4 6 8 10)
theorem t130578_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,10,0,11,2,3] [] [] t130578 = true := by
  decide +kernel
def t130577 : CertTree := (.conflictDup 3 6 6 8)
theorem t130577_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,10,11,0,2,3] [] [] t130577 = true := by
  decide +kernel
def t130576 : CertTree := (.conflictDup 2 4 5 7)
theorem t130576_ok : checkTreeNode 12 85 12 [1,6,11,8,4,9,10,0,0,2,3] [] [] t130576 = true := by
  decide +kernel
def t130575 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130575_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,10,0,0,2,3] [11] [] t130575 = true := by
  decide +kernel
def t130574 : CertTree := (.branch false t166511 [(3,t166512),(5,t166513)])
theorem t130574_ok : checkTreeNode 12 85 12 [1,6,8,0,4,0,10,9,11,2,3] [] [] t130574 = true := by
  dsimp only [t130574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166511_ok,t166512_ok,t166513_ok]
  decide +kernel
def t130573 : CertTree := (.conflictDup 0 3 4 6)
theorem t130573_ok : checkTreeNode 12 85 12 [1,6,8,0,4,11,10,9,0,2,3] [] [] t130573 = true := by
  decide +kernel
def t130572 : CertTree := (.conflictDup 2 4 6 8)
theorem t130572_ok : checkTreeNode 12 85 12 [1,6,8,11,4,0,10,9,0,2,3] [] [] t130572 = true := by
  decide +kernel
def t130571 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130571_ok : checkTreeNode 12 85 12 [1,6,8,0,4,0,10,9,0,2,3] [11] [] t130571 = true := by
  decide +kernel
def t130570 : CertTree := (.branch false t166508 [(3,t166509),(5,t166510)])
theorem t130570_ok : checkTreeNode 12 85 12 [1,6,8,0,4,0,9,10,11,2,3] [] [] t130570 = true := by
  dsimp only [t130570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166508_ok,t166509_ok,t166510_ok]
  decide +kernel
def t130569 : CertTree := (.conflictDup 0 3 4 6)
theorem t130569_ok : checkTreeNode 12 85 12 [1,6,8,0,4,11,9,10,0,2,3] [] [] t130569 = true := by
  decide +kernel
def t130568 : CertTree := (.conflictDup 2 4 6 8)
theorem t130568_ok : checkTreeNode 12 85 12 [1,6,8,11,4,0,9,10,0,2,3] [] [] t130568 = true := by
  decide +kernel
def t130567 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130567_ok : checkTreeNode 12 85 12 [1,6,8,0,4,0,9,10,0,2,3] [11] [] t130567 = true := by
  decide +kernel
def t130566 : CertTree := (.conflictDup 4 6 8 10)
theorem t130566_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,0,10,11,2,3] [] [] t130566 = true := by
  decide +kernel
def t130565 : CertTree := (.branch false t166505 [(3,t166506),(8,t166507)])
theorem t130565_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,11,10,0,2,3] [] [] t130565 = true := by
  dsimp only [t130565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166505_ok,t166506_ok,t166507_ok]
  decide +kernel
def t130564 : CertTree := (.conflictDup 0 3 3 5)
theorem t130564_ok : checkTreeNode 12 85 12 [1,6,8,11,4,9,0,10,0,2,3] [] [] t130564 = true := by
  decide +kernel
def t130563 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130563_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,0,10,0,2,3] [11] [] t130563 = true := by
  decide +kernel
def t130562 : CertTree := (.conflictDup 4 6 8 10)
theorem t130562_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,10,0,11,2,3] [] [] t130562 = true := by
  decide +kernel
def t130561 : CertTree := (.branch false t166502 [(3,t166503),(8,t166504)])
theorem t130561_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,10,11,0,2,3] [] [] t130561 = true := by
  dsimp only [t130561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166502_ok,t166503_ok,t166504_ok]
  decide +kernel
def t130560 : CertTree := (.conflictDup 2 4 5 7)
theorem t130560_ok : checkTreeNode 12 85 12 [1,6,8,11,4,9,10,0,0,2,3] [] [] t130560 = true := by
  decide +kernel
def t130559 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t130559_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,10,0,0,2,3] [11] [] t130559 = true := by
  decide +kernel
def t92834 : CertTree := (.conflictDup 4 6 8 10)
theorem t92834_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,0,9,10,2,3] [] [] t92834 = true := by
  decide +kernel
def t92833 : CertTree := (.branch false t130635 [(2,t130636),(3,t130637),(8,t130638)])
theorem t92833_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,10,9,0,2,3] [] [] t92833 = true := by
  dsimp only [t92833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130635_ok,t130636_ok,t130637_ok,t130638_ok]
  decide +kernel
def t92832 : CertTree := (.branch false t130631 [(2,t130632),(6,t130633),(8,t130634)])
theorem t92832_ok : checkTreeNode 12 85 11 [1,6,0,10,4,8,0,9,0,2,3] [] [] t92832 = true := by
  dsimp only [t92832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130631_ok,t130632_ok,t130633_ok,t130634_ok]
  decide +kernel
def t92831 : CertTree := (.branch false t130627 [(3,t130628),(6,t130629),(8,t130630)])
theorem t92831_ok : checkTreeNode 12 85 11 [1,6,10,0,4,8,0,9,0,2,3] [] [] t92831 = true := by
  dsimp only [t92831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130627_ok,t130628_ok,t130629_ok,t130630_ok]
  decide +kernel
def t92830 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t92830_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,0,9,0,2,3] [10] [] t92830 = true := by
  decide +kernel
def t92829 : CertTree := (.conflictDup 4 6 8 10)
theorem t92829_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,9,0,10,2,3] [] [] t92829 = true := by
  decide +kernel
def t92828 : CertTree := (.branch false t130623 [(2,t130624),(3,t130625),(8,t130626)])
theorem t92828_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,9,10,0,2,3] [] [] t92828 = true := by
  dsimp only [t92828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130623_ok,t130624_ok,t130625_ok,t130626_ok]
  decide +kernel
def t92827 : CertTree := (.branch false t130619 [(2,t130620),(7,t130621),(8,t130622)])
theorem t92827_ok : checkTreeNode 12 85 11 [1,6,0,10,4,8,9,0,0,2,3] [] [] t92827 = true := by
  dsimp only [t92827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130619_ok,t130620_ok,t130621_ok,t130622_ok]
  decide +kernel
def t92826 : CertTree := (.conflictDup 0 3 5 7)
theorem t92826_ok : checkTreeNode 12 85 11 [1,6,10,0,4,8,9,0,0,2,3] [] [] t92826 = true := by
  decide +kernel
def t92825 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t92825_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,9,0,0,2,3] [10] [] t92825 = true := by
  decide +kernel
def t92824 : CertTree := (.conflictDup 4 6 8 10)
theorem t92824_ok : checkTreeNode 12 85 11 [1,6,0,9,4,8,0,0,10,2,3] [] [] t92824 = true := by
  decide +kernel
def t92823 : CertTree := (.branch false t130615 [(2,t130616),(6,t130617),(8,t130618)])
theorem t92823_ok : checkTreeNode 12 85 11 [1,6,0,9,4,8,0,10,0,2,3] [] [] t92823 = true := by
  dsimp only [t92823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130615_ok,t130616_ok,t130617_ok,t130618_ok]
  decide +kernel
def t92822 : CertTree := (.branch false t130611 [(2,t130612),(7,t130613),(8,t130614)])
theorem t92822_ok : checkTreeNode 12 85 11 [1,6,0,9,4,8,10,0,0,2,3] [] [] t92822 = true := by
  dsimp only [t92822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130611_ok,t130612_ok,t130613_ok,t130614_ok]
  decide +kernel
def t92821 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t92821_ok : checkTreeNode 12 85 11 [1,6,10,9,4,8,0,0,0,2,3] [] [] t92821 = true := by
  decide +kernel
def t92820 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t92820_ok : checkTreeNode 12 85 11 [1,6,0,9,4,8,0,0,0,2,3] [10] [] t92820 = true := by
  decide +kernel
def t92819 : CertTree := (.conflictDup 1 3 8 11)
theorem t92819_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,0,0,10,2,3] [] [] t92819 = true := by
  decide +kernel
def t92818 : CertTree := (.branch false t130607 [(3,t130608),(6,t130609),(8,t130610)])
theorem t92818_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,0,10,0,2,3] [] [] t92818 = true := by
  dsimp only [t92818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130607_ok,t130608_ok,t130609_ok,t130610_ok]
  decide +kernel
def t92817 : CertTree := (.branch false t130603 [(3,t130604),(7,t130605),(8,t130606)])
theorem t92817_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,10,0,0,2,3] [] [] t92817 = true := by
  dsimp only [t92817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130603_ok,t130604_ok,t130605_ok,t130606_ok]
  decide +kernel
def t92816 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t92816_ok : checkTreeNode 12 85 11 [1,6,9,10,4,8,0,0,0,2,3] [] [] t92816 = true := by
  decide +kernel
def t92815 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t92815_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,0,0,0,2,3] [10] [] t92815 = true := by
  decide +kernel
def t92814 : CertTree := (.conflictDup 3 5 8 10)
theorem t92814_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,0,9,10,2,3] [] [] t92814 = true := by
  decide +kernel
def t92813 : CertTree := (.branch false t130599 [(2,t130600),(5,t130601),(8,t130602)])
theorem t92813_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,10,9,0,2,3] [] [] t92813 = true := by
  dsimp only [t92813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130599_ok,t130600_ok,t130601_ok,t130602_ok]
  decide +kernel
def t92812 : CertTree := (.branch false t130595 [(2,t130596),(6,t130597),(8,t130598)])
theorem t92812_ok : checkTreeNode 12 85 11 [1,6,0,8,4,10,0,9,0,2,3] [] [] t92812 = true := by
  dsimp only [t92812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130595_ok,t130596_ok,t130597_ok,t130598_ok]
  decide +kernel
def t92811 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t92811_ok : checkTreeNode 12 85 11 [1,6,10,8,4,0,0,9,0,2,3] [] [] t92811 = true := by
  decide +kernel
def t92810 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92810_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,0,9,0,2,3] [10] [] t92810 = true := by
  decide +kernel
def t92809 : CertTree := (.conflictDup 3 5 8 10)
theorem t92809_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,9,0,10,2,3] [] [] t92809 = true := by
  decide +kernel
def t92808 : CertTree := (.branch false t130591 [(2,t130592),(5,t130593),(8,t130594)])
theorem t92808_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,9,10,0,2,3] [] [] t92808 = true := by
  dsimp only [t92808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130591_ok,t130592_ok,t130593_ok,t130594_ok]
  decide +kernel
def t92807 : CertTree := (.branch false t130587 [(2,t130588),(7,t130589),(8,t130590)])
theorem t92807_ok : checkTreeNode 12 85 11 [1,6,0,8,4,10,9,0,0,2,3] [] [] t92807 = true := by
  dsimp only [t92807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130587_ok,t130588_ok,t130589_ok,t130590_ok]
  decide +kernel
def t92806 : CertTree := (.branch false t130583 [(5,t130584),(7,t130585),(8,t130586)])
theorem t92806_ok : checkTreeNode 12 85 11 [1,6,10,8,4,0,9,0,0,2,3] [] [] t92806 = true := by
  dsimp only [t92806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130583_ok,t130584_ok,t130585_ok,t130586_ok]
  decide +kernel
def t92805 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t92805_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,9,0,0,2,3] [10] [] t92805 = true := by
  decide +kernel
def t92804 : CertTree := (.conflictDup 3 5 8 10)
theorem t92804_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,0,0,10,2,3] [] [] t92804 = true := by
  decide +kernel
def t92803 : CertTree := (.branch false t130579 [(2,t130580),(6,t130581),(8,t130582)])
theorem t92803_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,0,10,0,2,3] [] [] t92803 = true := by
  dsimp only [t92803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130579_ok,t130580_ok,t130581_ok,t130582_ok]
  decide +kernel
def t92802 : CertTree := (.branch false t130575 [(2,t130576),(7,t130577),(8,t130578)])
theorem t92802_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,10,0,0,2,3] [] [] t92802 = true := by
  dsimp only [t92802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130575_ok,t130576_ok,t130577_ok,t130578_ok]
  decide +kernel
def t92801 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t92801_ok : checkTreeNode 12 85 11 [1,6,10,8,4,9,0,0,0,2,3] [] [] t92801 = true := by
  decide +kernel
def t92800 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t92800_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,0,0,0,2,3] [10] [] t92800 = true := by
  decide +kernel
def t92799 : CertTree := (.conflictDup 0 3 8 11)
theorem t92799_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,0,9,10,2,3] [] [] t92799 = true := by
  decide +kernel
def t92798 : CertTree := (.branch false t130571 [(3,t130572),(5,t130573),(8,t130574)])
theorem t92798_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,10,9,0,2,3] [] [] t92798 = true := by
  dsimp only [t92798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130571_ok,t130572_ok,t130573_ok,t130574_ok]
  decide +kernel
def t92797 : CertTree := (.conflictDup 1 3 4 6)
theorem t92797_ok : checkTreeNode 12 85 11 [1,6,8,0,4,10,0,9,0,2,3] [] [] t92797 = true := by
  decide +kernel
def t92796 : CertTree := (.conflictDup 1 3 3 5)
theorem t92796_ok : checkTreeNode 12 85 11 [1,6,8,10,4,0,0,9,0,2,3] [] [] t92796 = true := by
  decide +kernel
def t92795 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92795_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,0,9,0,2,3] [10] [] t92795 = true := by
  decide +kernel
def t92794 : CertTree := (.conflictDup 0 3 8 11)
theorem t92794_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,9,0,10,2,3] [] [] t92794 = true := by
  decide +kernel
def t92793 : CertTree := (.branch false t130567 [(3,t130568),(5,t130569),(8,t130570)])
theorem t92793_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,9,10,0,2,3] [] [] t92793 = true := by
  dsimp only [t92793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130567_ok,t130568_ok,t130569_ok,t130570_ok]
  decide +kernel
def t92792 : CertTree := (.conflictDup 1 3 4 6)
theorem t92792_ok : checkTreeNode 12 85 11 [1,6,8,0,4,10,9,0,0,2,3] [] [] t92792 = true := by
  decide +kernel
def t92791 : CertTree := (.conflictDup 1 3 3 5)
theorem t92791_ok : checkTreeNode 12 85 11 [1,6,8,10,4,0,9,0,0,2,3] [] [] t92791 = true := by
  decide +kernel
def t92790 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92790_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,9,0,0,2,3] [10] [] t92790 = true := by
  decide +kernel
def t92789 : CertTree := (.conflictDup 0 3 8 11)
theorem t92789_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,0,0,10,2,3] [] [] t92789 = true := by
  decide +kernel
def t92788 : CertTree := (.branch false t130563 [(3,t130564),(6,t130565),(8,t130566)])
theorem t92788_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,0,10,0,2,3] [] [] t92788 = true := by
  dsimp only [t92788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130563_ok,t130564_ok,t130565_ok,t130566_ok]
  decide +kernel
def t92787 : CertTree := (.branch false t130559 [(3,t130560),(7,t130561),(8,t130562)])
theorem t92787_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,10,0,0,2,3] [] [] t92787 = true := by
  dsimp only [t92787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130559_ok,t130560_ok,t130561_ok,t130562_ok]
  decide +kernel
def t92786 : CertTree := (.conflictDup 1 3 3 5)
theorem t92786_ok : checkTreeNode 12 85 11 [1,6,8,10,4,9,0,0,0,2,3] [] [] t92786 = true := by
  decide +kernel
def t92785 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t92785_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,0,0,0,2,3] [10] [] t92785 = true := by
  decide +kernel
def t56263 : CertTree := (.dual 4 [(1,p 0x88e738b1c318818c2),(1,p 0x111ce71218c6),(1,p 0x44739c2108),(1,p 0x2239ce)] [])
theorem t56263_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,0,0,9,2,3] [] [] t56263 = true := by
  decide +kernel
def t56262 : CertTree := (.branch false t92830 [(2,t92831),(3,t92832),(6,t92833),(8,t92834)])
theorem t56262_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,0,9,0,2,3] [] [] t56262 = true := by
  dsimp only [t56262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92830_ok,t92831_ok,t92832_ok,t92833_ok,t92834_ok]
  decide +kernel
def t56261 : CertTree := (.branch false t92825 [(2,t92826),(3,t92827),(7,t92828),(8,t92829)])
theorem t56261_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,9,0,0,2,3] [] [] t56261 = true := by
  dsimp only [t56261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92825_ok,t92826_ok,t92827_ok,t92828_ok,t92829_ok]
  decide +kernel
def t56260 : CertTree := (.branch false t92820 [(2,t92821),(6,t92822),(7,t92823),(8,t92824)])
theorem t56260_ok : checkTreeNode 12 85 10 [1,6,0,9,4,8,0,0,0,2,3] [] [] t56260 = true := by
  dsimp only [t56260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92820_ok,t92821_ok,t92822_ok,t92823_ok,t92824_ok]
  decide +kernel
def t56259 : CertTree := (.branch false t92815 [(3,t92816),(6,t92817),(7,t92818),(8,t92819)])
theorem t56259_ok : checkTreeNode 12 85 10 [1,6,9,0,4,8,0,0,0,2,3] [] [] t56259 = true := by
  dsimp only [t56259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92815_ok,t92816_ok,t92817_ok,t92818_ok,t92819_ok]
  decide +kernel
def t56258 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t56258_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,0,0,0,2,3] [9] [] t56258 = true := by
  decide +kernel
def t56257 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t56257_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,0,0,9,2,3] [] [] t56257 = true := by
  decide +kernel
def t56256 : CertTree := (.branch false t92810 [(2,t92811),(5,t92812),(6,t92813),(8,t92814)])
theorem t56256_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,0,9,0,2,3] [] [] t56256 = true := by
  dsimp only [t56256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92810_ok,t92811_ok,t92812_ok,t92813_ok,t92814_ok]
  decide +kernel
def t56255 : CertTree := (.branch false t92805 [(2,t92806),(5,t92807),(7,t92808),(8,t92809)])
theorem t56255_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,9,0,0,2,3] [] [] t56255 = true := by
  dsimp only [t56255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92805_ok,t92806_ok,t92807_ok,t92808_ok,t92809_ok]
  decide +kernel
def t56254 : CertTree := (.branch false t92800 [(2,t92801),(6,t92802),(7,t92803),(8,t92804)])
theorem t56254_ok : checkTreeNode 12 85 10 [1,6,0,8,4,9,0,0,0,2,3] [] [] t56254 = true := by
  dsimp only [t56254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92800_ok,t92801_ok,t92802_ok,t92803_ok,t92804_ok]
  decide +kernel
def t56253 : CertTree := (.dual 6 [(1,p 0x175d14473143188)] [])
theorem t56253_ok : checkTreeNode 12 85 10 [1,6,9,8,4,0,0,0,0,2,3] [] [] t56253 = true := by
  decide +kernel
def t56252 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t56252_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,0,0,0,2,3] [9] [] t56252 = true := by
  decide +kernel
def t56251 : CertTree := (.conflictDup 1 3 8 11)
theorem t56251_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,0,0,9,2,3] [] [] t56251 = true := by
  decide +kernel
def t56250 : CertTree := (.branch false t92795 [(3,t92796),(5,t92797),(6,t92798),(8,t92799)])
theorem t56250_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,0,9,0,2,3] [] [] t56250 = true := by
  dsimp only [t56250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92795_ok,t92796_ok,t92797_ok,t92798_ok,t92799_ok]
  decide +kernel
def t56249 : CertTree := (.branch false t92790 [(3,t92791),(5,t92792),(7,t92793),(8,t92794)])
theorem t56249_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,9,0,0,2,3] [] [] t56249 = true := by
  dsimp only [t56249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92790_ok,t92791_ok,t92792_ok,t92793_ok,t92794_ok]
  decide +kernel
def t56248 : CertTree := (.branch false t92785 [(3,t92786),(6,t92787),(7,t92788),(8,t92789)])
theorem t56248_ok : checkTreeNode 12 85 10 [1,6,8,0,4,9,0,0,0,2,3] [] [] t56248 = true := by
  dsimp only [t56248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92785_ok,t92786_ok,t92787_ok,t92788_ok,t92789_ok]
  decide +kernel
def t56247 : CertTree := (.dual 6 [(1,p 0x175d14473143188)] [])
theorem t56247_ok : checkTreeNode 12 85 10 [1,6,8,9,4,0,0,0,0,2,3] [] [] t56247 = true := by
  decide +kernel
def t56246 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t56246_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,0,0,0,2,3] [9] [] t56246 = true := by
  decide +kernel
def t30095 : CertTree := (.branch false t56258 [(2,t56259),(3,t56260),(6,t56261),(7,t56262),(8,t56263)])
theorem t30095_ok : checkTreeNode 12 85 9 [1,6,0,0,4,8,0,0,0,2,3] [] [] t30095 = true := by
  dsimp only [t30095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56258_ok,t56259_ok,t56260_ok,t56261_ok,t56262_ok,t56263_ok]
  decide +kernel
def t30094 : CertTree := (.branch false t56252 [(2,t56253),(5,t56254),(6,t56255),(7,t56256),(8,t56257)])
theorem t30094_ok : checkTreeNode 12 85 9 [1,6,0,8,4,0,0,0,0,2,3] [] [] t30094 = true := by
  dsimp only [t30094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56252_ok,t56253_ok,t56254_ok,t56255_ok,t56256_ok,t56257_ok]
  decide +kernel
def t30093 : CertTree := (.branch false t56246 [(3,t56247),(5,t56248),(6,t56249),(7,t56250),(8,t56251)])
theorem t30093_ok : checkTreeNode 12 85 9 [1,6,8,0,4,0,0,0,0,2,3] [] [] t30093 = true := by
  dsimp only [t30093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56246_ok,t56247_ok,t56248_ok,t56249_ok,t56250_ok,t56251_ok]
  decide +kernel
end Pure12L85
