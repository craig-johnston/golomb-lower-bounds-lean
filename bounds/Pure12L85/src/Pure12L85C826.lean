import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210578 : CertTree := (.conflictDup 3 5 8 11)
theorem t210578_ok : checkTreeNode 12 85 17 [1,4,10,16,3,9,13,7,11,6,2] [] [] t210578 = true := by
  decide +kernel
def t210577 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210577_ok : checkTreeNode 12 85 17 [1,4,10,0,3,9,13,7,11,6,2] [16] [] t210577 = true := by
  decide +kernel
def t209276 : CertTree := (.branch false t210577 [(3,t210578)])
theorem t209276_ok : checkTreeNode 12 85 16 [1,4,10,0,3,9,13,7,11,6,2] [] [] t209276 = true := by
  dsimp only [t209276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210577_ok,t210578_ok]
  decide +kernel
def t205365 : CertTree := (.conflictDup 4 7 8 10)
theorem t205365_ok : checkTreeNode 12 85 15 [1,7,0,9,3,10,5,11,14,4,2] [] [] t205365 = true := by
  decide +kernel
def t205364 : CertTree := (.conflictDup 2 5 5 8)
theorem t205364_ok : checkTreeNode 12 85 15 [1,7,14,9,3,10,5,11,0,4,2] [] [] t205364 = true := by
  decide +kernel
def t205363 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205363_ok : checkTreeNode 12 85 15 [1,7,0,9,3,10,5,11,0,4,2] [14] [] t205363 = true := by
  decide +kernel
def t205235 : CertTree := (.conflictDup 3 6 7 11)
theorem t205235_ok : checkTreeNode 12 85 15 [1,4,0,14,3,9,10,11,7,6,2] [] [] t205235 = true := by
  decide +kernel
def t205234 : CertTree := (.conflictDup 1 3 7 9)
theorem t205234_ok : checkTreeNode 12 85 15 [1,4,14,0,3,9,10,11,7,6,2] [] [] t205234 = true := by
  decide +kernel
def t205233 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t205233_ok : checkTreeNode 12 85 15 [1,4,0,0,3,9,10,11,7,6,2] [14] [] t205233 = true := by
  decide +kernel
def t205232 : CertTree := (.conflictDup 5 7 7 11)
theorem t205232_ok : checkTreeNode 12 85 15 [1,4,0,9,3,14,11,10,7,6,2] [] [] t205232 = true := by
  decide +kernel
def t205231 : CertTree := (.conflictDup 2 4 7 10)
theorem t205231_ok : checkTreeNode 12 85 15 [1,4,14,9,3,0,11,10,7,6,2] [] [] t205231 = true := by
  decide +kernel
def t205230 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205230_ok : checkTreeNode 12 85 15 [1,4,0,9,3,0,11,10,7,6,2] [14] [] t205230 = true := by
  decide +kernel
def t205229 : CertTree := (.conflictDup 3 6 7 11)
theorem t205229_ok : checkTreeNode 12 85 15 [1,4,0,9,3,14,10,11,7,6,2] [] [] t205229 = true := by
  decide +kernel
def t205228 : CertTree := (.conflictDup 2 5 7 11)
theorem t205228_ok : checkTreeNode 12 85 15 [1,4,14,9,3,0,10,11,7,6,2] [] [] t205228 = true := by
  decide +kernel
def t205227 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205227_ok : checkTreeNode 12 85 15 [1,4,0,9,3,0,10,11,7,6,2] [14] [] t205227 = true := by
  decide +kernel
def t205226 : CertTree := (.conflictDup 4 7 7 11)
theorem t205226_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,14,7,11,6,2] [] [] t205226 = true := by
  decide +kernel
def t205225 : CertTree := (.conflictDup 0 3 8 11)
theorem t205225_ok : checkTreeNode 12 85 15 [1,4,14,10,3,9,0,7,11,6,2] [] [] t205225 = true := by
  decide +kernel
def t205224 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205224_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,0,7,11,6,2] [14] [] t205224 = true := by
  decide +kernel
def t205223 : CertTree := (.conflictDup 3 6 8 11)
theorem t205223_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,11,7,14,6,2] [] [] t205223 = true := by
  decide +kernel
def t205222 : CertTree := (.conflictDup 1 3 6 8)
theorem t205222_ok : checkTreeNode 12 85 15 [1,4,14,10,3,9,11,7,0,6,2] [] [] t205222 = true := by
  decide +kernel
def t205221 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205221_ok : checkTreeNode 12 85 15 [1,4,0,10,3,9,11,7,0,6,2] [14] [] t205221 = true := by
  decide +kernel
def t205220 : CertTree := (.advance 0 3 t209276)
theorem t205220_ok : checkTreeNode 12 85 15 [1,4,10,0,3,9,13,7,11,6,2] [] [] t205220 = true := by
  dsimp only [t205220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209276_ok]
  decide +kernel
def t205219 : CertTree := (.conflictDup 5 7 7 10)
theorem t205219_ok : checkTreeNode 12 85 15 [1,4,0,9,3,10,14,7,11,6,2] [] [] t205219 = true := by
  decide +kernel
def t205218 : CertTree := (.conflictDup 0 3 8 11)
theorem t205218_ok : checkTreeNode 12 85 15 [1,4,14,9,3,10,0,7,11,6,2] [] [] t205218 = true := by
  decide +kernel
def t205217 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205217_ok : checkTreeNode 12 85 15 [1,4,0,9,3,10,0,7,11,6,2] [14] [] t205217 = true := by
  decide +kernel
def t205216 : CertTree := (.conflictDup 3 6 8 11)
theorem t205216_ok : checkTreeNode 12 85 15 [1,4,0,9,3,10,11,7,14,6,2] [] [] t205216 = true := by
  decide +kernel
def t205215 : CertTree := (.conflictDup 1 3 6 8)
theorem t205215_ok : checkTreeNode 12 85 15 [1,4,14,9,3,10,11,7,0,6,2] [] [] t205215 = true := by
  decide +kernel
def t205214 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205214_ok : checkTreeNode 12 85 15 [1,4,0,9,3,10,11,7,0,6,2] [14] [] t205214 = true := by
  decide +kernel
def t194826 : CertTree := (.conflictDup 0 3 8 11)
theorem t194826_ok : checkTreeNode 12 85 14 [1,7,11,0,3,9,5,10,13,4,2] [] [] t194826 = true := by
  decide +kernel
def t194825 : CertTree := (.conflictDup 2 4 5 8)
theorem t194825_ok : checkTreeNode 12 85 14 [1,7,11,13,3,9,5,10,0,4,2] [] [] t194825 = true := by
  decide +kernel
def t194824 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194824_ok : checkTreeNode 12 85 14 [1,7,11,0,3,9,5,10,0,4,2] [13] [] t194824 = true := by
  decide +kernel
def t194823 : CertTree := (.conflictDup 1 4 7 10)
theorem t194823_ok : checkTreeNode 12 85 14 [1,7,11,9,3,0,5,13,10,4,2] [] [] t194823 = true := by
  decide +kernel
def t194822 : CertTree := (.conflictDup 4 6 8 11)
theorem t194822_ok : checkTreeNode 12 85 14 [1,7,11,9,3,13,5,0,10,4,2] [] [] t194822 = true := by
  decide +kernel
def t194821 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t194821_ok : checkTreeNode 12 85 14 [1,7,11,9,3,0,5,0,10,4,2] [13] [] t194821 = true := by
  decide +kernel
def t194820 : CertTree := (.conflictDup 4 7 8 11)
theorem t194820_ok : checkTreeNode 12 85 14 [1,7,0,9,3,11,5,10,13,4,2] [] [] t194820 = true := by
  decide +kernel
def t194819 : CertTree := (.conflictDup 1 4 4 8)
theorem t194819_ok : checkTreeNode 12 85 14 [1,7,13,9,3,11,5,10,0,4,2] [] [] t194819 = true := by
  decide +kernel
def t194818 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194818_ok : checkTreeNode 12 85 14 [1,7,0,9,3,11,5,10,0,4,2] [13] [] t194818 = true := by
  decide +kernel
def t194817 : CertTree := (.conflictDup 0 3 8 11)
theorem t194817_ok : checkTreeNode 12 85 14 [1,7,11,9,3,0,5,10,13,4,2] [] [] t194817 = true := by
  decide +kernel
def t194816 : CertTree := (.conflictDup 0 4 5 8)
theorem t194816_ok : checkTreeNode 12 85 14 [1,7,11,9,3,13,5,10,0,4,2] [] [] t194816 = true := by
  decide +kernel
def t194815 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194815_ok : checkTreeNode 12 85 14 [1,7,11,9,3,0,5,10,0,4,2] [13] [] t194815 = true := by
  decide +kernel
def t194814 : CertTree := (.branch false t205363 [(2,t205364),(8,t205365)])
theorem t194814_ok : checkTreeNode 12 85 14 [1,7,0,9,3,10,5,11,0,4,2] [] [] t194814 = true := by
  dsimp only [t194814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205363_ok,t205364_ok,t205365_ok]
  decide +kernel
def t194813 : CertTree := (.conflictDup 2 4 8 11)
theorem t194813_ok : checkTreeNode 12 85 14 [1,7,10,9,3,0,5,11,13,4,2] [] [] t194813 = true := by
  decide +kernel
def t194812 : CertTree := (.conflictDup 4 6 6 8)
theorem t194812_ok : checkTreeNode 12 85 14 [1,7,10,9,3,13,5,11,0,4,2] [] [] t194812 = true := by
  decide +kernel
def t194811 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194811_ok : checkTreeNode 12 85 14 [1,7,10,9,3,0,5,11,0,4,2] [13] [] t194811 = true := by
  decide +kernel
def t194527 : CertTree := (.branch false t205233 [(2,t205234),(3,t205235)])
theorem t194527_ok : checkTreeNode 12 85 14 [1,4,0,0,3,9,10,11,7,6,2] [] [] t194527 = true := by
  dsimp only [t194527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205233_ok,t205234_ok,t205235_ok]
  decide +kernel
def t194526 : CertTree := (.branch false t205230 [(2,t205231),(5,t205232)])
theorem t194526_ok : checkTreeNode 12 85 14 [1,4,0,9,3,0,11,10,7,6,2] [] [] t194526 = true := by
  dsimp only [t194526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205230_ok,t205231_ok,t205232_ok]
  decide +kernel
def t194525 : CertTree := (.branch false t205227 [(2,t205228),(5,t205229)])
theorem t194525_ok : checkTreeNode 12 85 14 [1,4,0,9,3,0,10,11,7,6,2] [] [] t194525 = true := by
  dsimp only [t194525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205227_ok,t205228_ok,t205229_ok]
  decide +kernel
def t194524 : CertTree := (.conflictDup 5 7 8 10)
theorem t194524_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,10,7,13,6,2] [] [] t194524 = true := by
  decide +kernel
def t194523 : CertTree := (.conflictDup 1 3 6 8)
theorem t194523_ok : checkTreeNode 12 85 14 [1,4,13,11,3,9,10,7,0,6,2] [] [] t194523 = true := by
  decide +kernel
def t194522 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194522_ok : checkTreeNode 12 85 14 [1,4,0,11,3,9,10,7,0,6,2] [13] [] t194522 = true := by
  decide +kernel
def t194521 : CertTree := (.conflictDup 5 7 8 10)
theorem t194521_ok : checkTreeNode 12 85 14 [1,4,11,0,3,9,10,7,13,6,2] [] [] t194521 = true := by
  decide +kernel
def t194520 : CertTree := (.conflictDup 0 4 4 8)
theorem t194520_ok : checkTreeNode 12 85 14 [1,4,11,13,3,9,10,7,0,6,2] [] [] t194520 = true := by
  decide +kernel
def t194519 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194519_ok : checkTreeNode 12 85 14 [1,4,11,0,3,9,10,7,0,6,2] [13] [] t194519 = true := by
  decide +kernel
def t194518 : CertTree := (.branch false t205224 [(2,t205225),(6,t205226)])
theorem t194518_ok : checkTreeNode 12 85 14 [1,4,0,10,3,9,0,7,11,6,2] [] [] t194518 = true := by
  dsimp only [t194518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205224_ok,t205225_ok,t205226_ok]
  decide +kernel
def t194517 : CertTree := (.branch false t205221 [(2,t205222),(8,t205223)])
theorem t194517_ok : checkTreeNode 12 85 14 [1,4,0,10,3,9,11,7,0,6,2] [] [] t194517 = true := by
  dsimp only [t194517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205221_ok,t205222_ok,t205223_ok]
  decide +kernel
def t194516 : CertTree := (.advance 1 3 t205220)
theorem t194516_ok : checkTreeNode 12 85 14 [1,4,10,0,3,9,13,7,11,6,2] [] [] t194516 = true := by
  dsimp only [t194516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205220_ok]
  decide +kernel
def t194515 : CertTree := (.conflictDup 2 5 7 11)
theorem t194515_ok : checkTreeNode 12 85 14 [1,4,10,13,3,9,0,7,11,6,2] [] [] t194515 = true := by
  decide +kernel
def t194514 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194514_ok : checkTreeNode 12 85 14 [1,4,10,0,3,9,0,7,11,6,2] [13] [] t194514 = true := by
  decide +kernel
def t194513 : CertTree := (.conflictDup 5 7 7 9)
theorem t194513_ok : checkTreeNode 12 85 14 [1,4,10,0,3,9,11,7,13,6,2] [] [] t194513 = true := by
  decide +kernel
def t194512 : CertTree := (.conflictDup 1 4 5 8)
theorem t194512_ok : checkTreeNode 12 85 14 [1,4,10,13,3,9,11,7,0,6,2] [] [] t194512 = true := by
  decide +kernel
def t194511 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194511_ok : checkTreeNode 12 85 14 [1,4,10,0,3,9,11,7,0,6,2] [13] [] t194511 = true := by
  decide +kernel
def t194510 : CertTree := (.conflictDup 5 7 8 11)
theorem t194510_ok : checkTreeNode 12 85 14 [1,4,0,9,3,11,10,7,13,6,2] [] [] t194510 = true := by
  decide +kernel
def t194509 : CertTree := (.conflictDup 1 3 6 8)
theorem t194509_ok : checkTreeNode 12 85 14 [1,4,13,9,3,11,10,7,0,6,2] [] [] t194509 = true := by
  decide +kernel
def t194508 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194508_ok : checkTreeNode 12 85 14 [1,4,0,9,3,11,10,7,0,6,2] [13] [] t194508 = true := by
  decide +kernel
def t194507 : CertTree := (.conflictDup 0 5 7 11)
theorem t194507_ok : checkTreeNode 12 85 14 [1,4,11,9,3,0,10,7,13,6,2] [] [] t194507 = true := by
  decide +kernel
def t194506 : CertTree := (.conflictDup 2 5 5 7)
theorem t194506_ok : checkTreeNode 12 85 14 [1,4,11,9,3,13,10,7,0,6,2] [] [] t194506 = true := by
  decide +kernel
def t194505 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194505_ok : checkTreeNode 12 85 14 [1,4,11,9,3,0,10,7,0,6,2] [13] [] t194505 = true := by
  decide +kernel
def t194504 : CertTree := (.branch false t205217 [(2,t205218),(6,t205219)])
theorem t194504_ok : checkTreeNode 12 85 14 [1,4,0,9,3,10,0,7,11,6,2] [] [] t194504 = true := by
  dsimp only [t194504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205217_ok,t205218_ok,t205219_ok]
  decide +kernel
def t194503 : CertTree := (.branch false t205214 [(2,t205215),(8,t205216)])
theorem t194503_ok : checkTreeNode 12 85 14 [1,4,0,9,3,10,11,7,0,6,2] [] [] t194503 = true := by
  dsimp only [t194503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205214_ok,t205215_ok,t205216_ok]
  decide +kernel
def t173511 : CertTree := (.conflictDup 4 6 8 11)
theorem t173511_ok : checkTreeNode 12 85 13 [1,7,10,0,3,12,5,11,9,4,2] [] [] t173511 = true := by
  decide +kernel
def t173510 : CertTree := (.conflictDup 3 5 8 11)
theorem t173510_ok : checkTreeNode 12 85 13 [1,7,10,12,3,0,5,11,9,4,2] [] [] t173510 = true := by
  decide +kernel
def t173509 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t173509_ok : checkTreeNode 12 85 13 [1,7,10,0,3,0,5,11,9,4,2] [12] [] t173509 = true := by
  decide +kernel
def t173508 : CertTree := (.conflictDup 2 4 7 9)
theorem t173508_ok : checkTreeNode 12 85 13 [1,7,10,11,3,0,5,12,9,4,2] [] [] t173508 = true := by
  decide +kernel
def t173507 : CertTree := (.conflictDup 4 6 8 11)
theorem t173507_ok : checkTreeNode 12 85 13 [1,7,10,11,3,12,5,0,9,4,2] [] [] t173507 = true := by
  decide +kernel
def t173506 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t173506_ok : checkTreeNode 12 85 13 [1,7,10,11,3,0,5,0,9,4,2] [12] [] t173506 = true := by
  decide +kernel
def t173505 : CertTree := (.conflictDup 5 7 8 11)
theorem t173505_ok : checkTreeNode 12 85 13 [1,7,0,10,3,12,5,9,11,4,2] [] [] t173505 = true := by
  decide +kernel
def t173504 : CertTree := (.conflictDup 0 3 7 9)
theorem t173504_ok : checkTreeNode 12 85 13 [1,7,12,10,3,0,5,9,11,4,2] [] [] t173504 = true := by
  decide +kernel
def t173503 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173503_ok : checkTreeNode 12 85 13 [1,7,0,10,3,0,5,9,11,4,2] [12] [] t173503 = true := by
  decide +kernel
def t173502 : CertTree := (.conflictDup 1 3 8 11)
theorem t173502_ok : checkTreeNode 12 85 13 [1,7,11,10,3,0,5,9,12,4,2] [] [] t173502 = true := by
  decide +kernel
def t173501 : CertTree := (.conflictDup 0 4 4 8)
theorem t173501_ok : checkTreeNode 12 85 13 [1,7,11,10,3,12,5,9,0,4,2] [] [] t173501 = true := by
  decide +kernel
def t173500 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t173500_ok : checkTreeNode 12 85 13 [1,7,11,10,3,0,5,9,0,4,2] [12] [] t173500 = true := by
  decide +kernel
def t173499 : CertTree := (.branch false t194824 [(3,t194825),(8,t194826)])
theorem t173499_ok : checkTreeNode 12 85 13 [1,7,11,0,3,9,5,10,0,4,2] [] [] t173499 = true := by
  dsimp only [t173499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194824_ok,t194825_ok,t194826_ok]
  decide +kernel
def t173498 : CertTree := (.branch false t194821 [(5,t194822),(7,t194823)])
theorem t173498_ok : checkTreeNode 12 85 13 [1,7,11,9,3,0,5,0,10,4,2] [] [] t173498 = true := by
  dsimp only [t173498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194821_ok,t194822_ok,t194823_ok]
  decide +kernel
def t173497 : CertTree := (.branch false t194818 [(2,t194819),(8,t194820)])
theorem t173497_ok : checkTreeNode 12 85 13 [1,7,0,9,3,11,5,10,0,4,2] [] [] t173497 = true := by
  dsimp only [t173497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194818_ok,t194819_ok,t194820_ok]
  decide +kernel
def t173496 : CertTree := (.branch false t194815 [(5,t194816),(8,t194817)])
theorem t173496_ok : checkTreeNode 12 85 13 [1,7,11,9,3,0,5,10,0,4,2] [] [] t173496 = true := by
  dsimp only [t173496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194815_ok,t194816_ok,t194817_ok]
  decide +kernel
def t173495 : CertTree := (.advance 4 6 t194814)
theorem t173495_ok : checkTreeNode 12 85 13 [1,7,0,9,3,10,5,11,0,4,2] [] [] t173495 = true := by
  dsimp only [t173495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194814_ok]
  decide +kernel
def t173494 : CertTree := (.branch false t194811 [(5,t194812),(8,t194813)])
theorem t173494_ok : checkTreeNode 12 85 13 [1,7,10,9,3,0,5,11,0,4,2] [] [] t173494 = true := by
  dsimp only [t173494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194811_ok,t194812_ok,t194813_ok]
  decide +kernel
def t173493 : CertTree := (.conflictDup 1 3 8 10)
theorem t173493_ok : checkTreeNode 12 85 13 [1,7,9,11,3,0,5,10,12,4,2] [] [] t173493 = true := by
  decide +kernel
def t173492 : CertTree := (.conflictDup 4 6 6 8)
theorem t173492_ok : checkTreeNode 12 85 13 [1,7,9,11,3,12,5,10,0,4,2] [] [] t173492 = true := by
  decide +kernel
def t173491 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t173491_ok : checkTreeNode 12 85 13 [1,7,9,11,3,0,5,10,0,4,2] [12] [] t173491 = true := by
  decide +kernel
def t172976 : CertTree := (.conflictDup 4 6 8 11)
theorem t172976_ok : checkTreeNode 12 85 13 [1,4,0,11,3,12,10,9,7,6,2] [] [] t172976 = true := by
  decide +kernel
def t172975 : CertTree := (.conflictDup 1 3 7 9)
theorem t172975_ok : checkTreeNode 12 85 13 [1,4,12,11,3,0,10,9,7,6,2] [] [] t172975 = true := by
  decide +kernel
def t172974 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172974_ok : checkTreeNode 12 85 13 [1,4,0,11,3,0,10,9,7,6,2] [12] [] t172974 = true := by
  decide +kernel
def t172973 : CertTree := (.conflictDup 4 6 8 11)
theorem t172973_ok : checkTreeNode 12 85 13 [1,4,0,11,3,12,9,10,7,6,2] [] [] t172973 = true := by
  decide +kernel
def t172972 : CertTree := (.conflictDup 2 4 7 10)
theorem t172972_ok : checkTreeNode 12 85 13 [1,4,12,11,3,0,9,10,7,6,2] [] [] t172972 = true := by
  decide +kernel
def t172971 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172971_ok : checkTreeNode 12 85 13 [1,4,0,11,3,0,9,10,7,6,2] [12] [] t172971 = true := by
  decide +kernel
def t172970 : CertTree := (.advance 8 10 t194527)
theorem t172970_ok : checkTreeNode 12 85 13 [1,4,0,0,3,9,10,11,7,6,2] [] [] t172970 = true := by
  dsimp only [t172970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194527_ok]
  decide +kernel
def t172969 : CertTree := (.advance 8 10 t194526)
theorem t172969_ok : checkTreeNode 12 85 13 [1,4,0,9,3,0,11,10,7,6,2] [] [] t172969 = true := by
  dsimp only [t172969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194526_ok]
  decide +kernel
def t172968 : CertTree := (.advance 8 10 t194525)
theorem t172968_ok : checkTreeNode 12 85 13 [1,4,0,9,3,0,10,11,7,6,2] [] [] t172968 = true := by
  dsimp only [t172968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194525_ok]
  decide +kernel
def t172967 : CertTree := (.conflictDup 4 6 8 10)
theorem t172967_ok : checkTreeNode 12 85 13 [1,4,0,10,3,12,11,7,9,6,2] [] [] t172967 = true := by
  decide +kernel
def t172966 : CertTree := (.conflictDup 0 3 8 11)
theorem t172966_ok : checkTreeNode 12 85 13 [1,4,12,10,3,0,11,7,9,6,2] [] [] t172966 = true := by
  decide +kernel
def t172965 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172965_ok : checkTreeNode 12 85 13 [1,4,0,10,3,0,11,7,9,6,2] [12] [] t172965 = true := by
  decide +kernel
def t172964 : CertTree := (.conflictDup 5 7 7 9)
theorem t172964_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,9,7,12,6,2] [] [] t172964 = true := by
  decide +kernel
def t172963 : CertTree := (.conflictDup 1 3 6 8)
theorem t172963_ok : checkTreeNode 12 85 13 [1,4,12,11,3,10,9,7,0,6,2] [] [] t172963 = true := by
  decide +kernel
def t172962 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172962_ok : checkTreeNode 12 85 13 [1,4,0,11,3,10,9,7,0,6,2] [12] [] t172962 = true := by
  decide +kernel
def t172961 : CertTree := (.conflictDup 4 7 7 10)
theorem t172961_ok : checkTreeNode 12 85 13 [1,4,0,10,3,12,9,7,11,6,2] [] [] t172961 = true := by
  decide +kernel
def t172960 : CertTree := (.conflictDup 0 3 8 10)
theorem t172960_ok : checkTreeNode 12 85 13 [1,4,12,10,3,0,9,7,11,6,2] [] [] t172960 = true := by
  decide +kernel
def t172959 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172959_ok : checkTreeNode 12 85 13 [1,4,0,10,3,0,9,7,11,6,2] [12] [] t172959 = true := by
  decide +kernel
def t172958 : CertTree := (.conflictDup 5 7 8 11)
theorem t172958_ok : checkTreeNode 12 85 13 [1,4,0,10,3,11,9,7,12,6,2] [] [] t172958 = true := by
  decide +kernel
def t172957 : CertTree := (.conflictDup 1 3 6 8)
theorem t172957_ok : checkTreeNode 12 85 13 [1,4,12,10,3,11,9,7,0,6,2] [] [] t172957 = true := by
  decide +kernel
def t172956 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172956_ok : checkTreeNode 12 85 13 [1,4,0,10,3,11,9,7,0,6,2] [12] [] t172956 = true := by
  decide +kernel
def t172955 : CertTree := (.conflictDup 4 7 7 10)
theorem t172955_ok : checkTreeNode 12 85 13 [1,4,10,0,3,12,9,7,11,6,2] [] [] t172955 = true := by
  decide +kernel
def t172954 : CertTree := (.conflictDup 1 4 7 11)
theorem t172954_ok : checkTreeNode 12 85 13 [1,4,10,12,3,0,9,7,11,6,2] [] [] t172954 = true := by
  decide +kernel
def t172953 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t172953_ok : checkTreeNode 12 85 13 [1,4,10,0,3,0,9,7,11,6,2] [12] [] t172953 = true := by
  decide +kernel
def t172952 : CertTree := (.branch false t194522 [(2,t194523),(8,t194524)])
theorem t172952_ok : checkTreeNode 12 85 13 [1,4,0,11,3,9,10,7,0,6,2] [] [] t172952 = true := by
  dsimp only [t172952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194522_ok,t194523_ok,t194524_ok]
  decide +kernel
def t172951 : CertTree := (.branch false t194519 [(3,t194520),(8,t194521)])
theorem t172951_ok : checkTreeNode 12 85 13 [1,4,11,0,3,9,10,7,0,6,2] [] [] t172951 = true := by
  dsimp only [t172951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194519_ok,t194520_ok,t194521_ok]
  decide +kernel
def t172950 : CertTree := (.advance 3 5 t194518)
theorem t172950_ok : checkTreeNode 12 85 13 [1,4,0,10,3,9,0,7,11,6,2] [] [] t172950 = true := by
  dsimp only [t172950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194518_ok]
  decide +kernel
def t172949 : CertTree := (.advance 3 5 t194517)
theorem t172949_ok : checkTreeNode 12 85 13 [1,4,0,10,3,9,11,7,0,6,2] [] [] t172949 = true := by
  dsimp only [t172949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194517_ok]
  decide +kernel
def t172948 : CertTree := (.branch false t194514 [(3,t194515),(6,t194516)])
theorem t172948_ok : checkTreeNode 12 85 13 [1,4,10,0,3,9,0,7,11,6,2] [] [] t172948 = true := by
  dsimp only [t172948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194514_ok,t194515_ok,t194516_ok]
  decide +kernel
def t172947 : CertTree := (.branch false t194511 [(3,t194512),(8,t194513)])
theorem t172947_ok : checkTreeNode 12 85 13 [1,4,10,0,3,9,11,7,0,6,2] [] [] t172947 = true := by
  dsimp only [t172947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194511_ok,t194512_ok,t194513_ok]
  decide +kernel
def t172946 : CertTree := (.branch false t194508 [(2,t194509),(8,t194510)])
theorem t172946_ok : checkTreeNode 12 85 13 [1,4,0,9,3,11,10,7,0,6,2] [] [] t172946 = true := by
  dsimp only [t172946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194508_ok,t194509_ok,t194510_ok]
  decide +kernel
def t172945 : CertTree := (.branch false t194505 [(5,t194506),(8,t194507)])
theorem t172945_ok : checkTreeNode 12 85 13 [1,4,11,9,3,0,10,7,0,6,2] [] [] t172945 = true := by
  dsimp only [t172945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194505_ok,t194506_ok,t194507_ok]
  decide +kernel
def t172944 : CertTree := (.advance 4 6 t194504)
theorem t172944_ok : checkTreeNode 12 85 13 [1,4,0,9,3,10,0,7,11,6,2] [] [] t172944 = true := by
  dsimp only [t172944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194504_ok]
  decide +kernel
def t172943 : CertTree := (.advance 4 6 t194503)
theorem t172943_ok : checkTreeNode 12 85 13 [1,4,0,9,3,10,11,7,0,6,2] [] [] t172943 = true := by
  dsimp only [t172943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194503_ok]
  decide +kernel
def t139346 : CertTree := (.branch false t173509 [(3,t173510),(5,t173511)])
theorem t139346_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,5,11,9,4,2] [] [] t139346 = true := by
  dsimp only [t139346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173509_ok,t173510_ok,t173511_ok]
  decide +kernel
def t139345 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t139345_ok : checkTreeNode 12 85 12 [1,7,10,0,3,11,5,0,9,4,2] [] [] t139345 = true := by
  decide +kernel
def t139344 : CertTree := (.branch false t173506 [(5,t173507),(7,t173508)])
theorem t139344_ok : checkTreeNode 12 85 12 [1,7,10,11,3,0,5,0,9,4,2] [] [] t139344 = true := by
  dsimp only [t139344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173506_ok,t173507_ok,t173508_ok]
  decide +kernel
def t139343 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t139343_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,5,0,9,4,2] [11] [] t139343 = true := by
  decide +kernel
def t139342 : CertTree := (.conflictDup 5 7 8 10)
theorem t139342_ok : checkTreeNode 12 85 12 [1,7,0,0,3,10,5,9,11,4,2] [] [] t139342 = true := by
  decide +kernel
def t139341 : CertTree := (.conflictDup 3 5 6 8)
theorem t139341_ok : checkTreeNode 12 85 12 [1,7,0,11,3,10,5,9,0,4,2] [] [] t139341 = true := by
  decide +kernel
def t139340 : CertTree := (.conflictDup 1 3 4 7)
theorem t139340_ok : checkTreeNode 12 85 12 [1,7,11,0,3,10,5,9,0,4,2] [] [] t139340 = true := by
  decide +kernel
def t139339 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t139339_ok : checkTreeNode 12 85 12 [1,7,0,0,3,10,5,9,0,4,2] [11] [] t139339 = true := by
  decide +kernel
def t139338 : CertTree := (.branch false t173503 [(2,t173504),(5,t173505)])
theorem t139338_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,5,9,11,4,2] [] [] t139338 = true := by
  dsimp only [t139338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173503_ok,t173504_ok,t173505_ok]
  decide +kernel
def t139337 : CertTree := (.conflictDup 4 6 6 8)
theorem t139337_ok : checkTreeNode 12 85 12 [1,7,0,10,3,11,5,9,0,4,2] [] [] t139337 = true := by
  decide +kernel
def t139336 : CertTree := (.branch false t173500 [(5,t173501),(8,t173502)])
theorem t139336_ok : checkTreeNode 12 85 12 [1,7,11,10,3,0,5,9,0,4,2] [] [] t139336 = true := by
  dsimp only [t139336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173500_ok,t173501_ok,t173502_ok]
  decide +kernel
def t139335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t139335_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,5,9,0,4,2] [11] [] t139335 = true := by
  decide +kernel
def t139334 : CertTree := (.conflictDup 1 3 8 11)
theorem t139334_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,5,9,11,4,2] [] [] t139334 = true := by
  decide +kernel
def t139333 : CertTree := (.conflictDup 4 6 6 8)
theorem t139333_ok : checkTreeNode 12 85 12 [1,7,10,0,3,11,5,9,0,4,2] [] [] t139333 = true := by
  decide +kernel
def t139332 : CertTree := (.conflictDup 3 5 6 8)
theorem t139332_ok : checkTreeNode 12 85 12 [1,7,10,11,3,0,5,9,0,4,2] [] [] t139332 = true := by
  decide +kernel
def t139331 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139331_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,5,9,0,4,2] [11] [] t139331 = true := by
  decide +kernel
def t139330 : CertTree := (.conflictDup 4 7 8 11)
theorem t139330_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,5,10,11,4,2] [] [] t139330 = true := by
  decide +kernel
def t139329 : CertTree := (.conflictDup 3 5 5 7)
theorem t139329_ok : checkTreeNode 12 85 12 [1,7,0,11,3,9,5,10,0,4,2] [] [] t139329 = true := by
  decide +kernel
def t139328 : CertTree := (.advance 4 6 t173499)
theorem t139328_ok : checkTreeNode 12 85 12 [1,7,11,0,3,9,5,10,0,4,2] [] [] t139328 = true := by
  dsimp only [t139328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173499_ok]
  decide +kernel
def t139327 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t139327_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,5,10,0,4,2] [11] [] t139327 = true := by
  decide +kernel
def t139326 : CertTree := (.conflictDup 4 7 8 11)
theorem t139326_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,5,0,11,4,2] [] [] t139326 = true := by
  decide +kernel
def t139325 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t139325_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,5,11,0,4,2] [] [] t139325 = true := by
  decide +kernel
def t139324 : CertTree := (.dual 10001 [(1429,p 0x1744841c420c),(2857,p 0xaa2420e)] [])
theorem t139324_ok : checkTreeNode 12 85 12 [1,7,11,10,3,9,5,0,0,4,2] [] [] t139324 = true := by
  decide +kernel
def t139323 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t139323_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,5,0,0,4,2] [11] [] t139323 = true := by
  decide +kernel
def t139322 : CertTree := (.conflictDup 6 8 8 11)
theorem t139322_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,5,11,10,4,2] [] [] t139322 = true := by
  decide +kernel
def t139321 : CertTree := (.conflictDup 5 7 8 11)
theorem t139321_ok : checkTreeNode 12 85 12 [1,7,0,9,3,11,5,0,10,4,2] [] [] t139321 = true := by
  decide +kernel
def t139320 : CertTree := (.advance 3 5 t173498)
theorem t139320_ok : checkTreeNode 12 85 12 [1,7,11,9,3,0,5,0,10,4,2] [] [] t139320 = true := by
  dsimp only [t139320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173498_ok]
  decide +kernel
def t139319 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t139319_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,5,0,10,4,2] [11] [] t139319 = true := by
  decide +kernel
def t139318 : CertTree := (.conflictDup 6 8 8 10)
theorem t139318_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,5,10,11,4,2] [] [] t139318 = true := by
  decide +kernel
def t139317 : CertTree := (.advance 3 5 t173497)
theorem t139317_ok : checkTreeNode 12 85 12 [1,7,0,9,3,11,5,10,0,4,2] [] [] t139317 = true := by
  dsimp only [t139317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173497_ok]
  decide +kernel
def t139316 : CertTree := (.advance 3 5 t173496)
theorem t139316_ok : checkTreeNode 12 85 12 [1,7,11,9,3,0,5,10,0,4,2] [] [] t139316 = true := by
  dsimp only [t139316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173496_ok]
  decide +kernel
def t139315 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t139315_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,5,10,0,4,2] [11] [] t139315 = true := by
  decide +kernel
def t139314 : CertTree := (.conflictDup 5 7 8 10)
theorem t139314_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,5,0,11,4,2] [] [] t139314 = true := by
  decide +kernel
def t139313 : CertTree := (.advance 3 5 t173495)
theorem t139313_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,5,11,0,4,2] [] [] t139313 = true := by
  dsimp only [t139313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173495_ok]
  decide +kernel
def t139312 : CertTree := (.conflictDup 1 3 4 7)
theorem t139312_ok : checkTreeNode 12 85 12 [1,7,11,9,3,10,5,0,0,4,2] [] [] t139312 = true := by
  decide +kernel
def t139311 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t139311_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,5,0,0,4,2] [11] [] t139311 = true := by
  decide +kernel
def t139310 : CertTree := (.conflictDup 1 3 8 11)
theorem t139310_ok : checkTreeNode 12 85 12 [1,7,10,9,3,0,5,0,11,4,2] [] [] t139310 = true := by
  decide +kernel
def t139309 : CertTree := (.advance 3 5 t173494)
theorem t139309_ok : checkTreeNode 12 85 12 [1,7,10,9,3,0,5,11,0,4,2] [] [] t139309 = true := by
  dsimp only [t139309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173494_ok]
  decide +kernel
def t139308 : CertTree := (.conflictDup 2 4 4 7)
theorem t139308_ok : checkTreeNode 12 85 12 [1,7,10,9,3,11,5,0,0,4,2] [] [] t139308 = true := by
  decide +kernel
def t139307 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t139307_ok : checkTreeNode 12 85 12 [1,7,10,9,3,0,5,0,0,4,2] [11] [] t139307 = true := by
  decide +kernel
def t139306 : CertTree := (.conflictDup 0 3 8 11)
theorem t139306_ok : checkTreeNode 12 85 12 [1,7,9,0,3,0,5,10,11,4,2] [] [] t139306 = true := by
  decide +kernel
def t139305 : CertTree := (.conflictDup 1 3 5 7)
theorem t139305_ok : checkTreeNode 12 85 12 [1,7,9,0,3,11,5,10,0,4,2] [] [] t139305 = true := by
  decide +kernel
def t139304 : CertTree := (.branch false t173491 [(5,t173492),(8,t173493)])
theorem t139304_ok : checkTreeNode 12 85 12 [1,7,9,11,3,0,5,10,0,4,2] [] [] t139304 = true := by
  dsimp only [t139304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173491_ok,t173492_ok,t173493_ok]
  decide +kernel
def t139303 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139303_ok : checkTreeNode 12 85 12 [1,7,9,0,3,0,5,10,0,4,2] [11] [] t139303 = true := by
  decide +kernel
def t139302 : CertTree := (.conflictDup 0 3 8 11)
theorem t139302_ok : checkTreeNode 12 85 12 [1,7,9,0,3,10,5,0,11,4,2] [] [] t139302 = true := by
  decide +kernel
def t139301 : CertTree := (.conflictDup 1 3 6 8)
theorem t139301_ok : checkTreeNode 12 85 12 [1,7,9,0,3,10,5,11,0,4,2] [] [] t139301 = true := by
  decide +kernel
def t139300 : CertTree := (.dual 10001 [(1429,p 0x1744841c420c),(2857,p 0xaa2420e)] [])
theorem t139300_ok : checkTreeNode 12 85 12 [1,7,9,11,3,10,5,0,0,4,2] [] [] t139300 = true := by
  decide +kernel
def t139299 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t139299_ok : checkTreeNode 12 85 12 [1,7,9,0,3,10,5,0,0,4,2] [11] [] t139299 = true := by
  decide +kernel
def t139298 : CertTree := (.conflictDup 0 3 8 11)
theorem t139298_ok : checkTreeNode 12 85 12 [1,7,9,10,3,0,5,0,11,4,2] [] [] t139298 = true := by
  decide +kernel
def t139297 : CertTree := (.conflictDup 1 3 6 8)
theorem t139297_ok : checkTreeNode 12 85 12 [1,7,9,10,3,0,5,11,0,4,2] [] [] t139297 = true := by
  decide +kernel
def t139296 : CertTree := (.conflictDup 1 3 5 7)
theorem t139296_ok : checkTreeNode 12 85 12 [1,7,9,10,3,11,5,0,0,4,2] [] [] t139296 = true := by
  decide +kernel
def t139295 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t139295_ok : checkTreeNode 12 85 12 [1,7,9,10,3,0,5,0,0,4,2] [11] [] t139295 = true := by
  decide +kernel
def t138745 : CertTree := (.conflictDup 4 7 7 11)
theorem t138745_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,10,9,7,6,2] [] [] t138745 = true := by
  decide +kernel
def t138744 : CertTree := (.branch false t172974 [(2,t172975),(5,t172976)])
theorem t138744_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,10,9,7,6,2] [] [] t138744 = true := by
  dsimp only [t138744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172974_ok,t172975_ok,t172976_ok]
  decide +kernel
def t138743 : CertTree := (.conflictDup 1 3 8 11)
theorem t138743_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,10,9,7,6,2] [] [] t138743 = true := by
  decide +kernel
def t138742 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138742_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,10,9,7,6,2] [11] [] t138742 = true := by
  decide +kernel
def t138741 : CertTree := (.conflictDup 4 7 7 10)
theorem t138741_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,9,10,7,6,2] [] [] t138741 = true := by
  decide +kernel
def t138740 : CertTree := (.branch false t172971 [(2,t172972),(5,t172973)])
theorem t138740_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,9,10,7,6,2] [] [] t138740 = true := by
  dsimp only [t138740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172971_ok,t172972_ok,t172973_ok]
  decide +kernel
def t138739 : CertTree := (.conflictDup 1 3 8 11)
theorem t138739_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,9,10,7,6,2] [] [] t138739 = true := by
  decide +kernel
def t138738 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138738_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,9,10,7,6,2] [11] [] t138738 = true := by
  decide +kernel
def t138737 : CertTree := (.conflictDup 4 7 7 10)
theorem t138737_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,11,10,7,6,2] [] [] t138737 = true := by
  decide +kernel
def t138736 : CertTree := (.conflictDup 3 6 7 10)
theorem t138736_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,0,10,7,6,2] [] [] t138736 = true := by
  decide +kernel
def t138735 : CertTree := (.conflictDup 1 3 8 11)
theorem t138735_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,0,10,7,6,2] [] [] t138735 = true := by
  decide +kernel
def t138734 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138734_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,0,10,7,6,2] [11] [] t138734 = true := by
  decide +kernel
def t138733 : CertTree := (.advance 4 6 t172970)
theorem t138733_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,10,11,7,6,2] [] [] t138733 = true := by
  dsimp only [t138733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172970_ok]
  decide +kernel
def t138732 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t138732_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,10,0,7,6,2] [] [] t138732 = true := by
  decide +kernel
def t138731 : CertTree := (.conflictDup 1 3 8 11)
theorem t138731_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,10,0,7,6,2] [] [] t138731 = true := by
  decide +kernel
def t138730 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t138730_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,10,0,7,6,2] [11] [] t138730 = true := by
  decide +kernel
def t138729 : CertTree := (.advance 3 5 t172969)
theorem t138729_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,11,10,7,6,2] [] [] t138729 = true := by
  dsimp only [t138729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172969_ok]
  decide +kernel
def t138728 : CertTree := (.conflictDup 3 6 7 10)
theorem t138728_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,0,10,7,6,2] [] [] t138728 = true := by
  decide +kernel
def t138727 : CertTree := (.conflictDup 1 3 8 11)
theorem t138727_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,0,10,7,6,2] [] [] t138727 = true := by
  decide +kernel
def t138726 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138726_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,0,10,7,6,2] [11] [] t138726 = true := by
  decide +kernel
def t138725 : CertTree := (.advance 3 5 t172968)
theorem t138725_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,10,11,7,6,2] [] [] t138725 = true := by
  dsimp only [t138725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172968_ok]
  decide +kernel
def t138724 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t138724_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,10,0,7,6,2] [] [] t138724 = true := by
  decide +kernel
def t138723 : CertTree := (.conflictDup 1 3 8 11)
theorem t138723_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,10,0,7,6,2] [] [] t138723 = true := by
  decide +kernel
def t138722 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t138722_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,10,0,7,6,2] [11] [] t138722 = true := by
  decide +kernel
def t138721 : CertTree := (.conflictDup 4 7 7 11)
theorem t138721_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,11,7,9,6,2] [] [] t138721 = true := by
  decide +kernel
def t138720 : CertTree := (.conflictDup 3 6 7 11)
theorem t138720_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,0,7,9,6,2] [] [] t138720 = true := by
  decide +kernel
def t138719 : CertTree := (.conflictDup 1 3 8 10)
theorem t138719_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,0,7,9,6,2] [] [] t138719 = true := by
  decide +kernel
def t138718 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138718_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,0,7,9,6,2] [11] [] t138718 = true := by
  decide +kernel
def t138717 : CertTree := (.branch false t172965 [(2,t172966),(5,t172967)])
theorem t138717_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,11,7,9,6,2] [] [] t138717 = true := by
  dsimp only [t138717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172965_ok,t172966_ok,t172967_ok]
  decide +kernel
def t138716 : CertTree := (.conflictDup 3 6 7 11)
theorem t138716_ok : checkTreeNode 12 85 12 [1,4,0,10,3,11,0,7,9,6,2] [] [] t138716 = true := by
  decide +kernel
def t138715 : CertTree := (.conflictDup 1 3 8 10)
theorem t138715_ok : checkTreeNode 12 85 12 [1,4,11,10,3,0,0,7,9,6,2] [] [] t138715 = true := by
  decide +kernel
def t138714 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138714_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,0,7,9,6,2] [11] [] t138714 = true := by
  decide +kernel
def t138713 : CertTree := (.conflictDup 5 7 8 11)
theorem t138713_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,9,7,11,6,2] [] [] t138713 = true := by
  decide +kernel
def t138712 : CertTree := (.branch false t172962 [(2,t172963),(8,t172964)])
theorem t138712_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,9,7,0,6,2] [] [] t138712 = true := by
  dsimp only [t138712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172962_ok,t172963_ok,t172964_ok]
  decide +kernel
def t138711 : CertTree := (.conflictDup 0 3 6 8)
theorem t138711_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,9,7,0,6,2] [] [] t138711 = true := by
  decide +kernel
def t138710 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138710_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,9,7,0,6,2] [11] [] t138710 = true := by
  decide +kernel
def t138709 : CertTree := (.branch false t172959 [(2,t172960),(5,t172961)])
theorem t138709_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,9,7,11,6,2] [] [] t138709 = true := by
  dsimp only [t138709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172959_ok,t172960_ok,t172961_ok]
  decide +kernel
def t138708 : CertTree := (.branch false t172956 [(2,t172957),(8,t172958)])
theorem t138708_ok : checkTreeNode 12 85 12 [1,4,0,10,3,11,9,7,0,6,2] [] [] t138708 = true := by
  dsimp only [t138708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172956_ok,t172957_ok,t172958_ok]
  decide +kernel
def t138707 : CertTree := (.conflictDup 0 3 6 8)
theorem t138707_ok : checkTreeNode 12 85 12 [1,4,11,10,3,0,9,7,0,6,2] [] [] t138707 = true := by
  decide +kernel
def t138706 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138706_ok : checkTreeNode 12 85 12 [1,4,0,10,3,0,9,7,0,6,2] [11] [] t138706 = true := by
  decide +kernel
def t138705 : CertTree := (.branch false t172953 [(3,t172954),(5,t172955)])
theorem t138705_ok : checkTreeNode 12 85 12 [1,4,10,0,3,0,9,7,11,6,2] [] [] t138705 = true := by
  dsimp only [t138705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172953_ok,t172954_ok,t172955_ok]
  decide +kernel
def t138704 : CertTree := (.conflictDup 1 3 4 6)
theorem t138704_ok : checkTreeNode 12 85 12 [1,4,10,0,3,11,9,7,0,6,2] [] [] t138704 = true := by
  decide +kernel
def t138703 : CertTree := (.conflictDup 1 3 3 5)
theorem t138703_ok : checkTreeNode 12 85 12 [1,4,10,11,3,0,9,7,0,6,2] [] [] t138703 = true := by
  decide +kernel
def t138702 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138702_ok : checkTreeNode 12 85 12 [1,4,10,0,3,0,9,7,0,6,2] [11] [] t138702 = true := by
  decide +kernel
def t138701 : CertTree := (.conflictDup 6 8 8 11)
theorem t138701_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,11,7,10,6,2] [] [] t138701 = true := by
  decide +kernel
def t138700 : CertTree := (.conflictDup 3 6 7 10)
theorem t138700_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,0,7,10,6,2] [] [] t138700 = true := by
  decide +kernel
def t138699 : CertTree := (.conflictDup 0 3 8 10)
theorem t138699_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,0,7,10,6,2] [] [] t138699 = true := by
  decide +kernel
def t138698 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138698_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,0,7,10,6,2] [11] [] t138698 = true := by
  decide +kernel
def t138697 : CertTree := (.conflictDup 5 7 8 11)
theorem t138697_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,10,7,11,6,2] [] [] t138697 = true := by
  decide +kernel
def t138696 : CertTree := (.advance 4 6 t172952)
theorem t138696_ok : checkTreeNode 12 85 12 [1,4,0,11,3,9,10,7,0,6,2] [] [] t138696 = true := by
  dsimp only [t138696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172952_ok]
  decide +kernel
def t138695 : CertTree := (.advance 4 6 t172951)
theorem t138695_ok : checkTreeNode 12 85 12 [1,4,11,0,3,9,10,7,0,6,2] [] [] t138695 = true := by
  dsimp only [t138695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172951_ok]
  decide +kernel
def t138694 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138694_ok : checkTreeNode 12 85 12 [1,4,0,0,3,9,10,7,0,6,2] [11] [] t138694 = true := by
  decide +kernel
def t138693 : CertTree := (.advance 4 6 t172950)
theorem t138693_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,0,7,11,6,2] [] [] t138693 = true := by
  dsimp only [t138693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172950_ok]
  decide +kernel
def t138692 : CertTree := (.advance 4 6 t172949)
theorem t138692_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,11,7,0,6,2] [] [] t138692 = true := by
  dsimp only [t138692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172949_ok]
  decide +kernel
def t138691 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t138691_ok : checkTreeNode 12 85 12 [1,4,11,10,3,9,0,7,0,6,2] [] [] t138691 = true := by
  decide +kernel
def t138690 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t138690_ok : checkTreeNode 12 85 12 [1,4,0,10,3,9,0,7,0,6,2] [11] [] t138690 = true := by
  decide +kernel
def t138689 : CertTree := (.advance 4 6 t172948)
theorem t138689_ok : checkTreeNode 12 85 12 [1,4,10,0,3,9,0,7,11,6,2] [] [] t138689 = true := by
  dsimp only [t138689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172948_ok]
  decide +kernel
def t138688 : CertTree := (.advance 4 6 t172947)
theorem t138688_ok : checkTreeNode 12 85 12 [1,4,10,0,3,9,11,7,0,6,2] [] [] t138688 = true := by
  dsimp only [t138688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172947_ok]
  decide +kernel
def t138687 : CertTree := (.conflictDup 1 3 3 5)
theorem t138687_ok : checkTreeNode 12 85 12 [1,4,10,11,3,9,0,7,0,6,2] [] [] t138687 = true := by
  decide +kernel
def t138686 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t138686_ok : checkTreeNode 12 85 12 [1,4,10,0,3,9,0,7,0,6,2] [11] [] t138686 = true := by
  decide +kernel
def t138685 : CertTree := (.conflictDup 6 8 8 11)
theorem t138685_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,11,7,10,6,2] [] [] t138685 = true := by
  decide +kernel
def t138684 : CertTree := (.conflictDup 3 6 7 10)
theorem t138684_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,0,7,10,6,2] [] [] t138684 = true := by
  decide +kernel
def t138683 : CertTree := (.conflictDup 0 3 8 10)
theorem t138683_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,0,7,10,6,2] [] [] t138683 = true := by
  decide +kernel
def t138682 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138682_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,0,7,10,6,2] [11] [] t138682 = true := by
  decide +kernel
def t138681 : CertTree := (.conflictDup 6 8 8 10)
theorem t138681_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,10,7,11,6,2] [] [] t138681 = true := by
  decide +kernel
def t138680 : CertTree := (.advance 3 5 t172946)
theorem t138680_ok : checkTreeNode 12 85 12 [1,4,0,9,3,11,10,7,0,6,2] [] [] t138680 = true := by
  dsimp only [t138680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172946_ok]
  decide +kernel
def t138679 : CertTree := (.advance 3 5 t172945)
theorem t138679_ok : checkTreeNode 12 85 12 [1,4,11,9,3,0,10,7,0,6,2] [] [] t138679 = true := by
  dsimp only [t138679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172945_ok]
  decide +kernel
def t138678 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138678_ok : checkTreeNode 12 85 12 [1,4,0,9,3,0,10,7,0,6,2] [11] [] t138678 = true := by
  decide +kernel
def t138677 : CertTree := (.advance 3 5 t172944)
theorem t138677_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,0,7,11,6,2] [] [] t138677 = true := by
  dsimp only [t138677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172944_ok]
  decide +kernel
def t138676 : CertTree := (.advance 3 5 t172943)
theorem t138676_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,11,7,0,6,2] [] [] t138676 = true := by
  dsimp only [t138676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172943_ok]
  decide +kernel
def t138675 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t138675_ok : checkTreeNode 12 85 12 [1,4,11,9,3,10,0,7,0,6,2] [] [] t138675 = true := by
  decide +kernel
def t138674 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t138674_ok : checkTreeNode 12 85 12 [1,4,0,9,3,10,0,7,0,6,2] [11] [] t138674 = true := by
  decide +kernel
def t138673 : CertTree := (.conflictDup 6 8 8 10)
theorem t138673_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,10,7,11,6,2] [] [] t138673 = true := by
  decide +kernel
def t138672 : CertTree := (.conflictDup 0 3 4 6)
theorem t138672_ok : checkTreeNode 12 85 12 [1,4,9,0,3,11,10,7,0,6,2] [] [] t138672 = true := by
  decide +kernel
def t138671 : CertTree := (.conflictDup 0 3 3 5)
theorem t138671_ok : checkTreeNode 12 85 12 [1,4,9,11,3,0,10,7,0,6,2] [] [] t138671 = true := by
  decide +kernel
def t138670 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t138670_ok : checkTreeNode 12 85 12 [1,4,9,0,3,0,10,7,0,6,2] [11] [] t138670 = true := by
  decide +kernel
def t100653 : CertTree := (.conflictDup 6 8 8 11)
theorem t100653_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,5,10,9,4,2] [] [] t100653 = true := by
  decide +kernel
def t100652 : CertTree := (.conflictDup 5 7 8 11)
theorem t100652_ok : checkTreeNode 12 85 11 [1,7,0,0,3,10,5,0,9,4,2] [] [] t100652 = true := by
  decide +kernel
def t100651 : CertTree := (.conflictDup 3 5 8 10)
theorem t100651_ok : checkTreeNode 12 85 11 [1,7,0,10,3,0,5,0,9,4,2] [] [] t100651 = true := by
  decide +kernel
def t100650 : CertTree := (.branch false t139343 [(3,t139344),(5,t139345),(7,t139346)])
theorem t100650_ok : checkTreeNode 12 85 11 [1,7,10,0,3,0,5,0,9,4,2] [] [] t100650 = true := by
  dsimp only [t100650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139343_ok,t139344_ok,t139345_ok,t139346_ok]
  decide +kernel
def t100649 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t100649_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,5,0,9,4,2] [10] [] t100649 = true := by
  decide +kernel
def t100648 : CertTree := (.conflictDup 6 8 8 10)
theorem t100648_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,5,9,10,4,2] [] [] t100648 = true := by
  decide +kernel
def t100647 : CertTree := (.branch false t139339 [(2,t139340),(3,t139341),(8,t139342)])
theorem t100647_ok : checkTreeNode 12 85 11 [1,7,0,0,3,10,5,9,0,4,2] [] [] t100647 = true := by
  dsimp only [t100647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139339_ok,t139340_ok,t139341_ok,t139342_ok]
  decide +kernel
def t100646 : CertTree := (.branch false t139335 [(2,t139336),(5,t139337),(8,t139338)])
theorem t100646_ok : checkTreeNode 12 85 11 [1,7,0,10,3,0,5,9,0,4,2] [] [] t100646 = true := by
  dsimp only [t100646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139335_ok,t139336_ok,t139337_ok,t139338_ok]
  decide +kernel
def t100645 : CertTree := (.branch false t139331 [(3,t139332),(5,t139333),(8,t139334)])
theorem t100645_ok : checkTreeNode 12 85 11 [1,7,10,0,3,0,5,9,0,4,2] [] [] t100645 = true := by
  dsimp only [t100645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139331_ok,t139332_ok,t139333_ok,t139334_ok]
  decide +kernel
def t100644 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100644_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,5,9,0,4,2] [10] [] t100644 = true := by
  decide +kernel
def t100643 : CertTree := (.conflictDup 5 7 8 10)
theorem t100643_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,5,0,10,4,2] [] [] t100643 = true := by
  decide +kernel
def t100642 : CertTree := (.branch false t139327 [(2,t139328),(3,t139329),(8,t139330)])
theorem t100642_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,5,10,0,4,2] [] [] t100642 = true := by
  dsimp only [t100642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139327_ok,t139328_ok,t139329_ok,t139330_ok]
  decide +kernel
def t100641 : CertTree := (.branch false t139323 [(2,t139324),(7,t139325),(8,t139326)])
theorem t100641_ok : checkTreeNode 12 85 11 [1,7,0,10,3,9,5,0,0,4,2] [] [] t100641 = true := by
  dsimp only [t100641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139323_ok,t139324_ok,t139325_ok,t139326_ok]
  decide +kernel
def t100640 : CertTree := (.conflictDup 1 3 4 7)
theorem t100640_ok : checkTreeNode 12 85 11 [1,7,10,0,3,9,5,0,0,4,2] [] [] t100640 = true := by
  decide +kernel
def t100639 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t100639_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,5,0,0,4,2] [10] [] t100639 = true := by
  decide +kernel
def t100638 : CertTree := (.branch false t139319 [(2,t139320),(5,t139321),(7,t139322)])
theorem t100638_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,5,0,10,4,2] [] [] t100638 = true := by
  dsimp only [t100638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139319_ok,t139320_ok,t139321_ok,t139322_ok]
  decide +kernel
def t100637 : CertTree := (.branch false t139315 [(2,t139316),(5,t139317),(8,t139318)])
theorem t100637_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,5,10,0,4,2] [] [] t100637 = true := by
  dsimp only [t100637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139315_ok,t139316_ok,t139317_ok,t139318_ok]
  decide +kernel
def t100636 : CertTree := (.branch false t139311 [(2,t139312),(7,t139313),(8,t139314)])
theorem t100636_ok : checkTreeNode 12 85 11 [1,7,0,9,3,10,5,0,0,4,2] [] [] t100636 = true := by
  dsimp only [t100636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139311_ok,t139312_ok,t139313_ok,t139314_ok]
  decide +kernel
def t100635 : CertTree := (.branch false t139307 [(5,t139308),(7,t139309),(8,t139310)])
theorem t100635_ok : checkTreeNode 12 85 11 [1,7,10,9,3,0,5,0,0,4,2] [] [] t100635 = true := by
  dsimp only [t100635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139307_ok,t139308_ok,t139309_ok,t139310_ok]
  decide +kernel
def t100634 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t100634_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,5,0,0,4,2] [10] [] t100634 = true := by
  decide +kernel
def t100633 : CertTree := (.conflictDup 1 3 8 11)
theorem t100633_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,5,0,10,4,2] [] [] t100633 = true := by
  decide +kernel
def t100632 : CertTree := (.branch false t139303 [(3,t139304),(5,t139305),(8,t139306)])
theorem t100632_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,5,10,0,4,2] [] [] t100632 = true := by
  dsimp only [t100632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139303_ok,t139304_ok,t139305_ok,t139306_ok]
  decide +kernel
def t100631 : CertTree := (.branch false t139299 [(3,t139300),(7,t139301),(8,t139302)])
theorem t100631_ok : checkTreeNode 12 85 11 [1,7,9,0,3,10,5,0,0,4,2] [] [] t100631 = true := by
  dsimp only [t100631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139299_ok,t139300_ok,t139301_ok,t139302_ok]
  decide +kernel
def t100630 : CertTree := (.branch false t139295 [(5,t139296),(7,t139297),(8,t139298)])
theorem t100630_ok : checkTreeNode 12 85 11 [1,7,9,10,3,0,5,0,0,4,2] [] [] t100630 = true := by
  dsimp only [t100630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139295_ok,t139296_ok,t139297_ok,t139298_ok]
  decide +kernel
def t100629 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100629_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,5,0,0,4,2] [10] [] t100629 = true := by
  decide +kernel
def t99992 : CertTree := (.branch false t138742 [(2,t138743),(3,t138744),(5,t138745)])
theorem t99992_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,10,9,7,6,2] [] [] t99992 = true := by
  dsimp only [t99992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138742_ok,t138743_ok,t138744_ok,t138745_ok]
  decide +kernel
def t99991 : CertTree := (.conflictDup 4 6 8 10)
theorem t99991_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,0,9,7,6,2] [] [] t99991 = true := by
  decide +kernel
def t99990 : CertTree := (.conflictDup 3 5 8 10)
theorem t99990_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,0,9,7,6,2] [] [] t99990 = true := by
  decide +kernel
def t99989 : CertTree := (.conflictDup 0 3 8 11)
theorem t99989_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,0,9,7,6,2] [] [] t99989 = true := by
  decide +kernel
def t99988 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t99988_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,0,9,7,6,2] [10] [] t99988 = true := by
  decide +kernel
def t99987 : CertTree := (.branch false t138738 [(2,t138739),(3,t138740),(5,t138741)])
theorem t99987_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,9,10,7,6,2] [] [] t99987 = true := by
  dsimp only [t99987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138738_ok,t138739_ok,t138740_ok,t138741_ok]
  decide +kernel
def t99986 : CertTree := (.conflictDup 4 6 8 10)
theorem t99986_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,9,0,7,6,2] [] [] t99986 = true := by
  decide +kernel
def t99985 : CertTree := (.conflictDup 3 5 8 10)
theorem t99985_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,9,0,7,6,2] [] [] t99985 = true := by
  decide +kernel
def t99984 : CertTree := (.conflictDup 0 3 8 11)
theorem t99984_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,9,0,7,6,2] [] [] t99984 = true := by
  decide +kernel
def t99983 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t99983_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,9,0,7,6,2] [10] [] t99983 = true := by
  decide +kernel
def t99982 : CertTree := (.branch false t138734 [(2,t138735),(3,t138736),(6,t138737)])
theorem t99982_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,0,10,7,6,2] [] [] t99982 = true := by
  dsimp only [t99982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138734_ok,t138735_ok,t138736_ok,t138737_ok]
  decide +kernel
def t99981 : CertTree := (.branch false t138730 [(2,t138731),(3,t138732),(7,t138733)])
theorem t99981_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,10,0,7,6,2] [] [] t99981 = true := by
  dsimp only [t99981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138730_ok,t138731_ok,t138732_ok,t138733_ok]
  decide +kernel
def t99980 : CertTree := (.conflictDup 3 5 8 10)
theorem t99980_ok : checkTreeNode 12 85 11 [1,4,0,10,3,9,0,0,7,6,2] [] [] t99980 = true := by
  decide +kernel
def t99979 : CertTree := (.conflictDup 0 3 8 11)
theorem t99979_ok : checkTreeNode 12 85 11 [1,4,10,0,3,9,0,0,7,6,2] [] [] t99979 = true := by
  decide +kernel
def t99978 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t99978_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,0,0,7,6,2] [10] [] t99978 = true := by
  decide +kernel
def t99977 : CertTree := (.branch false t138726 [(2,t138727),(5,t138728),(6,t138729)])
theorem t99977_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,0,10,7,6,2] [] [] t99977 = true := by
  dsimp only [t99977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138726_ok,t138727_ok,t138728_ok,t138729_ok]
  decide +kernel
def t99976 : CertTree := (.branch false t138722 [(2,t138723),(5,t138724),(7,t138725)])
theorem t99976_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,10,0,7,6,2] [] [] t99976 = true := by
  dsimp only [t99976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138722_ok,t138723_ok,t138724_ok,t138725_ok]
  decide +kernel
def t99975 : CertTree := (.conflictDup 4 6 8 10)
theorem t99975_ok : checkTreeNode 12 85 11 [1,4,0,9,3,10,0,0,7,6,2] [] [] t99975 = true := by
  decide +kernel
def t99974 : CertTree := (.conflictDup 0 3 8 11)
theorem t99974_ok : checkTreeNode 12 85 11 [1,4,10,9,3,0,0,0,7,6,2] [] [] t99974 = true := by
  decide +kernel
def t99973 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t99973_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,0,0,7,6,2] [10] [] t99973 = true := by
  decide +kernel
def t99972 : CertTree := (.conflictDup 6 8 8 11)
theorem t99972_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,10,7,9,6,2] [] [] t99972 = true := by
  decide +kernel
def t99971 : CertTree := (.branch false t138718 [(2,t138719),(3,t138720),(6,t138721)])
theorem t99971_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,0,7,9,6,2] [] [] t99971 = true := by
  dsimp only [t99971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138718_ok,t138719_ok,t138720_ok,t138721_ok]
  decide +kernel
def t99970 : CertTree := (.branch false t138714 [(2,t138715),(5,t138716),(6,t138717)])
theorem t99970_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,0,7,9,6,2] [] [] t99970 = true := by
  dsimp only [t99970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138714_ok,t138715_ok,t138716_ok,t138717_ok]
  decide +kernel
def t99969 : CertTree := (.conflictDup 0 3 8 10)
theorem t99969_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,0,7,9,6,2] [] [] t99969 = true := by
  decide +kernel
def t99968 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t99968_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,0,7,9,6,2] [10] [] t99968 = true := by
  decide +kernel
def t99967 : CertTree := (.conflictDup 6 8 8 10)
theorem t99967_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,9,7,10,6,2] [] [] t99967 = true := by
  decide +kernel
def t99966 : CertTree := (.branch false t138710 [(2,t138711),(3,t138712),(8,t138713)])
theorem t99966_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,9,7,0,6,2] [] [] t99966 = true := by
  dsimp only [t99966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138710_ok,t138711_ok,t138712_ok,t138713_ok]
  decide +kernel
def t99965 : CertTree := (.branch false t138706 [(2,t138707),(5,t138708),(8,t138709)])
theorem t99965_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,9,7,0,6,2] [] [] t99965 = true := by
  dsimp only [t99965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138706_ok,t138707_ok,t138708_ok,t138709_ok]
  decide +kernel
def t99964 : CertTree := (.branch false t138702 [(3,t138703),(5,t138704),(8,t138705)])
theorem t99964_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,9,7,0,6,2] [] [] t99964 = true := by
  dsimp only [t99964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138702_ok,t138703_ok,t138704_ok,t138705_ok]
  decide +kernel
def t99963 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99963_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,9,7,0,6,2] [10] [] t99963 = true := by
  decide +kernel
def t99962 : CertTree := (.branch false t138698 [(2,t138699),(3,t138700),(6,t138701)])
theorem t99962_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,0,7,10,6,2] [] [] t99962 = true := by
  dsimp only [t99962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138698_ok,t138699_ok,t138700_ok,t138701_ok]
  decide +kernel
def t99961 : CertTree := (.branch false t138694 [(2,t138695),(3,t138696),(8,t138697)])
theorem t99961_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,10,7,0,6,2] [] [] t99961 = true := by
  dsimp only [t99961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138694_ok,t138695_ok,t138696_ok,t138697_ok]
  decide +kernel
def t99960 : CertTree := (.branch false t138690 [(2,t138691),(6,t138692),(8,t138693)])
theorem t99960_ok : checkTreeNode 12 85 11 [1,4,0,10,3,9,0,7,0,6,2] [] [] t99960 = true := by
  dsimp only [t99960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138690_ok,t138691_ok,t138692_ok,t138693_ok]
  decide +kernel
def t99959 : CertTree := (.branch false t138686 [(3,t138687),(6,t138688),(8,t138689)])
theorem t99959_ok : checkTreeNode 12 85 11 [1,4,10,0,3,9,0,7,0,6,2] [] [] t99959 = true := by
  dsimp only [t99959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138686_ok,t138687_ok,t138688_ok,t138689_ok]
  decide +kernel
def t99958 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t99958_ok : checkTreeNode 12 85 11 [1,4,0,0,3,9,0,7,0,6,2] [10] [] t99958 = true := by
  decide +kernel
def t99957 : CertTree := (.branch false t138682 [(2,t138683),(5,t138684),(6,t138685)])
theorem t99957_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,0,7,10,6,2] [] [] t99957 = true := by
  dsimp only [t99957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138682_ok,t138683_ok,t138684_ok,t138685_ok]
  decide +kernel
def t99956 : CertTree := (.branch false t138678 [(2,t138679),(5,t138680),(8,t138681)])
theorem t99956_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,10,7,0,6,2] [] [] t99956 = true := by
  dsimp only [t99956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138678_ok,t138679_ok,t138680_ok,t138681_ok]
  decide +kernel
def t99955 : CertTree := (.branch false t138674 [(2,t138675),(6,t138676),(8,t138677)])
theorem t99955_ok : checkTreeNode 12 85 11 [1,4,0,9,3,10,0,7,0,6,2] [] [] t99955 = true := by
  dsimp only [t99955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138674_ok,t138675_ok,t138676_ok,t138677_ok]
  decide +kernel
def t99954 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t99954_ok : checkTreeNode 12 85 11 [1,4,10,9,3,0,0,7,0,6,2] [] [] t99954 = true := by
  decide +kernel
def t99953 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99953_ok : checkTreeNode 12 85 11 [1,4,0,9,3,0,0,7,0,6,2] [10] [] t99953 = true := by
  decide +kernel
def t99952 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t99952_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,0,7,10,6,2] [] [] t99952 = true := by
  decide +kernel
def t99951 : CertTree := (.branch false t138670 [(3,t138671),(5,t138672),(8,t138673)])
theorem t99951_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,10,7,0,6,2] [] [] t99951 = true := by
  dsimp only [t99951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138670_ok,t138671_ok,t138672_ok,t138673_ok]
  decide +kernel
def t99950 : CertTree := (.conflictDup 1 3 4 6)
theorem t99950_ok : checkTreeNode 12 85 11 [1,4,9,0,3,10,0,7,0,6,2] [] [] t99950 = true := by
  decide +kernel
def t99949 : CertTree := (.conflictDup 1 3 3 5)
theorem t99949_ok : checkTreeNode 12 85 11 [1,4,9,10,3,0,0,7,0,6,2] [] [] t99949 = true := by
  decide +kernel
def t99948 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t99948_ok : checkTreeNode 12 85 11 [1,4,9,0,3,0,0,7,0,6,2] [10] [] t99948 = true := by
  decide +kernel
def t62747 : CertTree := (.branch false t100649 [(2,t100650),(3,t100651),(5,t100652),(7,t100653)])
theorem t62747_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,5,0,9,4,2] [] [] t62747 = true := by
  dsimp only [t62747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100649_ok,t100650_ok,t100651_ok,t100652_ok,t100653_ok]
  decide +kernel
def t62746 : CertTree := (.branch false t100644 [(2,t100645),(3,t100646),(5,t100647),(8,t100648)])
theorem t62746_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,5,9,0,4,2] [] [] t62746 = true := by
  dsimp only [t62746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100644_ok,t100645_ok,t100646_ok,t100647_ok,t100648_ok]
  decide +kernel
def t62745 : CertTree := (.branch false t100639 [(2,t100640),(3,t100641),(7,t100642),(8,t100643)])
theorem t62745_ok : checkTreeNode 12 85 10 [1,7,0,0,3,9,5,0,0,4,2] [] [] t62745 = true := by
  dsimp only [t62745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100639_ok,t100640_ok,t100641_ok,t100642_ok,t100643_ok]
  decide +kernel
def t62744 : CertTree := (.branch false t100634 [(2,t100635),(5,t100636),(7,t100637),(8,t100638)])
theorem t62744_ok : checkTreeNode 12 85 10 [1,7,0,9,3,0,5,0,0,4,2] [] [] t62744 = true := by
  dsimp only [t62744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100634_ok,t100635_ok,t100636_ok,t100637_ok,t100638_ok]
  decide +kernel
def t62743 : CertTree := (.branch false t100629 [(3,t100630),(5,t100631),(7,t100632),(8,t100633)])
theorem t62743_ok : checkTreeNode 12 85 10 [1,7,9,0,3,0,5,0,0,4,2] [] [] t62743 = true := by
  dsimp only [t62743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100629_ok,t100630_ok,t100631_ok,t100632_ok,t100633_ok]
  decide +kernel
def t62742 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t62742_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,5,0,0,4,2] [9] [] t62742 = true := by
  decide +kernel
def t62036 : CertTree := (.branch false t99988 [(2,t99989),(3,t99990),(5,t99991),(6,t99992)])
theorem t62036_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,9,7,6,2] [] [] t62036 = true := by
  dsimp only [t62036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99988_ok,t99989_ok,t99990_ok,t99991_ok,t99992_ok]
  decide +kernel
def t62035 : CertTree := (.branch false t99983 [(2,t99984),(3,t99985),(5,t99986),(7,t99987)])
theorem t62035_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,9,0,7,6,2] [] [] t62035 = true := by
  dsimp only [t62035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99983_ok,t99984_ok,t99985_ok,t99986_ok,t99987_ok]
  decide +kernel
def t62034 : CertTree := (.branch false t99978 [(2,t99979),(3,t99980),(6,t99981),(7,t99982)])
theorem t62034_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,0,0,7,6,2] [] [] t62034 = true := by
  dsimp only [t62034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99978_ok,t99979_ok,t99980_ok,t99981_ok,t99982_ok]
  decide +kernel
def t62033 : CertTree := (.branch false t99973 [(2,t99974),(5,t99975),(6,t99976),(7,t99977)])
theorem t62033_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,0,0,7,6,2] [] [] t62033 = true := by
  dsimp only [t62033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99973_ok,t99974_ok,t99975_ok,t99976_ok,t99977_ok]
  decide +kernel
def t62032 : CertTree := (.conflictDup 1 3 8 10)
theorem t62032_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,0,0,7,6,2] [] [] t62032 = true := by
  decide +kernel
def t62031 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t62031_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,0,7,6,2] [9] [] t62031 = true := by
  decide +kernel
def t62030 : CertTree := (.branch false t99968 [(2,t99969),(3,t99970),(5,t99971),(6,t99972)])
theorem t62030_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,7,9,6,2] [] [] t62030 = true := by
  dsimp only [t62030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99968_ok,t99969_ok,t99970_ok,t99971_ok,t99972_ok]
  decide +kernel
def t62029 : CertTree := (.branch false t99963 [(2,t99964),(3,t99965),(5,t99966),(8,t99967)])
theorem t62029_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,9,7,0,6,2] [] [] t62029 = true := by
  dsimp only [t62029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99963_ok,t99964_ok,t99965_ok,t99966_ok,t99967_ok]
  decide +kernel
def t62028 : CertTree := (.branch false t99958 [(2,t99959),(3,t99960),(6,t99961),(8,t99962)])
theorem t62028_ok : checkTreeNode 12 85 10 [1,4,0,0,3,9,0,7,0,6,2] [] [] t62028 = true := by
  dsimp only [t62028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99958_ok,t99959_ok,t99960_ok,t99961_ok,t99962_ok]
  decide +kernel
def t62027 : CertTree := (.branch false t99953 [(2,t99954),(5,t99955),(6,t99956),(8,t99957)])
theorem t62027_ok : checkTreeNode 12 85 10 [1,4,0,9,3,0,0,7,0,6,2] [] [] t62027 = true := by
  dsimp only [t62027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99953_ok,t99954_ok,t99955_ok,t99956_ok,t99957_ok]
  decide +kernel
def t62026 : CertTree := (.branch false t99948 [(3,t99949),(5,t99950),(6,t99951),(8,t99952)])
theorem t62026_ok : checkTreeNode 12 85 10 [1,4,9,0,3,0,0,7,0,6,2] [] [] t62026 = true := by
  dsimp only [t62026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99948_ok,t99949_ok,t99950_ok,t99951_ok,t99952_ok]
  decide +kernel
def t62025 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t62025_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,0,7,0,6,2] [9] [] t62025 = true := by
  decide +kernel
def t33429 : CertTree := (.branch false t62742 [(2,t62743),(3,t62744),(5,t62745),(7,t62746),(8,t62747)])
theorem t33429_ok : checkTreeNode 12 85 9 [1,7,0,0,3,0,5,0,0,4,2] [] [] t33429 = true := by
  dsimp only [t33429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62742_ok,t62743_ok,t62744_ok,t62745_ok,t62746_ok,t62747_ok]
  decide +kernel
def t32945 : CertTree := (.branch false t62031 [(2,t62032),(3,t62033),(5,t62034),(6,t62035),(7,t62036)])
theorem t32945_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,0,7,6,2] [] [] t32945 = true := by
  dsimp only [t32945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62031_ok,t62032_ok,t62033_ok,t62034_ok,t62035_ok,t62036_ok]
  decide +kernel
def t32944 : CertTree := (.branch false t62025 [(2,t62026),(3,t62027),(5,t62028),(6,t62029),(8,t62030)])
theorem t32944_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,7,0,6,2] [] [] t32944 = true := by
  dsimp only [t32944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62025_ok,t62026_ok,t62027_ok,t62028_ok,t62029_ok,t62030_ok]
  decide +kernel
def t16817 : CertTree := (.advance 0 2 t33429)
theorem t16817_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,5,0,0,4,2] [] [] t16817 = true := by
  dsimp only [t16817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33429_ok]
  decide +kernel
def t16816 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t16816_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,0,0,4,2] [7] [] t16816 = true := by
  decide +kernel
def t16486 : CertTree := (.advance 9 11 t32945)
theorem t16486_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,0,7,6,2] [] [] t16486 = true := by
  dsimp only [t16486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32945_ok]
  decide +kernel
def t16485 : CertTree := (.advance 9 11 t32944)
theorem t16485_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,7,0,6,2] [] [] t16485 = true := by
  dsimp only [t16485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32944_ok]
  decide +kernel
end Pure12L85
