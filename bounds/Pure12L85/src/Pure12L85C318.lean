import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211176 : CertTree := (.conflictDup 2 4 7 9)
theorem t211176_ok : checkTreeNode 12 85 19 [1,9,5,18,4,3,13,12,11,6,2] [] [] t211176 = true := by
  decide +kernel
def t211175 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211175_ok : checkTreeNode 12 85 19 [1,9,5,0,4,3,13,12,11,6,2] [18] [] t211175 = true := by
  decide +kernel
def t211038 : CertTree := (.branch false t211175 [(3,t211176)])
theorem t211038_ok : checkTreeNode 12 85 18 [1,9,5,0,4,3,13,12,11,6,2] [] [] t211038 = true := by
  dsimp only [t211038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211175_ok,t211176_ok]
  decide +kernel
def t210622 : CertTree := (.advance 8 10 t211038)
theorem t210622_ok : checkTreeNode 12 85 17 [1,9,5,0,4,3,13,12,11,6,2] [] [] t210622 = true := by
  dsimp only [t210622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211038_ok]
  decide +kernel
def t209437 : CertTree := (.advance 5 7 t210622)
theorem t209437_ok : checkTreeNode 12 85 16 [1,9,5,0,4,3,13,12,11,6,2] [] [] t209437 = true := by
  dsimp only [t209437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210622_ok]
  decide +kernel
def t209436 : CertTree := (.conflictDup 5 7 8 11)
theorem t209436_ok : checkTreeNode 12 85 16 [1,8,5,0,4,3,15,11,6,10,2] [] [] t209436 = true := by
  decide +kernel
def t209435 : CertTree := (.conflictDup 0 4 7 11)
theorem t209435_ok : checkTreeNode 12 85 16 [1,8,5,15,4,3,0,11,6,10,2] [] [] t209435 = true := by
  decide +kernel
def t209434 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209434_ok : checkTreeNode 12 85 16 [1,8,5,0,4,3,0,11,6,10,2] [15] [] t209434 = true := by
  decide +kernel
def t209433 : CertTree := (.conflictDup 6 8 8 10)
theorem t209433_ok : checkTreeNode 12 85 16 [1,8,5,0,4,3,15,6,11,10,2] [] [] t209433 = true := by
  decide +kernel
def t209432 : CertTree := (.conflictDup 0 4 7 11)
theorem t209432_ok : checkTreeNode 12 85 16 [1,8,5,15,4,3,0,6,11,10,2] [] [] t209432 = true := by
  decide +kernel
def t209431 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209431_ok : checkTreeNode 12 85 16 [1,8,5,0,4,3,0,6,11,10,2] [15] [] t209431 = true := by
  decide +kernel
def t205523 : CertTree := (.conflictDup 5 7 7 9)
theorem t205523_ok : checkTreeNode 12 85 15 [1,10,0,9,4,3,14,5,12,6,2] [] [] t205523 = true := by
  decide +kernel
def t205522 : CertTree := (.conflictDup 0 3 7 11)
theorem t205522_ok : checkTreeNode 12 85 15 [1,10,14,9,4,3,0,5,12,6,2] [] [] t205522 = true := by
  decide +kernel
def t205521 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205521_ok : checkTreeNode 12 85 15 [1,10,0,9,4,3,0,5,12,6,2] [14] [] t205521 = true := by
  decide +kernel
def t205520 : CertTree := (.advance 0 3 t209437)
theorem t205520_ok : checkTreeNode 12 85 15 [1,9,5,0,4,3,13,12,11,6,2] [] [] t205520 = true := by
  dsimp only [t205520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209437_ok]
  decide +kernel
def t205519 : CertTree := (.branch false t209434 [(3,t209435),(6,t209436)])
theorem t205519_ok : checkTreeNode 12 85 15 [1,8,5,0,4,3,0,11,6,10,2] [] [] t205519 = true := by
  dsimp only [t205519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209434_ok,t209435_ok,t209436_ok]
  decide +kernel
def t205518 : CertTree := (.branch false t209431 [(3,t209432),(6,t209433)])
theorem t205518_ok : checkTreeNode 12 85 15 [1,8,5,0,4,3,0,6,11,10,2] [] [] t205518 = true := by
  dsimp only [t205518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209431_ok,t209432_ok,t209433_ok]
  decide +kernel
def t195248 : CertTree := (.branch false t205521 [(2,t205522),(6,t205523)])
theorem t195248_ok : checkTreeNode 12 85 14 [1,10,0,9,4,3,0,5,12,6,2] [] [] t195248 = true := by
  dsimp only [t195248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205521_ok,t205522_ok,t205523_ok]
  decide +kernel
def t195247 : CertTree := (.conflictDup 1 3 8 11)
theorem t195247_ok : checkTreeNode 12 85 14 [1,9,12,11,4,3,0,5,13,6,2] [] [] t195247 = true := by
  decide +kernel
def t195246 : CertTree := (.conflictDup 3 6 6 8)
theorem t195246_ok : checkTreeNode 12 85 14 [1,9,12,11,4,3,13,5,0,6,2] [] [] t195246 = true := by
  decide +kernel
def t195245 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195245_ok : checkTreeNode 12 85 14 [1,9,12,11,4,3,0,5,0,6,2] [13] [] t195245 = true := by
  decide +kernel
def t195244 : CertTree := (.conflictDup 0 3 8 11)
theorem t195244_ok : checkTreeNode 12 85 14 [1,9,11,12,4,3,0,5,13,6,2] [] [] t195244 = true := by
  decide +kernel
def t195243 : CertTree := (.conflictDup 0 3 5 8)
theorem t195243_ok : checkTreeNode 12 85 14 [1,9,11,12,4,3,13,5,0,6,2] [] [] t195243 = true := by
  decide +kernel
def t195242 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195242_ok : checkTreeNode 12 85 14 [1,9,11,12,4,3,0,5,0,6,2] [13] [] t195242 = true := by
  decide +kernel
def t195241 : CertTree := (.conflictDup 5 8 8 10)
theorem t195241_ok : checkTreeNode 12 85 14 [1,8,6,0,4,3,13,5,11,10,2] [] [] t195241 = true := by
  decide +kernel
def t195240 : CertTree := (.conflictDup 2 5 8 11)
theorem t195240_ok : checkTreeNode 12 85 14 [1,8,6,13,4,3,0,5,11,10,2] [] [] t195240 = true := by
  decide +kernel
def t195239 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195239_ok : checkTreeNode 12 85 14 [1,8,6,0,4,3,0,5,11,10,2] [13] [] t195239 = true := by
  decide +kernel
def t195238 : CertTree := (.conflictDup 4 7 8 11)
theorem t195238_ok : checkTreeNode 12 85 14 [1,10,5,0,4,3,13,9,12,6,2] [] [] t195238 = true := by
  decide +kernel
def t195237 : CertTree := (.conflictDup 3 6 8 11)
theorem t195237_ok : checkTreeNode 12 85 14 [1,10,5,13,4,3,0,9,12,6,2] [] [] t195237 = true := by
  decide +kernel
def t195236 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195236_ok : checkTreeNode 12 85 14 [1,10,5,0,4,3,0,9,12,6,2] [13] [] t195236 = true := by
  decide +kernel
def t195235 : CertTree := (.advance 1 3 t205520)
theorem t195235_ok : checkTreeNode 12 85 14 [1,9,5,0,4,3,13,12,11,6,2] [] [] t195235 = true := by
  dsimp only [t195235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205520_ok]
  decide +kernel
def t195234 : CertTree := (.conflictDup 3 5 8 10)
theorem t195234_ok : checkTreeNode 12 85 14 [1,9,5,13,4,3,0,12,11,6,2] [] [] t195234 = true := by
  decide +kernel
def t195233 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195233_ok : checkTreeNode 12 85 14 [1,9,5,0,4,3,0,12,11,6,2] [13] [] t195233 = true := by
  decide +kernel
def t195232 : CertTree := (.conflictDup 4 7 8 11)
theorem t195232_ok : checkTreeNode 12 85 14 [1,9,5,0,4,3,13,11,12,6,2] [] [] t195232 = true := by
  decide +kernel
def t195231 : CertTree := (.conflictDup 3 6 8 11)
theorem t195231_ok : checkTreeNode 12 85 14 [1,9,5,13,4,3,0,11,12,6,2] [] [] t195231 = true := by
  decide +kernel
def t195230 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195230_ok : checkTreeNode 12 85 14 [1,9,5,0,4,3,0,11,12,6,2] [13] [] t195230 = true := by
  decide +kernel
def t195229 : CertTree := (.advance 0 3 t205519)
theorem t195229_ok : checkTreeNode 12 85 14 [1,8,5,0,4,3,0,11,6,10,2] [] [] t195229 = true := by
  dsimp only [t195229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205519_ok]
  decide +kernel
def t195228 : CertTree := (.advance 0 3 t205518)
theorem t195228_ok : checkTreeNode 12 85 14 [1,8,5,0,4,3,0,6,11,10,2] [] [] t195228 = true := by
  dsimp only [t195228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205518_ok]
  decide +kernel
def t174232 : CertTree := (.advance 3 5 t195248)
theorem t174232_ok : checkTreeNode 12 85 13 [1,10,0,9,4,3,0,5,12,6,2] [] [] t174232 = true := by
  dsimp only [t174232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195248_ok]
  decide +kernel
def t174231 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t174231_ok : checkTreeNode 12 85 13 [1,10,0,9,4,3,12,5,0,6,2] [] [] t174231 = true := by
  decide +kernel
def t174230 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t174230_ok : checkTreeNode 12 85 13 [1,10,12,9,4,3,0,5,0,6,2] [] [] t174230 = true := by
  decide +kernel
def t174229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174229_ok : checkTreeNode 12 85 13 [1,10,0,9,4,3,0,5,0,6,2] [12] [] t174229 = true := by
  decide +kernel
def t174228 : CertTree := (.conflictDup 0 3 8 11)
theorem t174228_ok : checkTreeNode 12 85 13 [1,10,9,0,4,3,0,5,12,6,2] [] [] t174228 = true := by
  decide +kernel
def t174227 : CertTree := (.conflictDup 0 3 5 8)
theorem t174227_ok : checkTreeNode 12 85 13 [1,10,9,0,4,3,12,5,0,6,2] [] [] t174227 = true := by
  decide +kernel
def t174226 : CertTree := (.conflictDup 1 3 3 6)
theorem t174226_ok : checkTreeNode 12 85 13 [1,10,9,12,4,3,0,5,0,6,2] [] [] t174226 = true := by
  decide +kernel
def t174225 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174225_ok : checkTreeNode 12 85 13 [1,10,9,0,4,3,0,5,0,6,2] [12] [] t174225 = true := by
  decide +kernel
def t174224 : CertTree := (.conflictDup 4 7 8 11)
theorem t174224_ok : checkTreeNode 12 85 13 [1,9,0,0,4,3,12,5,11,6,2] [] [] t174224 = true := by
  decide +kernel
def t174223 : CertTree := (.conflictDup 3 6 8 11)
theorem t174223_ok : checkTreeNode 12 85 13 [1,9,0,12,4,3,0,5,11,6,2] [] [] t174223 = true := by
  decide +kernel
def t174222 : CertTree := (.conflictDup 0 3 7 10)
theorem t174222_ok : checkTreeNode 12 85 13 [1,9,12,0,4,3,0,5,11,6,2] [] [] t174222 = true := by
  decide +kernel
def t174221 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t174221_ok : checkTreeNode 12 85 13 [1,9,0,0,4,3,0,5,11,6,2] [12] [] t174221 = true := by
  decide +kernel
def t174220 : CertTree := (.conflictDup 3 6 8 10)
theorem t174220_ok : checkTreeNode 12 85 13 [1,9,0,11,4,3,0,5,12,6,2] [] [] t174220 = true := by
  decide +kernel
def t174219 : CertTree := (.conflictDup 3 5 5 7)
theorem t174219_ok : checkTreeNode 12 85 13 [1,9,0,11,4,3,12,5,0,6,2] [] [] t174219 = true := by
  decide +kernel
def t174218 : CertTree := (.branch false t195245 [(6,t195246),(8,t195247)])
theorem t174218_ok : checkTreeNode 12 85 13 [1,9,12,11,4,3,0,5,0,6,2] [] [] t174218 = true := by
  dsimp only [t174218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195245_ok,t195246_ok,t195247_ok]
  decide +kernel
def t174217 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174217_ok : checkTreeNode 12 85 13 [1,9,0,11,4,3,0,5,0,6,2] [12] [] t174217 = true := by
  decide +kernel
def t174216 : CertTree := (.conflictDup 1 3 8 11)
theorem t174216_ok : checkTreeNode 12 85 13 [1,9,11,0,4,3,0,5,12,6,2] [] [] t174216 = true := by
  decide +kernel
def t174215 : CertTree := (.conflictDup 1 3 5 8)
theorem t174215_ok : checkTreeNode 12 85 13 [1,9,11,0,4,3,12,5,0,6,2] [] [] t174215 = true := by
  decide +kernel
def t174214 : CertTree := (.branch false t195242 [(6,t195243),(8,t195244)])
theorem t174214_ok : checkTreeNode 12 85 13 [1,9,11,12,4,3,0,5,0,6,2] [] [] t174214 = true := by
  dsimp only [t174214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195242_ok,t195243_ok,t195244_ok]
  decide +kernel
def t174213 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174213_ok : checkTreeNode 12 85 13 [1,9,11,0,4,3,0,5,0,6,2] [12] [] t174213 = true := by
  decide +kernel
def t174212 : CertTree := (.branch false t195239 [(3,t195240),(6,t195241)])
theorem t174212_ok : checkTreeNode 12 85 13 [1,8,6,0,4,3,0,5,11,10,2] [] [] t174212 = true := by
  dsimp only [t174212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195239_ok,t195240_ok,t195241_ok]
  decide +kernel
def t174211 : CertTree := (.branch false t195236 [(3,t195237),(6,t195238)])
theorem t174211_ok : checkTreeNode 12 85 13 [1,10,5,0,4,3,0,9,12,6,2] [] [] t174211 = true := by
  dsimp only [t174211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195236_ok,t195237_ok,t195238_ok]
  decide +kernel
def t174210 : CertTree := (.conflictDup 1 3 5 7)
theorem t174210_ok : checkTreeNode 12 85 13 [1,10,5,0,4,3,12,9,0,6,2] [] [] t174210 = true := by
  decide +kernel
def t174209 : CertTree := (.conflictDup 0 3 3 5)
theorem t174209_ok : checkTreeNode 12 85 13 [1,10,5,12,4,3,0,9,0,6,2] [] [] t174209 = true := by
  decide +kernel
def t174208 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174208_ok : checkTreeNode 12 85 13 [1,10,5,0,4,3,0,9,0,6,2] [12] [] t174208 = true := by
  decide +kernel
def t174207 : CertTree := (.branch false t195233 [(3,t195234),(6,t195235)])
theorem t174207_ok : checkTreeNode 12 85 13 [1,9,5,0,4,3,0,12,11,6,2] [] [] t174207 = true := by
  dsimp only [t174207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195233_ok,t195234_ok,t195235_ok]
  decide +kernel
def t174206 : CertTree := (.conflictDup 4 7 8 11)
theorem t174206_ok : checkTreeNode 12 85 13 [1,9,5,0,4,3,12,0,11,6,2] [] [] t174206 = true := by
  decide +kernel
def t174205 : CertTree := (.conflictDup 3 6 8 11)
theorem t174205_ok : checkTreeNode 12 85 13 [1,9,5,12,4,3,0,0,11,6,2] [] [] t174205 = true := by
  decide +kernel
def t174204 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t174204_ok : checkTreeNode 12 85 13 [1,9,5,0,4,3,0,0,11,6,2] [12] [] t174204 = true := by
  decide +kernel
def t174203 : CertTree := (.branch false t195230 [(3,t195231),(6,t195232)])
theorem t174203_ok : checkTreeNode 12 85 13 [1,9,5,0,4,3,0,11,12,6,2] [] [] t174203 = true := by
  dsimp only [t174203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195230_ok,t195231_ok,t195232_ok]
  decide +kernel
def t174202 : CertTree := (.conflictDup 0 3 5 7)
theorem t174202_ok : checkTreeNode 12 85 13 [1,9,5,0,4,3,12,11,0,6,2] [] [] t174202 = true := by
  decide +kernel
def t174201 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174201_ok : checkTreeNode 12 85 13 [1,9,5,12,4,3,0,11,0,6,2] [] [] t174201 = true := by
  decide +kernel
def t174200 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174200_ok : checkTreeNode 12 85 13 [1,9,5,0,4,3,0,11,0,6,2] [12] [] t174200 = true := by
  decide +kernel
def t174199 : CertTree := (.advance 1 3 t195229)
theorem t174199_ok : checkTreeNode 12 85 13 [1,8,5,0,4,3,0,11,6,10,2] [] [] t174199 = true := by
  dsimp only [t174199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195229_ok]
  decide +kernel
def t174198 : CertTree := (.advance 1 3 t195228)
theorem t174198_ok : checkTreeNode 12 85 13 [1,8,5,0,4,3,0,6,11,10,2] [] [] t174198 = true := by
  dsimp only [t174198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195228_ok]
  decide +kernel
def t140278 : CertTree := (.branch false t174229 [(2,t174230),(6,t174231),(8,t174232)])
theorem t140278_ok : checkTreeNode 12 85 12 [1,10,0,9,4,3,0,5,0,6,2] [] [] t140278 = true := by
  dsimp only [t140278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174229_ok,t174230_ok,t174231_ok,t174232_ok]
  decide +kernel
def t140277 : CertTree := (.branch false t174225 [(3,t174226),(6,t174227),(8,t174228)])
theorem t140277_ok : checkTreeNode 12 85 12 [1,10,9,0,4,3,0,5,0,6,2] [] [] t140277 = true := by
  dsimp only [t140277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174225_ok,t174226_ok,t174227_ok,t174228_ok]
  decide +kernel
def t140276 : CertTree := (.branch false t174221 [(2,t174222),(3,t174223),(6,t174224)])
theorem t140276_ok : checkTreeNode 12 85 12 [1,9,0,0,4,3,0,5,11,6,2] [] [] t140276 = true := by
  dsimp only [t140276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174221_ok,t174222_ok,t174223_ok,t174224_ok]
  decide +kernel
def t140275 : CertTree := (.dual 9999 [(526,p 0x5cb4a05a4e2d261492913c618830c2),(527,p 0xb94940d24318818c2)] [])
theorem t140275_ok : checkTreeNode 12 85 12 [1,9,0,0,4,3,11,5,0,6,2] [] [] t140275 = true := by
  decide +kernel
def t140274 : CertTree := (.branch false t174217 [(2,t174218),(6,t174219),(8,t174220)])
theorem t140274_ok : checkTreeNode 12 85 12 [1,9,0,11,4,3,0,5,0,6,2] [] [] t140274 = true := by
  dsimp only [t140274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174217_ok,t174218_ok,t174219_ok,t174220_ok]
  decide +kernel
def t140273 : CertTree := (.branch false t174213 [(3,t174214),(6,t174215),(8,t174216)])
theorem t140273_ok : checkTreeNode 12 85 12 [1,9,11,0,4,3,0,5,0,6,2] [] [] t140273 = true := by
  dsimp only [t140273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174213_ok,t174214_ok,t174215_ok,t174216_ok]
  decide +kernel
def t140272 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t140272_ok : checkTreeNode 12 85 12 [1,9,0,0,4,3,0,5,0,6,2] [11] [] t140272 = true := by
  decide +kernel
def t140271 : CertTree := (.advance 9 11 t174212)
theorem t140271_ok : checkTreeNode 12 85 12 [1,8,6,0,4,3,0,5,11,10,2] [] [] t140271 = true := by
  dsimp only [t140271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174212_ok]
  decide +kernel
def t140270 : CertTree := (.conflictDup 1 3 5 7)
theorem t140270_ok : checkTreeNode 12 85 12 [1,8,6,0,4,3,11,5,0,10,2] [] [] t140270 = true := by
  decide +kernel
def t140269 : CertTree := (.conflictDup 0 3 3 5)
theorem t140269_ok : checkTreeNode 12 85 12 [1,8,6,11,4,3,0,5,0,10,2] [] [] t140269 = true := by
  decide +kernel
def t140268 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t140268_ok : checkTreeNode 12 85 12 [1,8,6,0,4,3,0,5,0,10,2] [11] [] t140268 = true := by
  decide +kernel
def t140267 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t140267_ok : checkTreeNode 12 85 12 [1,0,5,0,4,3,11,10,9,6,2] [] [] t140267 = true := by
  decide +kernel
def t140266 : CertTree := (.conflictDup 3 5 8 10)
theorem t140266_ok : checkTreeNode 12 85 12 [1,0,5,11,4,3,0,10,9,6,2] [] [] t140266 = true := by
  decide +kernel
def t140265 : CertTree := (.conflictDup 0 3 8 11)
theorem t140265_ok : checkTreeNode 12 85 12 [1,11,5,0,4,3,0,10,9,6,2] [] [] t140265 = true := by
  decide +kernel
def t140264 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t140264_ok : checkTreeNode 12 85 12 [1,0,5,0,4,3,0,10,9,6,2] [11] [] t140264 = true := by
  decide +kernel
def t140263 : CertTree := (.conflictDup 4 7 8 11)
theorem t140263_ok : checkTreeNode 12 85 12 [1,0,5,0,4,3,11,9,10,6,2] [] [] t140263 = true := by
  decide +kernel
def t140262 : CertTree := (.conflictDup 3 6 8 11)
theorem t140262_ok : checkTreeNode 12 85 12 [1,0,5,11,4,3,0,9,10,6,2] [] [] t140262 = true := by
  decide +kernel
def t140261 : CertTree := (.conflictDup 1 3 8 10)
theorem t140261_ok : checkTreeNode 12 85 12 [1,11,5,0,4,3,0,9,10,6,2] [] [] t140261 = true := by
  decide +kernel
def t140260 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t140260_ok : checkTreeNode 12 85 12 [1,0,5,0,4,3,0,9,10,6,2] [11] [] t140260 = true := by
  decide +kernel
def t140259 : CertTree := (.branch false t174208 [(3,t174209),(6,t174210),(8,t174211)])
theorem t140259_ok : checkTreeNode 12 85 12 [1,10,5,0,4,3,0,9,0,6,2] [] [] t140259 = true := by
  dsimp only [t140259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174208_ok,t174209_ok,t174210_ok,t174211_ok]
  decide +kernel
def t140258 : CertTree := (.branch false t174204 [(3,t174205),(6,t174206),(7,t174207)])
theorem t140258_ok : checkTreeNode 12 85 12 [1,9,5,0,4,3,0,0,11,6,2] [] [] t140258 = true := by
  dsimp only [t140258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174204_ok,t174205_ok,t174206_ok,t174207_ok]
  decide +kernel
def t140257 : CertTree := (.branch false t174200 [(3,t174201),(6,t174202),(8,t174203)])
theorem t140257_ok : checkTreeNode 12 85 12 [1,9,5,0,4,3,0,11,0,6,2] [] [] t140257 = true := by
  dsimp only [t140257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174200_ok,t174201_ok,t174202_ok,t174203_ok]
  decide +kernel
def t140256 : CertTree := (.conflictDup 1 3 5 7)
theorem t140256_ok : checkTreeNode 12 85 12 [1,9,5,0,4,3,11,0,0,6,2] [] [] t140256 = true := by
  decide +kernel
def t140255 : CertTree := (.conflictDup 0 3 3 5)
theorem t140255_ok : checkTreeNode 12 85 12 [1,9,5,11,4,3,0,0,0,6,2] [] [] t140255 = true := by
  decide +kernel
def t140254 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t140254_ok : checkTreeNode 12 85 12 [1,9,5,0,4,3,0,0,0,6,2] [11] [] t140254 = true := by
  decide +kernel
def t140253 : CertTree := (.conflictDup 5 7 8 10)
theorem t140253_ok : checkTreeNode 12 85 12 [1,0,5,0,4,3,11,9,6,8,2] [] [] t140253 = true := by
  decide +kernel
def t140252 : CertTree := (.conflictDup 2 4 8 11)
theorem t140252_ok : checkTreeNode 12 85 12 [1,0,5,11,4,3,0,9,6,8,2] [] [] t140252 = true := by
  decide +kernel
def t140251 : CertTree := (.conflictDup 1 3 8 11)
theorem t140251_ok : checkTreeNode 12 85 12 [1,11,5,0,4,3,0,9,6,8,2] [] [] t140251 = true := by
  decide +kernel
def t140250 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t140250_ok : checkTreeNode 12 85 12 [1,0,5,0,4,3,0,9,6,8,2] [11] [] t140250 = true := by
  decide +kernel
def t140249 : CertTree := (.advance 9 11 t174199)
theorem t140249_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,0,11,6,10,2] [] [] t140249 = true := by
  dsimp only [t140249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174199_ok]
  decide +kernel
def t140248 : CertTree := (.conflictDup 4 7 8 11)
theorem t140248_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,11,0,6,10,2] [] [] t140248 = true := by
  decide +kernel
def t140247 : CertTree := (.conflictDup 3 6 8 11)
theorem t140247_ok : checkTreeNode 12 85 12 [1,8,5,11,4,3,0,0,6,10,2] [] [] t140247 = true := by
  decide +kernel
def t140246 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t140246_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,0,0,6,10,2] [11] [] t140246 = true := by
  decide +kernel
def t140245 : CertTree := (.conflictDup 1 3 9 11)
theorem t140245_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,0,10,6,11,2] [] [] t140245 = true := by
  decide +kernel
def t140244 : CertTree := (.conflictDup 0 3 5 7)
theorem t140244_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,11,10,6,0,2] [] [] t140244 = true := by
  decide +kernel
def t140243 : CertTree := (.conflictDup 2 4 7 9)
theorem t140243_ok : checkTreeNode 12 85 12 [1,8,5,11,4,3,0,10,6,0,2] [] [] t140243 = true := by
  decide +kernel
def t140242 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140242_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,0,10,6,0,2] [11] [] t140242 = true := by
  decide +kernel
def t140241 : CertTree := (.advance 9 11 t174198)
theorem t140241_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,0,6,11,10,2] [] [] t140241 = true := by
  dsimp only [t140241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174198_ok]
  decide +kernel
def t140240 : CertTree := (.conflictDup 0 3 5 7)
theorem t140240_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,11,6,0,10,2] [] [] t140240 = true := by
  decide +kernel
def t140239 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t140239_ok : checkTreeNode 12 85 12 [1,8,5,11,4,3,0,6,0,10,2] [] [] t140239 = true := by
  decide +kernel
def t140238 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t140238_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,0,6,0,10,2] [11] [] t140238 = true := by
  decide +kernel
def t140237 : CertTree := (.conflictDup 1 3 9 11)
theorem t140237_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,0,6,10,11,2] [] [] t140237 = true := by
  decide +kernel
def t140236 : CertTree := (.conflictDup 0 3 5 7)
theorem t140236_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,11,6,10,0,2] [] [] t140236 = true := by
  decide +kernel
def t140235 : CertTree := (.conflictDup 2 4 7 9)
theorem t140235_ok : checkTreeNode 12 85 12 [1,8,5,11,4,3,0,6,10,0,2] [] [] t140235 = true := by
  decide +kernel
def t140234 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140234_ok : checkTreeNode 12 85 12 [1,8,5,0,4,3,0,6,10,0,2] [11] [] t140234 = true := by
  decide +kernel
def t101413 : CertTree := (.conflictDup 3 6 8 10)
theorem t101413_ok : checkTreeNode 12 85 11 [1,0,0,9,4,3,0,5,10,6,2] [] [] t101413 = true := by
  decide +kernel
def t101412 : CertTree := (.conflictDup 3 5 5 7)
theorem t101412_ok : checkTreeNode 12 85 11 [1,0,0,9,4,3,10,5,0,6,2] [] [] t101412 = true := by
  decide +kernel
def t101411 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101411_ok : checkTreeNode 12 85 11 [1,0,10,9,4,3,0,5,0,6,2] [] [] t101411 = true := by
  decide +kernel
def t101410 : CertTree := (.advance 0 2 t140278)
theorem t101410_ok : checkTreeNode 12 85 11 [1,10,0,9,4,3,0,5,0,6,2] [] [] t101410 = true := by
  dsimp only [t101410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140278_ok]
  decide +kernel
def t101409 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t101409_ok : checkTreeNode 12 85 11 [1,0,0,9,4,3,0,5,0,6,2] [10] [] t101409 = true := by
  decide +kernel
def t101408 : CertTree := (.dual 10001 [(588,p 0x1320e610728d18830e1882),(588,p 0x1120e60e728d18830e1882),(589,p 0x1120e60e728d14830e1882)] [])
theorem t101408_ok : checkTreeNode 12 85 11 [1,0,9,0,4,3,0,5,10,6,2] [] [] t101408 = true := by
  decide +kernel
def t101407 : CertTree := (.dual 10004 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x172d2812938d18830e1882)] [])
theorem t101407_ok : checkTreeNode 12 85 11 [1,0,9,0,4,3,10,5,0,6,2] [] [] t101407 = true := by
  decide +kernel
def t101406 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101406_ok : checkTreeNode 12 85 11 [1,0,9,10,4,3,0,5,0,6,2] [] [] t101406 = true := by
  decide +kernel
def t101405 : CertTree := (.advance 0 2 t140277)
theorem t101405_ok : checkTreeNode 12 85 11 [1,10,9,0,4,3,0,5,0,6,2] [] [] t101405 = true := by
  dsimp only [t101405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140277_ok]
  decide +kernel
def t101404 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101404_ok : checkTreeNode 12 85 11 [1,0,9,0,4,3,0,5,0,6,2] [10] [] t101404 = true := by
  decide +kernel
def t101403 : CertTree := (.branch false t140272 [(2,t140273),(3,t140274),(6,t140275),(8,t140276)])
theorem t101403_ok : checkTreeNode 12 85 11 [1,9,0,0,4,3,0,5,0,6,2] [] [] t101403 = true := by
  dsimp only [t101403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140272_ok,t140273_ok,t140274_ok,t140275_ok,t140276_ok]
  decide +kernel
def t101402 : CertTree := (.dual 10003 [(1429,p 0x1320e610728d2c318818c2),(2857,p 0x1218c6)] [])
theorem t101402_ok : checkTreeNode 12 85 11 [1,8,0,0,4,3,0,5,6,10,2] [] [] t101402 = true := by
  decide +kernel
def t101401 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t101401_ok : checkTreeNode 12 85 11 [1,8,0,0,4,3,10,5,6,0,2] [] [] t101401 = true := by
  decide +kernel
def t101400 : CertTree := (.dual 10001 [(405,p 0xb96a48b520b92730939441c834618830c2),(406,p 0xb96a48b520992730839439c834518828c2),(1081,p 0xb96a48739c18c6)] [])
theorem t101400_ok : checkTreeNode 12 85 11 [1,8,0,10,4,3,0,5,6,0,2] [] [] t101400 = true := by
  decide +kernel
def t101399 : CertTree := (.dual 10000 [(556,p 0xb96a48b520992730939468c41852082902),(555,p 0xb96a48b520992730939468c41842082102),(3333,p 0x5294)] [])
theorem t101399_ok : checkTreeNode 12 85 11 [1,8,10,0,4,3,0,5,6,0,2] [] [] t101399 = true := by
  decide +kernel
def t101398 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t101398_ok : checkTreeNode 12 85 11 [1,8,0,0,4,3,0,5,6,0,2] [10] [] t101398 = true := by
  decide +kernel
def t101397 : CertTree := (.branch false t140268 [(3,t140269),(6,t140270),(8,t140271)])
theorem t101397_ok : checkTreeNode 12 85 11 [1,8,6,0,4,3,0,5,0,10,2] [] [] t101397 = true := by
  dsimp only [t101397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140268_ok,t140269_ok,t140270_ok,t140271_ok]
  decide +kernel
def t101396 : CertTree := (.conflictDup 0 3 7 9)
theorem t101396_ok : checkTreeNode 12 85 11 [1,8,6,0,4,3,0,5,10,0,2] [] [] t101396 = true := by
  decide +kernel
def t101395 : CertTree := (.conflictDup 0 3 6 8)
theorem t101395_ok : checkTreeNode 12 85 11 [1,8,6,0,4,3,10,5,0,0,2] [] [] t101395 = true := by
  decide +kernel
def t101394 : CertTree := (.conflictDup 1 3 3 5)
theorem t101394_ok : checkTreeNode 12 85 11 [1,8,6,10,4,3,0,5,0,0,2] [] [] t101394 = true := by
  decide +kernel
def t101393 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t101393_ok : checkTreeNode 12 85 11 [1,8,6,0,4,3,0,5,0,0,2] [10] [] t101393 = true := by
  decide +kernel
def t101392 : CertTree := (.branch false t140264 [(1,t140265),(3,t140266),(6,t140267)])
theorem t101392_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,0,10,9,6,2] [] [] t101392 = true := by
  dsimp only [t101392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140264_ok,t140265_ok,t140266_ok,t140267_ok]
  decide +kernel
def t101391 : CertTree := (.conflictDup 4 7 8 11)
theorem t101391_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,10,0,9,6,2] [] [] t101391 = true := by
  decide +kernel
def t101390 : CertTree := (.conflictDup 3 6 8 11)
theorem t101390_ok : checkTreeNode 12 85 11 [1,0,5,10,4,3,0,0,9,6,2] [] [] t101390 = true := by
  decide +kernel
def t101389 : CertTree := (.conflictDup 1 3 8 10)
theorem t101389_ok : checkTreeNode 12 85 11 [1,10,5,0,4,3,0,0,9,6,2] [] [] t101389 = true := by
  decide +kernel
def t101388 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t101388_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,0,0,9,6,2] [10] [] t101388 = true := by
  decide +kernel
def t101387 : CertTree := (.branch false t140260 [(1,t140261),(3,t140262),(6,t140263)])
theorem t101387_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,0,9,10,6,2] [] [] t101387 = true := by
  dsimp only [t101387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140260_ok,t140261_ok,t140262_ok,t140263_ok]
  decide +kernel
def t101386 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t101386_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,10,9,0,6,2] [] [] t101386 = true := by
  decide +kernel
def t101385 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t101385_ok : checkTreeNode 12 85 11 [1,0,5,10,4,3,0,9,0,6,2] [] [] t101385 = true := by
  decide +kernel
def t101384 : CertTree := (.advance 0 2 t140259)
theorem t101384_ok : checkTreeNode 12 85 11 [1,10,5,0,4,3,0,9,0,6,2] [] [] t101384 = true := by
  dsimp only [t101384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140259_ok]
  decide +kernel
def t101383 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101383_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,0,9,0,6,2] [10] [] t101383 = true := by
  decide +kernel
def t101382 : CertTree := (.conflictDup 4 7 8 10)
theorem t101382_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,9,0,10,6,2] [] [] t101382 = true := by
  decide +kernel
def t101381 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t101381_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,9,10,0,6,2] [] [] t101381 = true := by
  decide +kernel
def t101380 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t101380_ok : checkTreeNode 12 85 11 [1,0,5,10,4,3,9,0,0,6,2] [] [] t101380 = true := by
  decide +kernel
def t101379 : CertTree := (.conflictDup 0 3 4 7)
theorem t101379_ok : checkTreeNode 12 85 11 [1,10,5,0,4,3,9,0,0,6,2] [] [] t101379 = true := by
  decide +kernel
def t101378 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t101378_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,9,0,0,6,2] [10] [] t101378 = true := by
  decide +kernel
def t101377 : CertTree := (.branch false t140254 [(3,t140255),(6,t140256),(7,t140257),(8,t140258)])
theorem t101377_ok : checkTreeNode 12 85 11 [1,9,5,0,4,3,0,0,0,6,2] [] [] t101377 = true := by
  dsimp only [t101377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140254_ok,t140255_ok,t140256_ok,t140257_ok,t140258_ok]
  decide +kernel
def t101376 : CertTree := (.branch false t140250 [(1,t140251),(3,t140252),(6,t140253)])
theorem t101376_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,0,9,6,8,2] [] [] t101376 = true := by
  dsimp only [t101376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140250_ok,t140251_ok,t140252_ok,t140253_ok]
  decide +kernel
def t101375 : CertTree := (.conflictDup 4 7 8 11)
theorem t101375_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,10,8,6,9,2] [] [] t101375 = true := by
  decide +kernel
def t101374 : CertTree := (.conflictDup 3 6 8 11)
theorem t101374_ok : checkTreeNode 12 85 11 [1,0,5,10,4,3,0,8,6,9,2] [] [] t101374 = true := by
  decide +kernel
def t101373 : CertTree := (.conflictDup 0 2 9 11)
theorem t101373_ok : checkTreeNode 12 85 11 [1,10,5,0,4,3,0,8,6,9,2] [] [] t101373 = true := by
  decide +kernel
def t101372 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101372_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,0,8,6,9,2] [10] [] t101372 = true := by
  decide +kernel
def t101371 : CertTree := (.branch false t140246 [(3,t140247),(6,t140248),(7,t140249)])
theorem t101371_ok : checkTreeNode 12 85 11 [1,8,5,0,4,3,0,0,6,10,2] [] [] t101371 = true := by
  dsimp only [t101371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140246_ok,t140247_ok,t140248_ok,t140249_ok]
  decide +kernel
def t101370 : CertTree := (.branch false t140242 [(3,t140243),(6,t140244),(9,t140245)])
theorem t101370_ok : checkTreeNode 12 85 11 [1,8,5,0,4,3,0,10,6,0,2] [] [] t101370 = true := by
  dsimp only [t101370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140242_ok,t140243_ok,t140244_ok,t140245_ok]
  decide +kernel
def t101369 : CertTree := (.conflictDup 1 3 5 7)
theorem t101369_ok : checkTreeNode 12 85 11 [1,8,5,0,4,3,10,0,6,0,2] [] [] t101369 = true := by
  decide +kernel
def t101368 : CertTree := (.conflictDup 0 3 3 5)
theorem t101368_ok : checkTreeNode 12 85 11 [1,8,5,10,4,3,0,0,6,0,2] [] [] t101368 = true := by
  decide +kernel
def t101367 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t101367_ok : checkTreeNode 12 85 11 [1,8,5,0,4,3,0,0,6,0,2] [10] [] t101367 = true := by
  decide +kernel
def t101366 : CertTree := (.conflictDup 5 8 8 11)
theorem t101366_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,10,6,8,9,2] [] [] t101366 = true := by
  decide +kernel
def t101365 : CertTree := (.conflictDup 2 5 8 11)
theorem t101365_ok : checkTreeNode 12 85 11 [1,0,5,10,4,3,0,6,8,9,2] [] [] t101365 = true := by
  decide +kernel
def t101364 : CertTree := (.conflictDup 0 2 9 11)
theorem t101364_ok : checkTreeNode 12 85 11 [1,10,5,0,4,3,0,6,8,9,2] [] [] t101364 = true := by
  decide +kernel
def t101363 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101363_ok : checkTreeNode 12 85 11 [1,0,5,0,4,3,0,6,8,9,2] [10] [] t101363 = true := by
  decide +kernel
def t101362 : CertTree := (.branch false t140238 [(3,t140239),(6,t140240),(8,t140241)])
theorem t101362_ok : checkTreeNode 12 85 11 [1,8,5,0,4,3,0,6,0,10,2] [] [] t101362 = true := by
  dsimp only [t101362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140238_ok,t140239_ok,t140240_ok,t140241_ok]
  decide +kernel
def t101361 : CertTree := (.branch false t140234 [(3,t140235),(6,t140236),(9,t140237)])
theorem t101361_ok : checkTreeNode 12 85 11 [1,8,5,0,4,3,0,6,10,0,2] [] [] t101361 = true := by
  dsimp only [t101361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140234_ok,t140235_ok,t140236_ok,t140237_ok]
  decide +kernel
def t101360 : CertTree := (.conflictDup 1 3 5 7)
theorem t101360_ok : checkTreeNode 12 85 11 [1,8,5,0,4,3,10,6,0,0,2] [] [] t101360 = true := by
  decide +kernel
def t101359 : CertTree := (.conflictDup 0 3 3 5)
theorem t101359_ok : checkTreeNode 12 85 11 [1,8,5,10,4,3,0,6,0,0,2] [] [] t101359 = true := by
  decide +kernel
def t101358 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t101358_ok : checkTreeNode 12 85 11 [1,8,5,0,4,3,0,6,0,0,2] [10] [] t101358 = true := by
  decide +kernel
def t63419 : CertTree := (.dual 5 [(1,p 0x2241cc1ce51a58e1882)] [])
theorem t63419_ok : checkTreeNode 12 85 10 [1,0,0,0,4,3,0,5,9,6,2] [] [] t63419 = true := by
  decide +kernel
def t63418 : CertTree := (.dual 9999 [(597,p 0xb96940b49c5a4c2d252289a3082),(149,p 0x2e5a5025271a38e1882),(1194,p 0x38a1082)] [])
theorem t63418_ok : checkTreeNode 12 85 10 [1,0,0,0,4,3,9,5,0,6,2] [] [] t63418 = true := by
  decide +kernel
def t63417 : CertTree := (.branch false t101409 [(1,t101410),(2,t101411),(6,t101412),(8,t101413)])
theorem t63417_ok : checkTreeNode 12 85 10 [1,0,0,9,4,3,0,5,0,6,2] [] [] t63417 = true := by
  dsimp only [t63417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101409_ok,t101410_ok,t101411_ok,t101412_ok,t101413_ok]
  decide +kernel
def t63416 : CertTree := (.branch false t101404 [(1,t101405),(3,t101406),(6,t101407),(8,t101408)])
theorem t63416_ok : checkTreeNode 12 85 10 [1,0,9,0,4,3,0,5,0,6,2] [] [] t63416 = true := by
  dsimp only [t63416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101404_ok,t101405_ok,t101406_ok,t101407_ok,t101408_ok]
  decide +kernel
def t63415 : CertTree := (.advance 0 2 t101403)
theorem t63415_ok : checkTreeNode 12 85 10 [1,9,0,0,4,3,0,5,0,6,2] [] [] t63415 = true := by
  dsimp only [t63415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101403_ok]
  decide +kernel
def t63414 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t63414_ok : checkTreeNode 12 85 10 [1,0,0,0,4,3,0,5,0,6,2] [9] [] t63414 = true := by
  decide +kernel
def t63413 : CertTree := (.branch false t101398 [(2,t101399),(3,t101400),(6,t101401),(9,t101402)])
theorem t63413_ok : checkTreeNode 12 85 10 [1,8,0,0,4,3,0,5,6,0,2] [] [] t63413 = true := by
  dsimp only [t63413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101398_ok,t101399_ok,t101400_ok,t101401_ok,t101402_ok]
  decide +kernel
def t63412 : CertTree := (.dual 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] [])
theorem t63412_ok : checkTreeNode 12 85 10 [1,0,6,0,4,3,0,5,9,8,2] [] [] t63412 = true := by
  decide +kernel
def t63411 : CertTree := (.dual 9999 [(597,p 0x5cb4a05a4e2d2616929120831a3082),(149,p 0x5cb4a04a4e18840e1882),(1194,p 0xa1082)] [])
theorem t63411_ok : checkTreeNode 12 85 10 [1,0,6,0,4,3,9,5,0,8,2] [] [] t63411 = true := by
  decide +kernel
def t63410 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t63410_ok : checkTreeNode 12 85 10 [1,0,6,9,4,3,0,5,0,8,2] [] [] t63410 = true := by
  decide +kernel
def t63409 : CertTree := (.conflictDup 0 2 9 11)
theorem t63409_ok : checkTreeNode 12 85 10 [1,9,6,0,4,3,0,5,0,8,2] [] [] t63409 = true := by
  decide +kernel
def t63408 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63408_ok : checkTreeNode 12 85 10 [1,0,6,0,4,3,0,5,0,8,2] [9] [] t63408 = true := by
  decide +kernel
def t63407 : CertTree := (.branch false t101393 [(3,t101394),(6,t101395),(8,t101396),(9,t101397)])
theorem t63407_ok : checkTreeNode 12 85 10 [1,8,6,0,4,3,0,5,0,0,2] [] [] t63407 = true := by
  dsimp only [t63407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101393_ok,t101394_ok,t101395_ok,t101396_ok,t101397_ok]
  decide +kernel
def t63406 : CertTree := (.branch false t101388 [(1,t101389),(3,t101390),(6,t101391),(7,t101392)])
theorem t63406_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,0,9,6,2] [] [] t63406 = true := by
  dsimp only [t63406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101388_ok,t101389_ok,t101390_ok,t101391_ok,t101392_ok]
  decide +kernel
def t63405 : CertTree := (.branch false t101383 [(1,t101384),(3,t101385),(6,t101386),(8,t101387)])
theorem t63405_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,9,0,6,2] [] [] t63405 = true := by
  dsimp only [t63405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101383_ok,t101384_ok,t101385_ok,t101386_ok,t101387_ok]
  decide +kernel
def t63404 : CertTree := (.branch false t101378 [(1,t101379),(3,t101380),(7,t101381),(8,t101382)])
theorem t63404_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,9,0,0,6,2] [] [] t63404 = true := by
  dsimp only [t63404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101378_ok,t101379_ok,t101380_ok,t101381_ok,t101382_ok]
  decide +kernel
def t63403 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t63403_ok : checkTreeNode 12 85 10 [1,0,5,9,4,3,0,0,0,6,2] [] [] t63403 = true := by
  decide +kernel
def t63402 : CertTree := (.advance 0 2 t101377)
theorem t63402_ok : checkTreeNode 12 85 10 [1,9,5,0,4,3,0,0,0,6,2] [] [] t63402 = true := by
  dsimp only [t63402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101377_ok]
  decide +kernel
def t63401 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t63401_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,0,0,6,2] [9] [] t63401 = true := by
  decide +kernel
def t63400 : CertTree := (.advance 9 11 t101376)
theorem t63400_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,9,6,8,2] [] [] t63400 = true := by
  dsimp only [t63400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101376_ok]
  decide +kernel
def t63399 : CertTree := (.conflictDup 4 7 8 11)
theorem t63399_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,9,0,6,8,2] [] [] t63399 = true := by
  decide +kernel
def t63398 : CertTree := (.conflictDup 3 6 8 11)
theorem t63398_ok : checkTreeNode 12 85 10 [1,0,5,9,4,3,0,0,6,8,2] [] [] t63398 = true := by
  decide +kernel
def t63397 : CertTree := (.conflictDup 0 2 9 11)
theorem t63397_ok : checkTreeNode 12 85 10 [1,9,5,0,4,3,0,0,6,8,2] [] [] t63397 = true := by
  decide +kernel
def t63396 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t63396_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,0,6,8,2] [9] [] t63396 = true := by
  decide +kernel
def t63395 : CertTree := (.branch false t101372 [(1,t101373),(3,t101374),(6,t101375)])
theorem t63395_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,8,6,9,2] [] [] t63395 = true := by
  dsimp only [t63395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101372_ok,t101373_ok,t101374_ok,t101375_ok]
  decide +kernel
def t63394 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t63394_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,9,8,6,0,2] [] [] t63394 = true := by
  decide +kernel
def t63393 : CertTree := (.conflictDup 2 4 7 9)
theorem t63393_ok : checkTreeNode 12 85 10 [1,0,5,9,4,3,0,8,6,0,2] [] [] t63393 = true := by
  decide +kernel
def t63392 : CertTree := (.conflictDup 1 3 7 9)
theorem t63392_ok : checkTreeNode 12 85 10 [1,9,5,0,4,3,0,8,6,0,2] [] [] t63392 = true := by
  decide +kernel
def t63391 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t63391_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,8,6,0,2] [9] [] t63391 = true := by
  decide +kernel
def t63390 : CertTree := (.branch false t101367 [(3,t101368),(6,t101369),(7,t101370),(9,t101371)])
theorem t63390_ok : checkTreeNode 12 85 10 [1,8,5,0,4,3,0,0,6,0,2] [] [] t63390 = true := by
  dsimp only [t63390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101367_ok,t101368_ok,t101369_ok,t101370_ok,t101371_ok]
  decide +kernel
def t63389 : CertTree := (.dual 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] [])
theorem t63389_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,6,9,8,2] [] [] t63389 = true := by
  decide +kernel
def t63388 : CertTree := (.dual 9999 [(597,p 0x5cb4a05a4e2d2616929120831a3082),(149,p 0x5cb4a04a4e18840e1882),(1194,p 0xa1082)] [])
theorem t63388_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,9,6,0,8,2] [] [] t63388 = true := by
  decide +kernel
def t63387 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t63387_ok : checkTreeNode 12 85 10 [1,0,5,9,4,3,0,6,0,8,2] [] [] t63387 = true := by
  decide +kernel
def t63386 : CertTree := (.conflictDup 0 2 9 11)
theorem t63386_ok : checkTreeNode 12 85 10 [1,9,5,0,4,3,0,6,0,8,2] [] [] t63386 = true := by
  decide +kernel
def t63385 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63385_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,6,0,8,2] [9] [] t63385 = true := by
  decide +kernel
def t63384 : CertTree := (.branch false t101363 [(1,t101364),(3,t101365),(6,t101366)])
theorem t63384_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,6,8,9,2] [] [] t63384 = true := by
  dsimp only [t63384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101363_ok,t101364_ok,t101365_ok,t101366_ok]
  decide +kernel
def t63383 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t63383_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,9,6,8,0,2] [] [] t63383 = true := by
  decide +kernel
def t63382 : CertTree := (.conflictDup 2 4 7 9)
theorem t63382_ok : checkTreeNode 12 85 10 [1,0,5,9,4,3,0,6,8,0,2] [] [] t63382 = true := by
  decide +kernel
def t63381 : CertTree := (.conflictDup 1 3 7 9)
theorem t63381_ok : checkTreeNode 12 85 10 [1,9,5,0,4,3,0,6,8,0,2] [] [] t63381 = true := by
  decide +kernel
def t63380 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t63380_ok : checkTreeNode 12 85 10 [1,0,5,0,4,3,0,6,8,0,2] [9] [] t63380 = true := by
  decide +kernel
def t63379 : CertTree := (.branch false t101358 [(3,t101359),(6,t101360),(8,t101361),(9,t101362)])
theorem t63379_ok : checkTreeNode 12 85 10 [1,8,5,0,4,3,0,6,0,0,2] [] [] t63379 = true := by
  dsimp only [t63379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101358_ok,t101359_ok,t101360_ok,t101361_ok,t101362_ok]
  decide +kernel
def t33843 : CertTree := (.branch false t63414 [(1,t63415),(2,t63416),(3,t63417),(6,t63418),(8,t63419)])
theorem t33843_ok : checkTreeNode 12 85 9 [1,0,0,0,4,3,0,5,0,6,2] [] [] t33843 = true := by
  dsimp only [t33843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63414_ok,t63415_ok,t63416_ok,t63417_ok,t63418_ok,t63419_ok]
  decide +kernel
def t33842 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t33842_ok : checkTreeNode 12 85 9 [1,0,0,0,4,3,0,5,6,8,2] [] [] t33842 = true := by
  decide +kernel
def t33841 : CertTree := (.conflictDup 5 7 7 9)
theorem t33841_ok : checkTreeNode 12 85 9 [1,0,0,0,4,3,8,5,6,0,2] [] [] t33841 = true := by
  decide +kernel
def t33840 : CertTree := (.dual 125 [(7,p 0x172d4916a41728e612728839069a3082),(3,p 0x172d4916a41324e61072873906962882),(11,p 0x5cb52438a1082)] [])
theorem t33840_ok : checkTreeNode 12 85 9 [1,0,0,8,4,3,0,5,6,0,2] [] [] t33840 = true := by
  decide +kernel
def t33839 : CertTree := (.dual 16 [(1,p 0x172d4916a41324e612728d1883162882),(1,p 0x172d4916a41320e610728d18830e1882),(2,p 0x2d4a0a1082)] [])
theorem t33839_ok : checkTreeNode 12 85 9 [1,0,8,0,4,3,0,5,6,0,2] [] [] t33839 = true := by
  decide +kernel
def t33838 : CertTree := (.advance 0 2 t63413)
theorem t33838_ok : checkTreeNode 12 85 9 [1,8,0,0,4,3,0,5,6,0,2] [] [] t33838 = true := by
  dsimp only [t33838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63413_ok]
  decide +kernel
def t33837 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33837_ok : checkTreeNode 12 85 9 [1,0,0,0,4,3,0,5,6,0,2] [8] [] t33837 = true := by
  decide +kernel
def t33836 : CertTree := (.branch false t63408 [(1,t63409),(3,t63410),(6,t63411),(8,t63412)])
theorem t33836_ok : checkTreeNode 12 85 9 [1,0,6,0,4,3,0,5,0,8,2] [] [] t33836 = true := by
  dsimp only [t33836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63408_ok,t63409_ok,t63410_ok,t63411_ok,t63412_ok]
  decide +kernel
def t33835 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t33835_ok : checkTreeNode 12 85 9 [1,0,6,0,4,3,0,5,8,0,2] [] [] t33835 = true := by
  decide +kernel
def t33834 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492911c831a3082),(294,p 0x175cb4a0524e252612928f18831a3082),(588,p 0xbae4a5018840e1882),(883,p 0x1725290a1082),(882,p 0x5294)] [])
theorem t33834_ok : checkTreeNode 12 85 9 [1,0,6,0,4,3,8,5,0,0,2] [] [] t33834 = true := by
  decide +kernel
def t33833 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t33833_ok : checkTreeNode 12 85 9 [1,0,6,8,4,3,0,5,0,0,2] [] [] t33833 = true := by
  decide +kernel
def t33832 : CertTree := (.advance 0 2 t63407)
theorem t33832_ok : checkTreeNode 12 85 9 [1,8,6,0,4,3,0,5,0,0,2] [] [] t33832 = true := by
  dsimp only [t33832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63407_ok]
  decide +kernel
def t33831 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33831_ok : checkTreeNode 12 85 9 [1,0,6,0,4,3,0,5,0,0,2] [8] [] t33831 = true := by
  decide +kernel
def t33830 : CertTree := (.branch false t63401 [(1,t63402),(3,t63403),(6,t63404),(7,t63405),(8,t63406)])
theorem t33830_ok : checkTreeNode 12 85 9 [1,0,5,0,4,3,0,0,0,6,2] [] [] t33830 = true := by
  dsimp only [t33830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63401_ok,t63402_ok,t63403_ok,t63404_ok,t63405_ok,t63406_ok]
  decide +kernel
def t33829 : CertTree := (.branch false t63396 [(1,t63397),(3,t63398),(6,t63399),(7,t63400)])
theorem t33829_ok : checkTreeNode 12 85 9 [1,0,5,0,4,3,0,0,6,8,2] [] [] t33829 = true := by
  dsimp only [t33829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63396_ok,t63397_ok,t63398_ok,t63399_ok,t63400_ok]
  decide +kernel
def t33828 : CertTree := (.branch false t63391 [(1,t63392),(3,t63393),(6,t63394),(9,t63395)])
theorem t33828_ok : checkTreeNode 12 85 9 [1,0,5,0,4,3,0,8,6,0,2] [] [] t33828 = true := by
  dsimp only [t33828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63391_ok,t63392_ok,t63393_ok,t63394_ok,t63395_ok]
  decide +kernel
def t33827 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e2d0612828f1c831a3082),(1111,p 0x172d4922420e14840e1882)] [])
theorem t33827_ok : checkTreeNode 12 85 9 [1,0,5,0,4,3,8,0,6,0,2] [] [] t33827 = true := by
  decide +kernel
def t33826 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t33826_ok : checkTreeNode 12 85 9 [1,0,5,8,4,3,0,0,6,0,2] [] [] t33826 = true := by
  decide +kernel
def t33825 : CertTree := (.advance 0 2 t63390)
theorem t33825_ok : checkTreeNode 12 85 9 [1,8,5,0,4,3,0,0,6,0,2] [] [] t33825 = true := by
  dsimp only [t33825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63390_ok]
  decide +kernel
def t33824 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t33824_ok : checkTreeNode 12 85 9 [1,0,5,0,4,3,0,0,6,0,2] [8] [] t33824 = true := by
  decide +kernel
def t33823 : CertTree := (.branch false t63385 [(1,t63386),(3,t63387),(6,t63388),(8,t63389)])
theorem t33823_ok : checkTreeNode 12 85 9 [1,0,5,0,4,3,0,6,0,8,2] [] [] t33823 = true := by
  dsimp only [t33823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63385_ok,t63386_ok,t63387_ok,t63388_ok,t63389_ok]
  decide +kernel
def t33822 : CertTree := (.branch false t63380 [(1,t63381),(3,t63382),(6,t63383),(9,t63384)])
theorem t33822_ok : checkTreeNode 12 85 9 [1,0,5,0,4,3,0,6,8,0,2] [] [] t33822 = true := by
  dsimp only [t33822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63380_ok,t63381_ok,t63382_ok,t63383_ok,t63384_ok]
  decide +kernel
def t33821 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492911c831a3082),(294,p 0x175cb4a0524e252612928f18831a3082),(588,p 0xbae4a5018840e1882),(883,p 0x1725290a1082),(882,p 0x5294)] [])
theorem t33821_ok : checkTreeNode 12 85 9 [1,0,5,0,4,3,8,6,0,0,2] [] [] t33821 = true := by
  decide +kernel
def t33820 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t33820_ok : checkTreeNode 12 85 9 [1,0,5,8,4,3,0,6,0,0,2] [] [] t33820 = true := by
  decide +kernel
def t33819 : CertTree := (.advance 0 2 t63379)
theorem t33819_ok : checkTreeNode 12 85 9 [1,8,5,0,4,3,0,6,0,0,2] [] [] t33819 = true := by
  dsimp only [t33819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63379_ok]
  decide +kernel
def t33818 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33818_ok : checkTreeNode 12 85 9 [1,0,5,0,4,3,0,6,0,0,2] [8] [] t33818 = true := by
  decide +kernel
def t17046 : CertTree := (.advance 9 11 t33843)
theorem t17046_ok : checkTreeNode 12 85 8 [1,0,0,0,4,3,0,5,0,6,2] [] [] t17046 = true := by
  dsimp only [t17046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33843_ok]
  decide +kernel
def t17045 : CertTree := (.branch false t33837 [(1,t33838),(2,t33839),(3,t33840),(6,t33841),(9,t33842)])
theorem t17045_ok : checkTreeNode 12 85 8 [1,0,0,0,4,3,0,5,6,0,2] [] [] t17045 = true := by
  dsimp only [t17045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33837_ok,t33838_ok,t33839_ok,t33840_ok,t33841_ok,t33842_ok]
  decide +kernel
def t17044 : CertTree := (.branch false t33831 [(1,t33832),(3,t33833),(6,t33834),(8,t33835),(9,t33836)])
theorem t17044_ok : checkTreeNode 12 85 8 [1,0,6,0,4,3,0,5,0,0,2] [] [] t17044 = true := by
  dsimp only [t17044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33831_ok,t33832_ok,t33833_ok,t33834_ok,t33835_ok,t33836_ok]
  decide +kernel
def t17043 : CertTree := (.advance 9 11 t33830)
theorem t17043_ok : checkTreeNode 12 85 8 [1,0,5,0,4,3,0,0,0,6,2] [] [] t17043 = true := by
  dsimp only [t17043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33830_ok]
  decide +kernel
def t17042 : CertTree := (.branch false t33824 [(1,t33825),(3,t33826),(6,t33827),(7,t33828),(9,t33829)])
theorem t17042_ok : checkTreeNode 12 85 8 [1,0,5,0,4,3,0,0,6,0,2] [] [] t17042 = true := by
  dsimp only [t17042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33824_ok,t33825_ok,t33826_ok,t33827_ok,t33828_ok,t33829_ok]
  decide +kernel
def t17041 : CertTree := (.branch false t33818 [(1,t33819),(3,t33820),(6,t33821),(8,t33822),(9,t33823)])
theorem t17041_ok : checkTreeNode 12 85 8 [1,0,5,0,4,3,0,6,0,0,2] [] [] t17041 = true := by
  dsimp only [t17041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33818_ok,t33819_ok,t33820_ok,t33821_ok,t33822_ok,t33823_ok]
  decide +kernel
def t7920 : CertTree := (.advance 4 6 t17046)
theorem t7920_ok : checkTreeNode 12 85 7 [1,0,0,0,4,3,0,5,0,6,2] [] [] t7920 = true := by
  dsimp only [t7920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17046_ok]
  decide +kernel
def t7919 : CertTree := (.advance 4 6 t17045)
theorem t7919_ok : checkTreeNode 12 85 7 [1,0,0,0,4,3,0,5,6,0,2] [] [] t7919 = true := by
  dsimp only [t7919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17045_ok]
  decide +kernel
def t7918 : CertTree := (.dual 10006 [(417,p 0x172d4916940b49c5a4c2d252679e3882),(1250,p 0x2e5a9225281638e1882)] [])
theorem t7918_ok : checkTreeNode 12 85 7 [1,0,0,0,4,3,6,5,0,0,2] [] [] t7918 = true := by
  decide +kernel
def t7917 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7917_ok : checkTreeNode 12 85 7 [1,0,0,6,4,3,0,5,0,0,2] [] [] t7917 = true := by
  decide +kernel
def t7916 : CertTree := (.advance 4 6 t17044)
theorem t7916_ok : checkTreeNode 12 85 7 [1,0,6,0,4,3,0,5,0,0,2] [] [] t7916 = true := by
  dsimp only [t7916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17044_ok]
  decide +kernel
def t7915 : CertTree := (.conflictDup 0 2 4 6)
theorem t7915_ok : checkTreeNode 12 85 7 [1,6,0,0,4,3,0,5,0,0,2] [] [] t7915 = true := by
  decide +kernel
def t7914 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t7914_ok : checkTreeNode 12 85 7 [1,0,0,0,4,3,0,5,0,0,2] [6] [] t7914 = true := by
  decide +kernel
def t7913 : CertTree := (.advance 4 6 t17043)
theorem t7913_ok : checkTreeNode 12 85 7 [1,0,5,0,4,3,0,0,0,6,2] [] [] t7913 = true := by
  dsimp only [t7913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17043_ok]
  decide +kernel
def t7912 : CertTree := (.advance 4 6 t17042)
theorem t7912_ok : checkTreeNode 12 85 7 [1,0,5,0,4,3,0,0,6,0,2] [] [] t7912 = true := by
  dsimp only [t7912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17042_ok]
  decide +kernel
def t7911 : CertTree := (.advance 4 6 t17041)
theorem t7911_ok : checkTreeNode 12 85 7 [1,0,5,0,4,3,0,6,0,0,2] [] [] t7911 = true := by
  dsimp only [t7911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17041_ok]
  decide +kernel
def t7910 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7910_ok : checkTreeNode 12 85 7 [1,0,5,0,4,3,6,0,0,0,2] [] [] t7910 = true := by
  decide +kernel
def t7909 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t7909_ok : checkTreeNode 12 85 7 [1,0,5,6,4,3,0,0,0,0,2] [] [] t7909 = true := by
  decide +kernel
def t7908 : CertTree := (.conflictDup 0 2 4 6)
theorem t7908_ok : checkTreeNode 12 85 7 [1,6,5,0,4,3,0,0,0,0,2] [] [] t7908 = true := by
  decide +kernel
def t7907 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t7907_ok : checkTreeNode 12 85 7 [1,0,5,0,4,3,0,0,0,0,2] [6] [] t7907 = true := by
  decide +kernel
def t3032 : CertTree := (.branch false t7914 [(1,t7915),(2,t7916),(3,t7917),(6,t7918),(8,t7919),(9,t7920)])
theorem t3032_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,0,5,0,0,2] [] [] t3032 = true := by
  dsimp only [t3032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7914_ok,t7915_ok,t7916_ok,t7917_ok,t7918_ok,t7919_ok,t7920_ok]
  decide +kernel
def t3031 : CertTree := (.dual 9998 [(185,p 0x5d75cb41c5a0c2d052e8a24082),(185,p 0x5d75cb41c5a0c2d052279e3882),(1297,p 0x175d121071638e1882)] [])
theorem t3031_ok : checkTreeNode 12 85 6 [1,0,0,0,4,3,5,0,0,0,2] [] [] t3031 = true := by
  decide +kernel
def t3030 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t3030_ok : checkTreeNode 12 85 6 [1,0,0,5,4,3,0,0,0,0,2] [] [] t3030 = true := by
  decide +kernel
def t3029 : CertTree := (.branch false t7907 [(1,t7908),(3,t7909),(6,t7910),(7,t7911),(8,t7912),(9,t7913)])
theorem t3029_ok : checkTreeNode 12 85 6 [1,0,5,0,4,3,0,0,0,0,2] [] [] t3029 = true := by
  dsimp only [t3029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7907_ok,t7908_ok,t7909_ok,t7910_ok,t7911_ok,t7912_ok,t7913_ok]
  decide +kernel
end Pure12L85
