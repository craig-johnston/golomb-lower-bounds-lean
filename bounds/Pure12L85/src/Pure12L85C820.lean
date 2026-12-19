import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209247 : CertTree := (.conflictDup 1 3 8 10)
theorem t209247_ok : checkTreeNode 12 85 16 [1,8,11,3,10,0,7,5,15,4,2] [] [] t209247 = true := by
  decide +kernel
def t209246 : CertTree := (.conflictDup 1 4 5 7)
theorem t209246_ok : checkTreeNode 12 85 16 [1,8,11,3,10,15,7,5,0,4,2] [] [] t209246 = true := by
  decide +kernel
def t209245 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209245_ok : checkTreeNode 12 85 16 [1,8,11,3,10,0,7,5,0,4,2] [15] [] t209245 = true := by
  decide +kernel
def t209244 : CertTree := (.conflictDup 1 4 8 11)
theorem t209244_ok : checkTreeNode 12 85 16 [1,8,10,3,11,0,7,5,15,4,2] [] [] t209244 = true := by
  decide +kernel
def t209243 : CertTree := (.conflictDup 0 4 5 7)
theorem t209243_ok : checkTreeNode 12 85 16 [1,8,10,3,11,15,7,5,0,4,2] [] [] t209243 = true := by
  decide +kernel
def t209242 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209242_ok : checkTreeNode 12 85 16 [1,8,10,3,11,0,7,5,0,4,2] [15] [] t209242 = true := by
  decide +kernel
def t205136 : CertTree := (.conflictDup 4 7 8 11)
theorem t205136_ok : checkTreeNode 12 85 15 [1,4,7,0,3,14,6,9,13,8,2] [] [] t205136 = true := by
  decide +kernel
def t205135 : CertTree := (.conflictDup 2 4 8 10)
theorem t205135_ok : checkTreeNode 12 85 15 [1,4,7,14,3,0,6,9,13,8,2] [] [] t205135 = true := by
  decide +kernel
def t205134 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205134_ok : checkTreeNode 12 85 15 [1,4,7,0,3,0,6,9,13,8,2] [14] [] t205134 = true := by
  decide +kernel
def t205133 : CertTree := (.conflictDup 4 7 8 10)
theorem t205133_ok : checkTreeNode 12 85 15 [1,4,7,0,3,13,6,9,14,8,2] [] [] t205133 = true := by
  decide +kernel
def t205132 : CertTree := (.conflictDup 1 5 5 8)
theorem t205132_ok : checkTreeNode 12 85 15 [1,4,7,14,3,13,6,9,0,8,2] [] [] t205132 = true := by
  decide +kernel
def t205131 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205131_ok : checkTreeNode 12 85 15 [1,4,7,0,3,13,6,9,0,8,2] [14] [] t205131 = true := by
  decide +kernel
def t205130 : CertTree := (.conflictDup 1 4 8 11)
theorem t205130_ok : checkTreeNode 12 85 15 [1,4,7,13,3,0,6,9,14,8,2] [] [] t205130 = true := by
  decide +kernel
def t205129 : CertTree := (.conflictDup 2 4 5 7)
theorem t205129_ok : checkTreeNode 12 85 15 [1,4,7,13,3,14,6,9,0,8,2] [] [] t205129 = true := by
  decide +kernel
def t205128 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205128_ok : checkTreeNode 12 85 15 [1,4,7,13,3,0,6,9,0,8,2] [14] [] t205128 = true := by
  decide +kernel
def t205114 : CertTree := (.conflictDup 1 4 8 11)
theorem t205114_ok : checkTreeNode 12 85 15 [1,9,8,3,13,0,7,5,14,4,2] [] [] t205114 = true := by
  decide +kernel
def t205113 : CertTree := (.conflictDup 0 4 5 7)
theorem t205113_ok : checkTreeNode 12 85 15 [1,9,8,3,13,14,7,5,0,4,2] [] [] t205113 = true := by
  decide +kernel
def t205112 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205112_ok : checkTreeNode 12 85 15 [1,9,8,3,13,0,7,5,0,4,2] [14] [] t205112 = true := by
  decide +kernel
def t205111 : CertTree := (.conflictDup 5 7 8 10)
theorem t205111_ok : checkTreeNode 12 85 15 [1,8,0,3,10,11,7,5,14,4,2] [] [] t205111 = true := by
  decide +kernel
def t205110 : CertTree := (.conflictDup 0 3 5 8)
theorem t205110_ok : checkTreeNode 12 85 15 [1,8,14,3,10,11,7,5,0,4,2] [] [] t205110 = true := by
  decide +kernel
def t205109 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205109_ok : checkTreeNode 12 85 15 [1,8,0,3,10,11,7,5,0,4,2] [14] [] t205109 = true := by
  decide +kernel
def t205108 : CertTree := (.branch false t209245 [(5,t209246),(8,t209247)])
theorem t205108_ok : checkTreeNode 12 85 15 [1,8,11,3,10,0,7,5,0,4,2] [] [] t205108 = true := by
  dsimp only [t205108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209245_ok,t209246_ok,t209247_ok]
  decide +kernel
def t205107 : CertTree := (.branch false t209242 [(5,t209243),(8,t209244)])
theorem t205107_ok : checkTreeNode 12 85 15 [1,8,10,3,11,0,7,5,0,4,2] [] [] t205107 = true := by
  dsimp only [t205107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209242_ok,t209243_ok,t209244_ok]
  decide +kernel
def t194344 : CertTree := (.conflictDup 5 7 8 11)
theorem t194344_ok : checkTreeNode 12 85 14 [1,4,0,7,3,13,6,12,8,9,2] [] [] t194344 = true := by
  decide +kernel
def t194343 : CertTree := (.conflictDup 1 3 8 10)
theorem t194343_ok : checkTreeNode 12 85 14 [1,4,13,7,3,0,6,12,8,9,2] [] [] t194343 = true := by
  decide +kernel
def t194342 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194342_ok : checkTreeNode 12 85 14 [1,4,0,7,3,0,6,12,8,9,2] [13] [] t194342 = true := by
  decide +kernel
def t194341 : CertTree := (.conflictDup 6 8 8 11)
theorem t194341_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,6,13,8,9,2] [] [] t194341 = true := by
  decide +kernel
def t194340 : CertTree := (.conflictDup 1 3 8 10)
theorem t194340_ok : checkTreeNode 12 85 14 [1,4,13,7,3,12,6,0,8,9,2] [] [] t194340 = true := by
  decide +kernel
def t194339 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194339_ok : checkTreeNode 12 85 14 [1,4,0,7,3,12,6,0,8,9,2] [13] [] t194339 = true := by
  decide +kernel
def t194338 : CertTree := (.conflictDup 6 8 8 11)
theorem t194338_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,6,13,9,8,2] [] [] t194338 = true := by
  decide +kernel
def t194337 : CertTree := (.conflictDup 5 7 8 11)
theorem t194337_ok : checkTreeNode 12 85 14 [1,4,7,0,3,13,6,0,9,8,2] [] [] t194337 = true := by
  decide +kernel
def t194336 : CertTree := (.dual 4 [(1,p 0x1321071e398a)] [])
theorem t194336_ok : checkTreeNode 12 85 14 [1,4,7,13,3,0,6,0,9,8,2] [] [] t194336 = true := by
  decide +kernel
def t194335 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t194335_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,6,0,9,8,2] [13] [] t194335 = true := by
  decide +kernel
def t194334 : CertTree := (.branch false t205134 [(3,t205135),(5,t205136)])
theorem t194334_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,6,9,13,8,2] [] [] t194334 = true := by
  dsimp only [t194334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205134_ok,t205135_ok,t205136_ok]
  decide +kernel
def t194333 : CertTree := (.branch false t205131 [(3,t205132),(8,t205133)])
theorem t194333_ok : checkTreeNode 12 85 14 [1,4,7,0,3,13,6,9,0,8,2] [] [] t194333 = true := by
  dsimp only [t194333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205131_ok,t205132_ok,t205133_ok]
  decide +kernel
def t194332 : CertTree := (.branch false t205128 [(5,t205129),(8,t205130)])
theorem t194332_ok : checkTreeNode 12 85 14 [1,4,7,13,3,0,6,9,0,8,2] [] [] t194332 = true := by
  dsimp only [t194332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205128_ok,t205129_ok,t205130_ok]
  decide +kernel
def t194331 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t194331_ok : checkTreeNode 12 85 14 [1,4,7,0,3,0,6,9,0,8,2] [13] [] t194331 = true := by
  decide +kernel
def t194239 : CertTree := (.conflictDup 1 3 8 10)
theorem t194239_ok : checkTreeNode 12 85 14 [1,9,8,3,0,0,7,5,13,4,2] [] [] t194239 = true := by
  decide +kernel
def t194238 : CertTree := (.conflictDup 1 4 5 7)
theorem t194238_ok : checkTreeNode 12 85 14 [1,9,8,3,0,13,7,5,0,4,2] [] [] t194238 = true := by
  decide +kernel
def t194237 : CertTree := (.branch false t205112 [(5,t205113),(8,t205114)])
theorem t194237_ok : checkTreeNode 12 85 14 [1,9,8,3,13,0,7,5,0,4,2] [] [] t194237 = true := by
  dsimp only [t194237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205112_ok,t205113_ok,t205114_ok]
  decide +kernel
def t194236 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t194236_ok : checkTreeNode 12 85 14 [1,9,8,3,0,0,7,5,0,4,2] [13] [] t194236 = true := by
  decide +kernel
def t194235 : CertTree := (.conflictDup 5 7 8 10)
theorem t194235_ok : checkTreeNode 12 85 14 [1,8,0,3,11,10,7,5,13,4,2] [] [] t194235 = true := by
  decide +kernel
def t194234 : CertTree := (.conflictDup 0 3 5 8)
theorem t194234_ok : checkTreeNode 12 85 14 [1,8,13,3,11,10,7,5,0,4,2] [] [] t194234 = true := by
  decide +kernel
def t194233 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194233_ok : checkTreeNode 12 85 14 [1,8,0,3,11,10,7,5,0,4,2] [13] [] t194233 = true := by
  decide +kernel
def t194232 : CertTree := (.branch false t205109 [(2,t205110),(8,t205111)])
theorem t194232_ok : checkTreeNode 12 85 14 [1,8,0,3,10,11,7,5,0,4,2] [] [] t194232 = true := by
  dsimp only [t194232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205109_ok,t205110_ok,t205111_ok]
  decide +kernel
def t194231 : CertTree := (.advance 2 4 t205108)
theorem t194231_ok : checkTreeNode 12 85 14 [1,8,11,3,10,0,7,5,0,4,2] [] [] t194231 = true := by
  dsimp only [t194231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205108_ok]
  decide +kernel
def t194230 : CertTree := (.advance 3 5 t205107)
theorem t194230_ok : checkTreeNode 12 85 14 [1,8,10,3,11,0,7,5,0,4,2] [] [] t194230 = true := by
  dsimp only [t194230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205107_ok]
  decide +kernel
def t194229 : CertTree := (.conflictDup 5 7 8 11)
theorem t194229_ok : checkTreeNode 12 85 14 [1,9,0,3,8,7,12,5,13,4,2] [] [] t194229 = true := by
  decide +kernel
def t194228 : CertTree := (.conflictDup 2 5 5 8)
theorem t194228_ok : checkTreeNode 12 85 14 [1,9,13,3,8,7,12,5,0,4,2] [] [] t194228 = true := by
  decide +kernel
def t194227 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194227_ok : checkTreeNode 12 85 14 [1,9,0,3,8,7,12,5,0,4,2] [13] [] t194227 = true := by
  decide +kernel
def t194226 : CertTree := (.conflictDup 4 6 8 11)
theorem t194226_ok : checkTreeNode 12 85 14 [1,8,0,3,7,12,11,5,13,4,2] [] [] t194226 = true := by
  decide +kernel
def t194225 : CertTree := (.conflictDup 2 4 6 8)
theorem t194225_ok : checkTreeNode 12 85 14 [1,8,13,3,7,12,11,5,0,4,2] [] [] t194225 = true := by
  decide +kernel
def t194224 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194224_ok : checkTreeNode 12 85 14 [1,8,0,3,7,12,11,5,0,4,2] [13] [] t194224 = true := by
  decide +kernel
def t194223 : CertTree := (.conflictDup 0 4 7 11)
theorem t194223_ok : checkTreeNode 12 85 14 [1,8,12,3,7,0,11,5,13,4,2] [] [] t194223 = true := by
  decide +kernel
def t194222 : CertTree := (.conflictDup 0 4 5 7)
theorem t194222_ok : checkTreeNode 12 85 14 [1,8,12,3,7,13,11,5,0,4,2] [] [] t194222 = true := by
  decide +kernel
def t194221 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194221_ok : checkTreeNode 12 85 14 [1,8,12,3,7,0,11,5,0,4,2] [13] [] t194221 = true := by
  decide +kernel
def t194220 : CertTree := (.conflictDup 6 8 8 10)
theorem t194220_ok : checkTreeNode 12 85 14 [1,8,0,3,7,11,12,5,13,4,2] [] [] t194220 = true := by
  decide +kernel
def t194219 : CertTree := (.conflictDup 2 5 5 7)
theorem t194219_ok : checkTreeNode 12 85 14 [1,8,13,3,7,11,12,5,0,4,2] [] [] t194219 = true := by
  decide +kernel
def t194218 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194218_ok : checkTreeNode 12 85 14 [1,8,0,3,7,11,12,5,0,4,2] [13] [] t194218 = true := by
  decide +kernel
def t172703 : CertTree := (.branch false t194342 [(2,t194343),(5,t194344)])
theorem t172703_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,6,12,8,9,2] [] [] t172703 = true := by
  dsimp only [t172703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194342_ok,t194343_ok,t194344_ok]
  decide +kernel
def t172702 : CertTree := (.branch false t194339 [(2,t194340),(7,t194341)])
theorem t172702_ok : checkTreeNode 12 85 13 [1,4,0,7,3,12,6,0,8,9,2] [] [] t172702 = true := by
  dsimp only [t172702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194339_ok,t194340_ok,t194341_ok]
  decide +kernel
def t172701 : CertTree := (.conflictDup 2 4 8 11)
theorem t172701_ok : checkTreeNode 12 85 13 [1,4,12,7,3,0,6,0,8,9,2] [] [] t172701 = true := by
  decide +kernel
def t172700 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172700_ok : checkTreeNode 12 85 13 [1,4,0,7,3,0,6,0,8,9,2] [12] [] t172700 = true := by
  decide +kernel
def t172699 : CertTree := (.branch false t194335 [(3,t194336),(5,t194337),(7,t194338)])
theorem t172699_ok : checkTreeNode 12 85 13 [1,4,7,0,3,0,6,0,9,8,2] [] [] t172699 = true := by
  dsimp only [t172699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194335_ok,t194336_ok,t194337_ok,t194338_ok]
  decide +kernel
def t172698 : CertTree := (.branch false t194331 [(3,t194332),(5,t194333),(8,t194334)])
theorem t172698_ok : checkTreeNode 12 85 13 [1,4,7,0,3,0,6,9,0,8,2] [] [] t172698 = true := by
  dsimp only [t172698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194331_ok,t194332_ok,t194333_ok,t194334_ok]
  decide +kernel
def t172594 : CertTree := (.branch false t194236 [(4,t194237),(5,t194238),(8,t194239)])
theorem t172594_ok : checkTreeNode 12 85 13 [1,9,8,3,0,0,7,5,0,4,2] [] [] t172594 = true := by
  dsimp only [t172594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194236_ok,t194237_ok,t194238_ok,t194239_ok]
  decide +kernel
def t172593 : CertTree := (.branch false t194233 [(2,t194234),(8,t194235)])
theorem t172593_ok : checkTreeNode 12 85 13 [1,8,0,3,11,10,7,5,0,4,2] [] [] t172593 = true := by
  dsimp only [t172593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194233_ok,t194234_ok,t194235_ok]
  decide +kernel
def t172592 : CertTree := (.advance 3 5 t194232)
theorem t172592_ok : checkTreeNode 12 85 13 [1,8,0,3,10,11,7,5,0,4,2] [] [] t172592 = true := by
  dsimp only [t172592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194232_ok]
  decide +kernel
def t172591 : CertTree := (.advance 3 5 t194231)
theorem t172591_ok : checkTreeNode 12 85 13 [1,8,11,3,10,0,7,5,0,4,2] [] [] t172591 = true := by
  dsimp only [t172591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194231_ok]
  decide +kernel
def t172590 : CertTree := (.advance 2 4 t194230)
theorem t172590_ok : checkTreeNode 12 85 13 [1,8,10,3,11,0,7,5,0,4,2] [] [] t172590 = true := by
  dsimp only [t172590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194230_ok]
  decide +kernel
def t172589 : CertTree := (.conflictDup 3 6 8 11)
theorem t172589_ok : checkTreeNode 12 85 13 [1,9,0,3,8,7,0,5,12,4,2] [] [] t172589 = true := by
  decide +kernel
def t172588 : CertTree := (.branch false t194227 [(2,t194228),(8,t194229)])
theorem t172588_ok : checkTreeNode 12 85 13 [1,9,0,3,8,7,12,5,0,4,2] [] [] t172588 = true := by
  dsimp only [t172588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194227_ok,t194228_ok,t194229_ok]
  decide +kernel
def t172587 : CertTree := (.conflictDup 2 4 4 6)
theorem t172587_ok : checkTreeNode 12 85 13 [1,9,12,3,8,7,0,5,0,4,2] [] [] t172587 = true := by
  decide +kernel
def t172586 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172586_ok : checkTreeNode 12 85 13 [1,9,0,3,8,7,0,5,0,4,2] [12] [] t172586 = true := by
  decide +kernel
def t172585 : CertTree := (.conflictDup 4 6 8 11)
theorem t172585_ok : checkTreeNode 12 85 13 [1,8,0,3,11,7,10,5,12,4,2] [] [] t172585 = true := by
  decide +kernel
def t172584 : CertTree := (.conflictDup 2 4 6 8)
theorem t172584_ok : checkTreeNode 12 85 13 [1,8,12,3,11,7,10,5,0,4,2] [] [] t172584 = true := by
  decide +kernel
def t172583 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172583_ok : checkTreeNode 12 85 13 [1,8,0,3,11,7,10,5,0,4,2] [12] [] t172583 = true := by
  decide +kernel
def t172582 : CertTree := (.conflictDup 5 7 8 11)
theorem t172582_ok : checkTreeNode 12 85 13 [1,8,0,3,10,7,11,5,12,4,2] [] [] t172582 = true := by
  decide +kernel
def t172581 : CertTree := (.conflictDup 1 4 5 8)
theorem t172581_ok : checkTreeNode 12 85 13 [1,8,12,3,10,7,11,5,0,4,2] [] [] t172581 = true := by
  decide +kernel
def t172580 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172580_ok : checkTreeNode 12 85 13 [1,8,0,3,10,7,11,5,0,4,2] [12] [] t172580 = true := by
  decide +kernel
def t172579 : CertTree := (.conflictDup 6 8 8 11)
theorem t172579_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,12,5,11,4,2] [] [] t172579 = true := by
  decide +kernel
def t172578 : CertTree := (.conflictDup 3 6 7 11)
theorem t172578_ok : checkTreeNode 12 85 13 [1,8,0,3,7,12,0,5,11,4,2] [] [] t172578 = true := by
  decide +kernel
def t172577 : CertTree := (.conflictDup 2 4 8 10)
theorem t172577_ok : checkTreeNode 12 85 13 [1,8,12,3,7,0,0,5,11,4,2] [] [] t172577 = true := by
  decide +kernel
def t172576 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172576_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,0,5,11,4,2] [12] [] t172576 = true := by
  decide +kernel
def t172575 : CertTree := (.conflictDup 6 8 8 10)
theorem t172575_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,11,5,12,4,2] [] [] t172575 = true := by
  decide +kernel
def t172574 : CertTree := (.branch false t194224 [(2,t194225),(8,t194226)])
theorem t172574_ok : checkTreeNode 12 85 13 [1,8,0,3,7,12,11,5,0,4,2] [] [] t172574 = true := by
  dsimp only [t172574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194224_ok,t194225_ok,t194226_ok]
  decide +kernel
def t172573 : CertTree := (.branch false t194221 [(5,t194222),(8,t194223)])
theorem t172573_ok : checkTreeNode 12 85 13 [1,8,12,3,7,0,11,5,0,4,2] [] [] t172573 = true := by
  dsimp only [t172573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194221_ok,t194222_ok,t194223_ok]
  decide +kernel
def t172572 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172572_ok : checkTreeNode 12 85 13 [1,8,0,3,7,0,11,5,0,4,2] [12] [] t172572 = true := by
  decide +kernel
def t172571 : CertTree := (.conflictDup 4 6 8 11)
theorem t172571_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,0,5,12,4,2] [] [] t172571 = true := by
  decide +kernel
def t172570 : CertTree := (.branch false t194218 [(2,t194219),(8,t194220)])
theorem t172570_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,12,5,0,4,2] [] [] t172570 = true := by
  dsimp only [t172570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194218_ok,t194219_ok,t194220_ok]
  decide +kernel
def t172569 : CertTree := (.conflictDup 0 3 3 6)
theorem t172569_ok : checkTreeNode 12 85 13 [1,8,12,3,7,11,0,5,0,4,2] [] [] t172569 = true := by
  decide +kernel
def t172568 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172568_ok : checkTreeNode 12 85 13 [1,8,0,3,7,11,0,5,0,4,2] [12] [] t172568 = true := by
  decide +kernel
def t138404 : CertTree := (.branch false t172700 [(2,t172701),(5,t172702),(7,t172703)])
theorem t138404_ok : checkTreeNode 12 85 12 [1,4,0,7,3,0,6,0,8,9,2] [] [] t138404 = true := by
  dsimp only [t138404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172700_ok,t172701_ok,t172702_ok,t172703_ok]
  decide +kernel
def t138403 : CertTree := (.advance 0 3 t172699)
theorem t138403_ok : checkTreeNode 12 85 12 [1,4,7,0,3,0,6,0,9,8,2] [] [] t138403 = true := by
  dsimp only [t138403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172699_ok]
  decide +kernel
def t138402 : CertTree := (.advance 0 3 t172698)
theorem t138402_ok : checkTreeNode 12 85 12 [1,4,7,0,3,0,6,9,0,8,2] [] [] t138402 = true := by
  dsimp only [t138402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172698_ok]
  decide +kernel
def t138271 : CertTree := (.conflictDup 5 7 8 10)
theorem t138271_ok : checkTreeNode 12 85 12 [1,9,0,3,0,8,7,5,11,4,2] [] [] t138271 = true := by
  decide +kernel
def t138270 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t138270_ok : checkTreeNode 12 85 12 [1,9,0,3,11,8,7,5,0,4,2] [] [] t138270 = true := by
  decide +kernel
def t138269 : CertTree := (.conflictDup 1 3 5 8)
theorem t138269_ok : checkTreeNode 12 85 12 [1,9,11,3,0,8,7,5,0,4,2] [] [] t138269 = true := by
  decide +kernel
def t138268 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138268_ok : checkTreeNode 12 85 12 [1,9,0,3,0,8,7,5,0,4,2] [11] [] t138268 = true := by
  decide +kernel
def t138267 : CertTree := (.advance 6 8 t172594)
theorem t138267_ok : checkTreeNode 12 85 12 [1,9,8,3,0,0,7,5,0,4,2] [] [] t138267 = true := by
  dsimp only [t138267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172594_ok]
  decide +kernel
def t138266 : CertTree := (.conflictDup 5 7 8 11)
theorem t138266_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,7,5,11,4,2] [] [] t138266 = true := by
  decide +kernel
def t138265 : CertTree := (.advance 6 8 t172593)
theorem t138265_ok : checkTreeNode 12 85 12 [1,8,0,3,11,10,7,5,0,4,2] [] [] t138265 = true := by
  dsimp only [t138265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172593_ok]
  decide +kernel
def t138264 : CertTree := (.conflictDup 1 4 5 8)
theorem t138264_ok : checkTreeNode 12 85 12 [1,8,11,3,0,10,7,5,0,4,2] [] [] t138264 = true := by
  decide +kernel
def t138263 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138263_ok : checkTreeNode 12 85 12 [1,8,0,3,0,10,7,5,0,4,2] [11] [] t138263 = true := by
  decide +kernel
def t138262 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t138262_ok : checkTreeNode 12 85 12 [1,8,0,3,10,0,7,5,11,4,2] [] [] t138262 = true := by
  decide +kernel
def t138261 : CertTree := (.advance 6 8 t172592)
theorem t138261_ok : checkTreeNode 12 85 12 [1,8,0,3,10,11,7,5,0,4,2] [] [] t138261 = true := by
  dsimp only [t138261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172592_ok]
  decide +kernel
def t138260 : CertTree := (.advance 6 8 t172591)
theorem t138260_ok : checkTreeNode 12 85 12 [1,8,11,3,10,0,7,5,0,4,2] [] [] t138260 = true := by
  dsimp only [t138260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172591_ok]
  decide +kernel
def t138259 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t138259_ok : checkTreeNode 12 85 12 [1,8,0,3,10,0,7,5,0,4,2] [11] [] t138259 = true := by
  decide +kernel
def t138258 : CertTree := (.conflictDup 0 4 7 11)
theorem t138258_ok : checkTreeNode 12 85 12 [1,8,10,3,0,0,7,5,11,4,2] [] [] t138258 = true := by
  decide +kernel
def t138257 : CertTree := (.conflictDup 1 3 5 7)
theorem t138257_ok : checkTreeNode 12 85 12 [1,8,10,3,0,11,7,5,0,4,2] [] [] t138257 = true := by
  decide +kernel
def t138256 : CertTree := (.advance 6 8 t172590)
theorem t138256_ok : checkTreeNode 12 85 12 [1,8,10,3,11,0,7,5,0,4,2] [] [] t138256 = true := by
  dsimp only [t138256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172590_ok]
  decide +kernel
def t138255 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t138255_ok : checkTreeNode 12 85 12 [1,8,10,3,0,0,7,5,0,4,2] [11] [] t138255 = true := by
  decide +kernel
def t138254 : CertTree := (.conflictDup 5 7 8 10)
theorem t138254_ok : checkTreeNode 12 85 12 [1,9,0,3,0,7,8,5,11,4,2] [] [] t138254 = true := by
  decide +kernel
def t138253 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t138253_ok : checkTreeNode 12 85 12 [1,9,0,3,11,7,8,5,0,4,2] [] [] t138253 = true := by
  decide +kernel
def t138252 : CertTree := (.conflictDup 1 3 5 8)
theorem t138252_ok : checkTreeNode 12 85 12 [1,9,11,3,0,7,8,5,0,4,2] [] [] t138252 = true := by
  decide +kernel
def t138251 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138251_ok : checkTreeNode 12 85 12 [1,9,0,3,0,7,8,5,0,4,2] [11] [] t138251 = true := by
  decide +kernel
def t138250 : CertTree := (.branch false t172586 [(2,t172587),(6,t172588),(8,t172589)])
theorem t138250_ok : checkTreeNode 12 85 12 [1,9,0,3,8,7,0,5,0,4,2] [] [] t138250 = true := by
  dsimp only [t138250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172586_ok,t172587_ok,t172588_ok,t172589_ok]
  decide +kernel
def t138249 : CertTree := (.conflictDup 6 8 8 11)
theorem t138249_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,11,5,10,4,2] [] [] t138249 = true := by
  decide +kernel
def t138248 : CertTree := (.conflictDup 3 5 8 10)
theorem t138248_ok : checkTreeNode 12 85 12 [1,8,0,3,11,7,0,5,10,4,2] [] [] t138248 = true := by
  decide +kernel
def t138247 : CertTree := (.conflictDup 2 4 8 10)
theorem t138247_ok : checkTreeNode 12 85 12 [1,8,11,3,0,7,0,5,10,4,2] [] [] t138247 = true := by
  decide +kernel
def t138246 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138246_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,0,5,10,4,2] [11] [] t138246 = true := by
  decide +kernel
def t138245 : CertTree := (.conflictDup 5 7 8 11)
theorem t138245_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,10,5,11,4,2] [] [] t138245 = true := by
  decide +kernel
def t138244 : CertTree := (.branch false t172583 [(2,t172584),(8,t172585)])
theorem t138244_ok : checkTreeNode 12 85 12 [1,8,0,3,11,7,10,5,0,4,2] [] [] t138244 = true := by
  dsimp only [t138244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172583_ok,t172584_ok,t172585_ok]
  decide +kernel
def t138243 : CertTree := (.conflictDup 1 4 5 8)
theorem t138243_ok : checkTreeNode 12 85 12 [1,8,11,3,0,7,10,5,0,4,2] [] [] t138243 = true := by
  decide +kernel
def t138242 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t138242_ok : checkTreeNode 12 85 12 [1,8,0,3,0,7,10,5,0,4,2] [11] [] t138242 = true := by
  decide +kernel
def t138241 : CertTree := (.conflictDup 4 6 8 11)
theorem t138241_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,0,5,11,4,2] [] [] t138241 = true := by
  decide +kernel
def t138240 : CertTree := (.branch false t172580 [(2,t172581),(8,t172582)])
theorem t138240_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,11,5,0,4,2] [] [] t138240 = true := by
  dsimp only [t138240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172580_ok,t172581_ok,t172582_ok]
  decide +kernel
def t138239 : CertTree := (.conflictDup 0 3 3 6)
theorem t138239_ok : checkTreeNode 12 85 12 [1,8,11,3,10,7,0,5,0,4,2] [] [] t138239 = true := by
  decide +kernel
def t138238 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t138238_ok : checkTreeNode 12 85 12 [1,8,0,3,10,7,0,5,0,4,2] [11] [] t138238 = true := by
  decide +kernel
def t138237 : CertTree := (.conflictDup 0 4 7 11)
theorem t138237_ok : checkTreeNode 12 85 12 [1,8,10,3,0,7,0,5,11,4,2] [] [] t138237 = true := by
  decide +kernel
def t138236 : CertTree := (.conflictDup 1 3 5 7)
theorem t138236_ok : checkTreeNode 12 85 12 [1,8,10,3,0,7,11,5,0,4,2] [] [] t138236 = true := by
  decide +kernel
def t138235 : CertTree := (.conflictDup 1 3 4 6)
theorem t138235_ok : checkTreeNode 12 85 12 [1,8,10,3,11,7,0,5,0,4,2] [] [] t138235 = true := by
  decide +kernel
def t138234 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t138234_ok : checkTreeNode 12 85 12 [1,8,10,3,0,7,0,5,0,4,2] [11] [] t138234 = true := by
  decide +kernel
def t138233 : CertTree := (.branch false t172576 [(2,t172577),(5,t172578),(6,t172579)])
theorem t138233_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,0,5,11,4,2] [] [] t138233 = true := by
  dsimp only [t138233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172576_ok,t172577_ok,t172578_ok,t172579_ok]
  decide +kernel
def t138232 : CertTree := (.branch false t172572 [(2,t172573),(5,t172574),(8,t172575)])
theorem t138232_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,11,5,0,4,2] [] [] t138232 = true := by
  dsimp only [t138232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172572_ok,t172573_ok,t172574_ok,t172575_ok]
  decide +kernel
def t138231 : CertTree := (.branch false t172568 [(2,t172569),(6,t172570),(8,t172571)])
theorem t138231_ok : checkTreeNode 12 85 12 [1,8,0,3,7,11,0,5,0,4,2] [] [] t138231 = true := by
  dsimp only [t138231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172568_ok,t172569_ok,t172570_ok,t172571_ok]
  decide +kernel
def t138230 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t138230_ok : checkTreeNode 12 85 12 [1,8,11,3,7,0,0,5,0,4,2] [] [] t138230 = true := by
  decide +kernel
def t138229 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138229_ok : checkTreeNode 12 85 12 [1,8,0,3,7,0,0,5,0,4,2] [11] [] t138229 = true := by
  decide +kernel
def t138228 : CertTree := (.conflictDup 5 7 8 11)
theorem t138228_ok : checkTreeNode 12 85 12 [1,0,7,3,0,9,8,5,11,4,2] [] [] t138228 = true := by
  decide +kernel
def t138227 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e25261a3082)] [])
theorem t138227_ok : checkTreeNode 12 85 12 [1,0,7,3,11,9,8,5,0,4,2] [] [] t138227 = true := by
  decide +kernel
def t138226 : CertTree := (.conflictDup 0 4 5 8)
theorem t138226_ok : checkTreeNode 12 85 12 [1,11,7,3,0,9,8,5,0,4,2] [] [] t138226 = true := by
  decide +kernel
def t138225 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t138225_ok : checkTreeNode 12 85 12 [1,0,7,3,0,9,8,5,0,4,2] [11] [] t138225 = true := by
  decide +kernel
def t138224 : CertTree := (.conflictDup 5 7 8 11)
theorem t138224_ok : checkTreeNode 12 85 12 [1,0,7,3,0,8,9,5,11,4,2] [] [] t138224 = true := by
  decide +kernel
def t138223 : CertTree := (.conflictDup 3 5 6 8)
theorem t138223_ok : checkTreeNode 12 85 12 [1,0,7,3,11,8,9,5,0,4,2] [] [] t138223 = true := by
  decide +kernel
def t138222 : CertTree := (.conflictDup 0 4 5 8)
theorem t138222_ok : checkTreeNode 12 85 12 [1,11,7,3,0,8,9,5,0,4,2] [] [] t138222 = true := by
  decide +kernel
def t138221 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t138221_ok : checkTreeNode 12 85 12 [1,0,7,3,0,8,9,5,0,4,2] [11] [] t138221 = true := by
  decide +kernel
def t99722 : CertTree := (.advance 9 11 t138404)
theorem t99722_ok : checkTreeNode 12 85 11 [1,4,0,7,3,0,6,0,8,9,2] [] [] t99722 = true := by
  dsimp only [t99722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138404_ok]
  decide +kernel
def t99721 : CertTree := (.advance 1 3 t138403)
theorem t99721_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,6,0,9,8,2] [] [] t99721 = true := by
  dsimp only [t99721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138403_ok]
  decide +kernel
def t99720 : CertTree := (.advance 1 3 t138402)
theorem t99720_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,6,9,0,8,2] [] [] t99720 = true := by
  dsimp only [t99720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138402_ok]
  decide +kernel
def t99719 : CertTree := (.conflictDup 0 3 9 11)
theorem t99719_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,6,9,8,10,2] [] [] t99719 = true := by
  decide +kernel
def t99718 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t99718_ok : checkTreeNode 12 85 11 [1,4,7,0,3,10,6,9,8,0,2] [] [] t99718 = true := by
  decide +kernel
def t99717 : CertTree := (.conflictDup 2 4 7 9)
theorem t99717_ok : checkTreeNode 12 85 11 [1,4,7,10,3,0,6,9,8,0,2] [] [] t99717 = true := by
  decide +kernel
def t99716 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t99716_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,6,9,8,0,2] [10] [] t99716 = true := by
  decide +kernel
def t99715 : CertTree := (.conflictDup 0 3 9 11)
theorem t99715_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,6,8,9,10,2] [] [] t99715 = true := by
  decide +kernel
def t99714 : CertTree := (.dual 10002 [(345,p 0x172d4916a40a51c88e41862083102),(1034,p 0xb5282908),(2759,p 0xb5282108)] [])
theorem t99714_ok : checkTreeNode 12 85 11 [1,4,7,0,3,10,6,8,9,0,2] [] [] t99714 = true := by
  decide +kernel
def t99713 : CertTree := (.conflictDup 2 4 7 9)
theorem t99713_ok : checkTreeNode 12 85 11 [1,4,7,10,3,0,6,8,9,0,2] [] [] t99713 = true := by
  decide +kernel
def t99712 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t99712_ok : checkTreeNode 12 85 11 [1,4,7,0,3,0,6,8,9,0,2] [10] [] t99712 = true := by
  decide +kernel
def t99627 : CertTree := (.branch false t138268 [(2,t138269),(4,t138270),(8,t138271)])
theorem t99627_ok : checkTreeNode 12 85 11 [1,9,0,3,0,8,7,5,0,4,2] [] [] t99627 = true := by
  dsimp only [t99627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138268_ok,t138269_ok,t138270_ok,t138271_ok]
  decide +kernel
def t99626 : CertTree := (.conflictDup 5 7 8 11)
theorem t99626_ok : checkTreeNode 12 85 11 [1,0,8,3,0,9,7,5,10,4,2] [] [] t99626 = true := by
  decide +kernel
def t99625 : CertTree := (.conflictDup 2 5 5 8)
theorem t99625_ok : checkTreeNode 12 85 11 [1,0,8,3,10,9,7,5,0,4,2] [] [] t99625 = true := by
  decide +kernel
def t99624 : CertTree := (.conflictDup 1 4 5 8)
theorem t99624_ok : checkTreeNode 12 85 11 [1,10,8,3,0,9,7,5,0,4,2] [] [] t99624 = true := by
  decide +kernel
def t99623 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99623_ok : checkTreeNode 12 85 11 [1,0,8,3,0,9,7,5,0,4,2] [10] [] t99623 = true := by
  decide +kernel
def t99622 : CertTree := (.advance 2 4 t138267)
theorem t99622_ok : checkTreeNode 12 85 11 [1,9,8,3,0,0,7,5,0,4,2] [] [] t99622 = true := by
  dsimp only [t99622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138267_ok]
  decide +kernel
def t99621 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t99621_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,7,5,10,4,2] [] [] t99621 = true := by
  decide +kernel
def t99620 : CertTree := (.branch false t138263 [(2,t138264),(4,t138265),(8,t138266)])
theorem t99620_ok : checkTreeNode 12 85 11 [1,8,0,3,0,10,7,5,0,4,2] [] [] t99620 = true := by
  dsimp only [t99620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138263_ok,t138264_ok,t138265_ok,t138266_ok]
  decide +kernel
def t99619 : CertTree := (.branch false t138259 [(2,t138260),(5,t138261),(8,t138262)])
theorem t99619_ok : checkTreeNode 12 85 11 [1,8,0,3,10,0,7,5,0,4,2] [] [] t99619 = true := by
  dsimp only [t99619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138259_ok,t138260_ok,t138261_ok,t138262_ok]
  decide +kernel
def t99618 : CertTree := (.branch false t138255 [(4,t138256),(5,t138257),(8,t138258)])
theorem t99618_ok : checkTreeNode 12 85 11 [1,8,10,3,0,0,7,5,0,4,2] [] [] t99618 = true := by
  dsimp only [t99618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138255_ok,t138256_ok,t138257_ok,t138258_ok]
  decide +kernel
def t99617 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99617_ok : checkTreeNode 12 85 11 [1,8,0,3,0,0,7,5,0,4,2] [10] [] t99617 = true := by
  decide +kernel
def t99616 : CertTree := (.conflictDup 5 7 7 9)
theorem t99616_ok : checkTreeNode 12 85 11 [1,0,9,3,0,7,8,5,10,4,2] [] [] t99616 = true := by
  decide +kernel
def t99615 : CertTree := (.conflictDup 3 5 6 8)
theorem t99615_ok : checkTreeNode 12 85 11 [1,0,9,3,10,7,8,5,0,4,2] [] [] t99615 = true := by
  decide +kernel
def t99614 : CertTree := (.conflictDup 0 3 5 8)
theorem t99614_ok : checkTreeNode 12 85 11 [1,10,9,3,0,7,8,5,0,4,2] [] [] t99614 = true := by
  decide +kernel
def t99613 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99613_ok : checkTreeNode 12 85 11 [1,0,9,3,0,7,8,5,0,4,2] [10] [] t99613 = true := by
  decide +kernel
def t99612 : CertTree := (.branch false t138251 [(2,t138252),(4,t138253),(8,t138254)])
theorem t99612_ok : checkTreeNode 12 85 11 [1,9,0,3,0,7,8,5,0,4,2] [] [] t99612 = true := by
  dsimp only [t99612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138251_ok,t138252_ok,t138253_ok,t138254_ok]
  decide +kernel
def t99611 : CertTree := (.advance 3 5 t138250)
theorem t99611_ok : checkTreeNode 12 85 11 [1,9,0,3,8,7,0,5,0,4,2] [] [] t99611 = true := by
  dsimp only [t99611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138250_ok]
  decide +kernel
def t99610 : CertTree := (.conflictDup 5 7 8 11)
theorem t99610_ok : checkTreeNode 12 85 11 [1,0,8,3,0,7,9,5,10,4,2] [] [] t99610 = true := by
  decide +kernel
def t99609 : CertTree := (.conflictDup 2 5 5 8)
theorem t99609_ok : checkTreeNode 12 85 11 [1,0,8,3,10,7,9,5,0,4,2] [] [] t99609 = true := by
  decide +kernel
def t99608 : CertTree := (.conflictDup 1 4 5 8)
theorem t99608_ok : checkTreeNode 12 85 11 [1,10,8,3,0,7,9,5,0,4,2] [] [] t99608 = true := by
  decide +kernel
def t99607 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t99607_ok : checkTreeNode 12 85 11 [1,0,8,3,0,7,9,5,0,4,2] [10] [] t99607 = true := by
  decide +kernel
def t99606 : CertTree := (.branch false t138246 [(2,t138247),(4,t138248),(6,t138249)])
theorem t99606_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,0,5,10,4,2] [] [] t99606 = true := by
  dsimp only [t99606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138246_ok,t138247_ok,t138248_ok,t138249_ok]
  decide +kernel
def t99605 : CertTree := (.branch false t138242 [(2,t138243),(4,t138244),(8,t138245)])
theorem t99605_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,10,5,0,4,2] [] [] t99605 = true := by
  dsimp only [t99605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138242_ok,t138243_ok,t138244_ok,t138245_ok]
  decide +kernel
def t99604 : CertTree := (.branch false t138238 [(2,t138239),(6,t138240),(8,t138241)])
theorem t99604_ok : checkTreeNode 12 85 11 [1,8,0,3,10,7,0,5,0,4,2] [] [] t99604 = true := by
  dsimp only [t99604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138238_ok,t138239_ok,t138240_ok,t138241_ok]
  decide +kernel
def t99603 : CertTree := (.branch false t138234 [(4,t138235),(6,t138236),(8,t138237)])
theorem t99603_ok : checkTreeNode 12 85 11 [1,8,10,3,0,7,0,5,0,4,2] [] [] t99603 = true := by
  dsimp only [t99603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138234_ok,t138235_ok,t138236_ok,t138237_ok]
  decide +kernel
def t99602 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99602_ok : checkTreeNode 12 85 11 [1,8,0,3,0,7,0,5,0,4,2] [10] [] t99602 = true := by
  decide +kernel
def t99601 : CertTree := (.branch false t138229 [(2,t138230),(5,t138231),(6,t138232),(8,t138233)])
theorem t99601_ok : checkTreeNode 12 85 11 [1,8,0,3,7,0,0,5,0,4,2] [] [] t99601 = true := by
  dsimp only [t99601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138229_ok,t138230_ok,t138231_ok,t138232_ok,t138233_ok]
  decide +kernel
def t99600 : CertTree := (.branch false t138225 [(1,t138226),(4,t138227),(8,t138228)])
theorem t99600_ok : checkTreeNode 12 85 11 [1,0,7,3,0,9,8,5,0,4,2] [] [] t99600 = true := by
  dsimp only [t99600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138225_ok,t138226_ok,t138227_ok,t138228_ok]
  decide +kernel
def t99599 : CertTree := (.branch false t138221 [(1,t138222),(4,t138223),(8,t138224)])
theorem t99599_ok : checkTreeNode 12 85 11 [1,0,7,3,0,8,9,5,0,4,2] [] [] t99599 = true := by
  dsimp only [t99599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138221_ok,t138222_ok,t138223_ok,t138224_ok]
  decide +kernel
def t61781 : CertTree := (.advance 3 5 t99722)
theorem t61781_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,6,0,8,9,2] [] [] t61781 = true := by
  dsimp only [t61781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99722_ok]
  decide +kernel
def t61780 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61780_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,6,9,8,0,2] [] [] t61780 = true := by
  decide +kernel
def t61779 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941442083c618830c2),(3846,p 0x5294)] [])
theorem t61779_ok : checkTreeNode 12 85 10 [1,4,0,7,3,9,6,0,8,0,2] [] [] t61779 = true := by
  decide +kernel
def t61778 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61778_ok : checkTreeNode 12 85 10 [1,4,9,7,3,0,6,0,8,0,2] [] [] t61778 = true := by
  decide +kernel
def t61777 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61777_ok : checkTreeNode 12 85 10 [1,4,0,7,3,0,6,0,8,0,2] [9] [] t61777 = true := by
  decide +kernel
def t61776 : CertTree := (.advance 9 11 t99721)
theorem t61776_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,6,0,9,8,2] [] [] t61776 = true := by
  dsimp only [t61776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99721_ok]
  decide +kernel
def t61775 : CertTree := (.advance 9 11 t99720)
theorem t61775_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,6,9,0,8,2] [] [] t61775 = true := by
  dsimp only [t61775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99720_ok]
  decide +kernel
def t61774 : CertTree := (.conflictDup 0 3 4 6)
theorem t61774_ok : checkTreeNode 12 85 10 [1,4,7,0,3,9,6,0,0,8,2] [] [] t61774 = true := by
  decide +kernel
def t61773 : CertTree := (.conflictDup 0 3 3 5)
theorem t61773_ok : checkTreeNode 12 85 10 [1,4,7,9,3,0,6,0,0,8,2] [] [] t61773 = true := by
  decide +kernel
def t61772 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t61772_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,6,0,0,8,2] [9] [] t61772 = true := by
  decide +kernel
def t61771 : CertTree := (.conflictDup 1 3 9 11)
theorem t61771_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,6,0,8,9,2] [] [] t61771 = true := by
  decide +kernel
def t61770 : CertTree := (.branch false t99716 [(3,t99717),(5,t99718),(9,t99719)])
theorem t61770_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,6,9,8,0,2] [] [] t61770 = true := by
  dsimp only [t61770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99716_ok,t99717_ok,t99718_ok,t99719_ok]
  decide +kernel
def t61769 : CertTree := (.conflictDup 0 3 4 6)
theorem t61769_ok : checkTreeNode 12 85 10 [1,4,7,0,3,9,6,0,8,0,2] [] [] t61769 = true := by
  decide +kernel
def t61768 : CertTree := (.conflictDup 0 3 3 5)
theorem t61768_ok : checkTreeNode 12 85 10 [1,4,7,9,3,0,6,0,8,0,2] [] [] t61768 = true := by
  decide +kernel
def t61767 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t61767_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,6,0,8,0,2] [9] [] t61767 = true := by
  decide +kernel
def t61766 : CertTree := (.conflictDup 1 3 9 11)
theorem t61766_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,6,8,0,9,2] [] [] t61766 = true := by
  decide +kernel
def t61765 : CertTree := (.branch false t99712 [(3,t99713),(5,t99714),(9,t99715)])
theorem t61765_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,6,8,9,0,2] [] [] t61765 = true := by
  dsimp only [t61765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99712_ok,t99713_ok,t99714_ok,t99715_ok]
  decide +kernel
def t61764 : CertTree := (.conflictDup 0 3 4 6)
theorem t61764_ok : checkTreeNode 12 85 10 [1,4,7,0,3,9,6,8,0,0,2] [] [] t61764 = true := by
  decide +kernel
def t61763 : CertTree := (.conflictDup 0 3 3 5)
theorem t61763_ok : checkTreeNode 12 85 10 [1,4,7,9,3,0,6,8,0,0,2] [] [] t61763 = true := by
  decide +kernel
def t61762 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t61762_ok : checkTreeNode 12 85 10 [1,4,7,0,3,0,6,8,0,0,2] [9] [] t61762 = true := by
  decide +kernel
def t61711 : CertTree := (.conflictDup 5 7 8 11)
theorem t61711_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,7,5,9,4,2] [] [] t61711 = true := by
  decide +kernel
def t61710 : CertTree := (.conflictDup 3 5 6 8)
theorem t61710_ok : checkTreeNode 12 85 10 [1,0,0,3,9,8,7,5,0,4,2] [] [] t61710 = true := by
  decide +kernel
def t61709 : CertTree := (.conflictDup 2 4 6 8)
theorem t61709_ok : checkTreeNode 12 85 10 [1,0,9,3,0,8,7,5,0,4,2] [] [] t61709 = true := by
  decide +kernel
def t61708 : CertTree := (.advance 0 2 t99627)
theorem t61708_ok : checkTreeNode 12 85 10 [1,9,0,3,0,8,7,5,0,4,2] [] [] t61708 = true := by
  dsimp only [t61708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99627_ok]
  decide +kernel
def t61707 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t61707_ok : checkTreeNode 12 85 10 [1,0,0,3,0,8,7,5,0,4,2] [9] [] t61707 = true := by
  decide +kernel
def t61706 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61706_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,7,5,9,4,2] [] [] t61706 = true := by
  decide +kernel
def t61705 : CertTree := (.branch false t99623 [(1,t99624),(4,t99625),(8,t99626)])
theorem t61705_ok : checkTreeNode 12 85 10 [1,0,8,3,0,9,7,5,0,4,2] [] [] t61705 = true := by
  dsimp only [t61705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99623_ok,t99624_ok,t99625_ok,t99626_ok]
  decide +kernel
def t61704 : CertTree := (.conflictDup 3 5 6 8)
theorem t61704_ok : checkTreeNode 12 85 10 [1,0,8,3,9,0,7,5,0,4,2] [] [] t61704 = true := by
  decide +kernel
def t61703 : CertTree := (.advance 0 2 t99622)
theorem t61703_ok : checkTreeNode 12 85 10 [1,9,8,3,0,0,7,5,0,4,2] [] [] t61703 = true := by
  dsimp only [t61703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99622_ok]
  decide +kernel
def t61702 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61702_ok : checkTreeNode 12 85 10 [1,0,8,3,0,0,7,5,0,4,2] [9] [] t61702 = true := by
  decide +kernel
def t61701 : CertTree := (.branch false t99617 [(2,t99618),(4,t99619),(5,t99620),(8,t99621)])
theorem t61701_ok : checkTreeNode 12 85 10 [1,8,0,3,0,0,7,5,0,4,2] [] [] t61701 = true := by
  dsimp only [t61701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99617_ok,t99618_ok,t99619_ok,t99620_ok,t99621_ok]
  decide +kernel
def t61700 : CertTree := (.conflictDup 5 7 8 11)
theorem t61700_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,8,5,9,4,2] [] [] t61700 = true := by
  decide +kernel
def t61699 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t61699_ok : checkTreeNode 12 85 10 [1,0,0,3,9,7,8,5,0,4,2] [] [] t61699 = true := by
  decide +kernel
def t61698 : CertTree := (.branch false t99613 [(1,t99614),(4,t99615),(8,t99616)])
theorem t61698_ok : checkTreeNode 12 85 10 [1,0,9,3,0,7,8,5,0,4,2] [] [] t61698 = true := by
  dsimp only [t61698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99613_ok,t99614_ok,t99615_ok,t99616_ok]
  decide +kernel
def t61697 : CertTree := (.advance 0 2 t99612)
theorem t61697_ok : checkTreeNode 12 85 10 [1,9,0,3,0,7,8,5,0,4,2] [] [] t61697 = true := by
  dsimp only [t61697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99612_ok]
  decide +kernel
def t61696 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t61696_ok : checkTreeNode 12 85 10 [1,0,0,3,0,7,8,5,0,4,2] [9] [] t61696 = true := by
  decide +kernel
def t61695 : CertTree := (.conflictDup 4 6 8 11)
theorem t61695_ok : checkTreeNode 12 85 10 [1,0,0,3,8,7,0,5,9,4,2] [] [] t61695 = true := by
  decide +kernel
def t61694 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t61694_ok : checkTreeNode 12 85 10 [1,0,0,3,8,7,9,5,0,4,2] [] [] t61694 = true := by
  decide +kernel
def t61693 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t61693_ok : checkTreeNode 12 85 10 [1,0,9,3,8,7,0,5,0,4,2] [] [] t61693 = true := by
  decide +kernel
def t61692 : CertTree := (.advance 0 2 t99611)
theorem t61692_ok : checkTreeNode 12 85 10 [1,9,0,3,8,7,0,5,0,4,2] [] [] t61692 = true := by
  dsimp only [t61692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99611_ok]
  decide +kernel
def t61691 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t61691_ok : checkTreeNode 12 85 10 [1,0,0,3,8,7,0,5,0,4,2] [9] [] t61691 = true := by
  decide +kernel
def t61690 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t61690_ok : checkTreeNode 12 85 10 [1,0,8,3,0,7,0,5,9,4,2] [] [] t61690 = true := by
  decide +kernel
def t61689 : CertTree := (.branch false t99607 [(1,t99608),(4,t99609),(8,t99610)])
theorem t61689_ok : checkTreeNode 12 85 10 [1,0,8,3,0,7,9,5,0,4,2] [] [] t61689 = true := by
  dsimp only [t61689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99607_ok,t99608_ok,t99609_ok,t99610_ok]
  decide +kernel
def t61688 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t61688_ok : checkTreeNode 12 85 10 [1,0,8,3,9,7,0,5,0,4,2] [] [] t61688 = true := by
  decide +kernel
def t61687 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t61687_ok : checkTreeNode 12 85 10 [1,9,8,3,0,7,0,5,0,4,2] [] [] t61687 = true := by
  decide +kernel
def t61686 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t61686_ok : checkTreeNode 12 85 10 [1,0,8,3,0,7,0,5,0,4,2] [9] [] t61686 = true := by
  decide +kernel
def t61685 : CertTree := (.branch false t99602 [(2,t99603),(4,t99604),(6,t99605),(8,t99606)])
theorem t61685_ok : checkTreeNode 12 85 10 [1,8,0,3,0,7,0,5,0,4,2] [] [] t61685 = true := by
  dsimp only [t61685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99602_ok,t99603_ok,t99604_ok,t99605_ok,t99606_ok]
  decide +kernel
def t61684 : CertTree := (.conflictDup 4 6 8 11)
theorem t61684_ok : checkTreeNode 12 85 10 [1,0,0,3,7,8,0,5,9,4,2] [] [] t61684 = true := by
  decide +kernel
def t61683 : CertTree := (.dual 10003 [(526,p 0x172d281693894986962882),(527,p 0xb96940b49c5962882)] [])
theorem t61683_ok : checkTreeNode 12 85 10 [1,0,0,3,7,8,9,5,0,4,2] [] [] t61683 = true := by
  decide +kernel
def t61682 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t61682_ok : checkTreeNode 12 85 10 [1,0,9,3,7,8,0,5,0,4,2] [] [] t61682 = true := by
  decide +kernel
def t61681 : CertTree := (.conflictDup 0 2 3 5)
theorem t61681_ok : checkTreeNode 12 85 10 [1,9,0,3,7,8,0,5,0,4,2] [] [] t61681 = true := by
  decide +kernel
def t61680 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t61680_ok : checkTreeNode 12 85 10 [1,0,0,3,7,8,0,5,0,4,2] [9] [] t61680 = true := by
  decide +kernel
def t61679 : CertTree := (.advance 3 5 t99601)
theorem t61679_ok : checkTreeNode 12 85 10 [1,8,0,3,7,0,0,5,0,4,2] [] [] t61679 = true := by
  dsimp only [t61679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99601_ok]
  decide +kernel
def t61678 : CertTree := (.conflictDup 6 8 8 10)
theorem t61678_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,8,5,9,4,2] [] [] t61678 = true := by
  decide +kernel
def t61677 : CertTree := (.advance 2 4 t99600)
theorem t61677_ok : checkTreeNode 12 85 10 [1,0,7,3,0,9,8,5,0,4,2] [] [] t61677 = true := by
  dsimp only [t61677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99600_ok]
  decide +kernel
def t61676 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t61676_ok : checkTreeNode 12 85 10 [1,0,7,3,9,0,8,5,0,4,2] [] [] t61676 = true := by
  decide +kernel
def t61675 : CertTree := (.conflictDup 0 2 2 4)
theorem t61675_ok : checkTreeNode 12 85 10 [1,9,7,3,0,0,8,5,0,4,2] [] [] t61675 = true := by
  decide +kernel
def t61674 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t61674_ok : checkTreeNode 12 85 10 [1,0,7,3,0,0,8,5,0,4,2] [9] [] t61674 = true := by
  decide +kernel
def t61673 : CertTree := (.dual 10002 [(556,p 0x1320e61e314818a3122082),(277,p 0x1320e61e314814a3122082),(556,p 0x1120e61e314814a3122082),(278,p 0x111ce61a294814a3122082)] [])
theorem t61673_ok : checkTreeNode 12 85 10 [1,0,7,3,0,8,0,5,9,4,2] [] [] t61673 = true := by
  decide +kernel
def t61672 : CertTree := (.advance 2 4 t99599)
theorem t61672_ok : checkTreeNode 12 85 10 [1,0,7,3,0,8,9,5,0,4,2] [] [] t61672 = true := by
  dsimp only [t61672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99599_ok]
  decide +kernel
def t61671 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t61671_ok : checkTreeNode 12 85 10 [1,0,7,3,9,8,0,5,0,4,2] [] [] t61671 = true := by
  decide +kernel
def t61670 : CertTree := (.conflictDup 0 2 2 4)
theorem t61670_ok : checkTreeNode 12 85 10 [1,9,7,3,0,8,0,5,0,4,2] [] [] t61670 = true := by
  decide +kernel
def t61669 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t61669_ok : checkTreeNode 12 85 10 [1,0,7,3,0,8,0,5,0,4,2] [9] [] t61669 = true := by
  decide +kernel
def t32843 : CertTree := (.conflictDup 3 5 9 11)
theorem t32843_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,6,0,0,8,2] [] [] t32843 = true := by
  decide +kernel
def t32842 : CertTree := (.branch false t61777 [(2,t61778),(5,t61779),(7,t61780),(9,t61781)])
theorem t32842_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,6,0,8,0,2] [] [] t32842 = true := by
  dsimp only [t32842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61777_ok,t61778_ok,t61779_ok,t61780_ok,t61781_ok]
  decide +kernel
def t32841 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32841_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,6,8,0,0,2] [] [] t32841 = true := by
  decide +kernel
def t32840 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t32840_ok : checkTreeNode 12 85 9 [1,4,0,7,3,8,6,0,0,0,2] [] [] t32840 = true := by
  decide +kernel
def t32839 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t32839_ok : checkTreeNode 12 85 9 [1,4,8,7,3,0,6,0,0,0,2] [] [] t32839 = true := by
  decide +kernel
def t32838 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t32838_ok : checkTreeNode 12 85 9 [1,4,0,7,3,0,6,0,0,0,2] [8] [] t32838 = true := by
  decide +kernel
def t32837 : CertTree := (.branch false t61772 [(3,t61773),(5,t61774),(7,t61775),(8,t61776)])
theorem t32837_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,6,0,0,8,2] [] [] t32837 = true := by
  dsimp only [t32837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61772_ok,t61773_ok,t61774_ok,t61775_ok,t61776_ok]
  decide +kernel
def t32836 : CertTree := (.branch false t61767 [(3,t61768),(5,t61769),(7,t61770),(9,t61771)])
theorem t32836_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,6,0,8,0,2] [] [] t32836 = true := by
  dsimp only [t32836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61767_ok,t61768_ok,t61769_ok,t61770_ok,t61771_ok]
  decide +kernel
def t32835 : CertTree := (.branch false t61762 [(3,t61763),(5,t61764),(8,t61765),(9,t61766)])
theorem t32835_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,6,8,0,0,2] [] [] t32835 = true := by
  dsimp only [t32835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61762_ok,t61763_ok,t61764_ok,t61765_ok,t61766_ok]
  decide +kernel
def t32834 : CertTree := (.conflictDup 1 3 4 6)
theorem t32834_ok : checkTreeNode 12 85 9 [1,4,7,0,3,8,6,0,0,0,2] [] [] t32834 = true := by
  decide +kernel
def t32833 : CertTree := (.conflictDup 1 3 3 5)
theorem t32833_ok : checkTreeNode 12 85 9 [1,4,7,8,3,0,6,0,0,0,2] [] [] t32833 = true := by
  decide +kernel
def t32832 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t32832_ok : checkTreeNode 12 85 9 [1,4,7,0,3,0,6,0,0,0,2] [8] [] t32832 = true := by
  decide +kernel
def t32765 : CertTree := (.conflictDup 6 8 8 10)
theorem t32765_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,7,5,8,4,2] [] [] t32765 = true := by
  decide +kernel
def t32764 : CertTree := (.branch false t61707 [(1,t61708),(2,t61709),(4,t61710),(8,t61711)])
theorem t32764_ok : checkTreeNode 12 85 9 [1,0,0,3,0,8,7,5,0,4,2] [] [] t32764 = true := by
  dsimp only [t32764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61707_ok,t61708_ok,t61709_ok,t61710_ok,t61711_ok]
  decide +kernel
def t32763 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t32763_ok : checkTreeNode 12 85 9 [1,0,0,3,8,0,7,5,0,4,2] [] [] t32763 = true := by
  decide +kernel
def t32762 : CertTree := (.branch false t61702 [(1,t61703),(4,t61704),(5,t61705),(8,t61706)])
theorem t32762_ok : checkTreeNode 12 85 9 [1,0,8,3,0,0,7,5,0,4,2] [] [] t32762 = true := by
  dsimp only [t32762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61702_ok,t61703_ok,t61704_ok,t61705_ok,t61706_ok]
  decide +kernel
def t32761 : CertTree := (.advance 0 2 t61701)
theorem t32761_ok : checkTreeNode 12 85 9 [1,8,0,3,0,0,7,5,0,4,2] [] [] t32761 = true := by
  dsimp only [t32761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61701_ok]
  decide +kernel
def t32760 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t32760_ok : checkTreeNode 12 85 9 [1,0,0,3,0,0,7,5,0,4,2] [8] [] t32760 = true := by
  decide +kernel
def t32759 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t32759_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,0,5,8,4,2] [] [] t32759 = true := by
  decide +kernel
def t32758 : CertTree := (.branch false t61696 [(1,t61697),(2,t61698),(4,t61699),(8,t61700)])
theorem t32758_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,8,5,0,4,2] [] [] t32758 = true := by
  dsimp only [t32758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61696_ok,t61697_ok,t61698_ok,t61699_ok,t61700_ok]
  decide +kernel
def t32757 : CertTree := (.branch false t61691 [(1,t61692),(2,t61693),(6,t61694),(8,t61695)])
theorem t32757_ok : checkTreeNode 12 85 9 [1,0,0,3,8,7,0,5,0,4,2] [] [] t32757 = true := by
  dsimp only [t32757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61691_ok,t61692_ok,t61693_ok,t61694_ok,t61695_ok]
  decide +kernel
def t32756 : CertTree := (.branch false t61686 [(1,t61687),(4,t61688),(6,t61689),(8,t61690)])
theorem t32756_ok : checkTreeNode 12 85 9 [1,0,8,3,0,7,0,5,0,4,2] [] [] t32756 = true := by
  dsimp only [t32756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61686_ok,t61687_ok,t61688_ok,t61689_ok,t61690_ok]
  decide +kernel
def t32755 : CertTree := (.advance 0 2 t61685)
theorem t32755_ok : checkTreeNode 12 85 9 [1,8,0,3,0,7,0,5,0,4,2] [] [] t32755 = true := by
  dsimp only [t32755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61685_ok]
  decide +kernel
def t32754 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t32754_ok : checkTreeNode 12 85 9 [1,0,0,3,0,7,0,5,0,4,2] [8] [] t32754 = true := by
  decide +kernel
def t32753 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t32753_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,0,5,8,4,2] [] [] t32753 = true := by
  decide +kernel
def t32752 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t32752_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,8,5,0,4,2] [] [] t32752 = true := by
  decide +kernel
def t32751 : CertTree := (.branch false t61680 [(1,t61681),(2,t61682),(6,t61683),(8,t61684)])
theorem t32751_ok : checkTreeNode 12 85 9 [1,0,0,3,7,8,0,5,0,4,2] [] [] t32751 = true := by
  dsimp only [t32751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61680_ok,t61681_ok,t61682_ok,t61683_ok,t61684_ok]
  decide +kernel
def t32750 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t32750_ok : checkTreeNode 12 85 9 [1,0,8,3,7,0,0,5,0,4,2] [] [] t32750 = true := by
  decide +kernel
def t32749 : CertTree := (.advance 0 2 t61679)
theorem t32749_ok : checkTreeNode 12 85 9 [1,8,0,3,7,0,0,5,0,4,2] [] [] t32749 = true := by
  dsimp only [t32749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61679_ok]
  decide +kernel
def t32748 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t32748_ok : checkTreeNode 12 85 9 [1,0,0,3,7,0,0,5,0,4,2] [8] [] t32748 = true := by
  decide +kernel
def t32747 : CertTree := (.dual 10001 [(60,p 0x2689e39481ca3162882),(181,p 0x2689e39481ca3122082),(1024,p 0x2689e314814a3122082),(181,p 0x2289e314814a3122082),(120,p 0x113cd14a4122082),(121,p 0x44f14a50e1882)] [])
theorem t32747_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,0,5,8,4,2] [] [] t32747 = true := by
  decide +kernel
def t32746 : CertTree := (.branch false t61674 [(1,t61675),(4,t61676),(5,t61677),(8,t61678)])
theorem t32746_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,8,5,0,4,2] [] [] t32746 = true := by
  dsimp only [t32746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61674_ok,t61675_ok,t61676_ok,t61677_ok,t61678_ok]
  decide +kernel
def t32745 : CertTree := (.branch false t61669 [(1,t61670),(4,t61671),(6,t61672),(8,t61673)])
theorem t32745_ok : checkTreeNode 12 85 9 [1,0,7,3,0,8,0,5,0,4,2] [] [] t32745 = true := by
  dsimp only [t32745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61669_ok,t61670_ok,t61671_ok,t61672_ok,t61673_ok]
  decide +kernel
def t32744 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t32744_ok : checkTreeNode 12 85 9 [1,0,7,3,8,0,0,5,0,4,2] [] [] t32744 = true := by
  decide +kernel
def t32743 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t32743_ok : checkTreeNode 12 85 9 [1,8,7,3,0,0,0,5,0,4,2] [] [] t32743 = true := by
  decide +kernel
def t32742 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t32742_ok : checkTreeNode 12 85 9 [1,0,7,3,0,0,0,5,0,4,2] [8] [] t32742 = true := by
  decide +kernel
def t16461 : CertTree := (.branch false t32838 [(2,t32839),(5,t32840),(7,t32841),(8,t32842),(9,t32843)])
theorem t16461_ok : checkTreeNode 12 85 8 [1,4,0,7,3,0,6,0,0,0,2] [] [] t16461 = true := by
  dsimp only [t16461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32838_ok,t32839_ok,t32840_ok,t32841_ok,t32842_ok,t32843_ok]
  decide +kernel
def t16460 : CertTree := (.branch false t32832 [(3,t32833),(5,t32834),(7,t32835),(8,t32836),(9,t32837)])
theorem t16460_ok : checkTreeNode 12 85 8 [1,4,7,0,3,0,6,0,0,0,2] [] [] t16460 = true := by
  dsimp only [t16460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32832_ok,t32833_ok,t32834_ok,t32835_ok,t32836_ok,t32837_ok]
  decide +kernel
def t16459 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t16459_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,6,0,0,0,2] [7] [] t16459 = true := by
  decide +kernel
def t16430 : CertTree := (.dual 25 [(1,p 0x5d13c62905922082),(1,p 0x4d13c62905922082),(1,p 0x4d13462905922082),(2,p 0x44f34629048a1082)] [])
theorem t16430_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,0,5,7,4,2] [] [] t16430 = true := by
  decide +kernel
def t16429 : CertTree := (.branch false t32760 [(1,t32761),(2,t32762),(4,t32763),(5,t32764),(8,t32765)])
theorem t16429_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,7,5,0,4,2] [] [] t16429 = true := by
  dsimp only [t16429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32760_ok,t32761_ok,t32762_ok,t32763_ok,t32764_ok,t32765_ok]
  decide +kernel
def t16428 : CertTree := (.branch false t32754 [(1,t32755),(2,t32756),(4,t32757),(6,t32758),(8,t32759)])
theorem t16428_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,0,5,0,4,2] [] [] t16428 = true := by
  dsimp only [t16428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32754_ok,t32755_ok,t32756_ok,t32757_ok,t32758_ok,t32759_ok]
  decide +kernel
def t16427 : CertTree := (.branch false t32748 [(1,t32749),(2,t32750),(5,t32751),(6,t32752),(8,t32753)])
theorem t16427_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,0,5,0,4,2] [] [] t16427 = true := by
  dsimp only [t16427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32748_ok,t32749_ok,t32750_ok,t32751_ok,t32752_ok,t32753_ok]
  decide +kernel
def t16426 : CertTree := (.branch false t32742 [(1,t32743),(4,t32744),(5,t32745),(6,t32746),(8,t32747)])
theorem t16426_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,0,5,0,4,2] [] [] t16426 = true := by
  dsimp only [t16426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32742_ok,t32743_ok,t32744_ok,t32745_ok,t32746_ok,t32747_ok]
  decide +kernel
end Pure12L85
