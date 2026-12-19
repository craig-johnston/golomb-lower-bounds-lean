import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211229 : CertTree := (.conflictDup 2 4 8 11)
theorem t211229_ok : checkTreeNode 12 85 20 [1,10,3,19,5,7,8,9,16,2,4] [] [] t211229 = true := by
  decide +kernel
def t211228 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211228_ok : checkTreeNode 12 85 20 [1,10,3,0,5,7,8,9,16,2,4] [19] [] t211228 = true := by
  decide +kernel
def t211148 : CertTree := (.branch false t211228 [(3,t211229)])
theorem t211148_ok : checkTreeNode 12 85 19 [1,10,3,0,5,7,8,9,16,2,4] [] [] t211148 = true := by
  dsimp only [t211148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211228_ok,t211229_ok]
  decide +kernel
def t210969 : CertTree := (.advance 8 10 t211148)
theorem t210969_ok : checkTreeNode 12 85 18 [1,10,3,0,5,7,8,9,16,2,4] [] [] t210969 = true := by
  dsimp only [t210969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211148_ok]
  decide +kernel
def t210368 : CertTree := (.advance 6 8 t210969)
theorem t210368_ok : checkTreeNode 12 85 17 [1,10,3,0,5,7,8,9,16,2,4] [] [] t210368 = true := by
  dsimp only [t210368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210969_ok]
  decide +kernel
def t210367 : CertTree := (.conflictDup 2 5 5 8)
theorem t210367_ok : checkTreeNode 12 85 17 [1,10,3,16,5,7,8,9,0,2,4] [] [] t210367 = true := by
  decide +kernel
def t210366 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210366_ok : checkTreeNode 12 85 17 [1,10,3,0,5,7,8,9,0,2,4] [16] [] t210366 = true := by
  decide +kernel
def t208751 : CertTree := (.conflictDup 4 7 8 11)
theorem t208751_ok : checkTreeNode 12 85 16 [1,10,3,0,5,7,9,8,15,2,4] [] [] t208751 = true := by
  decide +kernel
def t208750 : CertTree := (.conflictDup 0 4 4 8)
theorem t208750_ok : checkTreeNode 12 85 16 [1,10,3,15,5,7,9,8,0,2,4] [] [] t208750 = true := by
  decide +kernel
def t208749 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208749_ok : checkTreeNode 12 85 16 [1,10,3,0,5,7,9,8,0,2,4] [15] [] t208749 = true := by
  decide +kernel
def t208748 : CertTree := (.branch false t210366 [(3,t210367),(8,t210368)])
theorem t208748_ok : checkTreeNode 12 85 16 [1,10,3,0,5,7,8,9,0,2,4] [] [] t208748 = true := by
  dsimp only [t208748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210366_ok,t210367_ok,t210368_ok]
  decide +kernel
def t203267 : CertTree := (.conflictDup 4 6 8 10)
theorem t203267_ok : checkTreeNode 12 85 15 [1,9,3,0,5,11,8,7,14,2,4] [] [] t203267 = true := by
  decide +kernel
def t203266 : CertTree := (.conflictDup 1 4 5 8)
theorem t203266_ok : checkTreeNode 12 85 15 [1,9,3,14,5,11,8,7,0,2,4] [] [] t203266 = true := by
  decide +kernel
def t203265 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203265_ok : checkTreeNode 12 85 15 [1,9,3,0,5,11,8,7,0,2,4] [14] [] t203265 = true := by
  decide +kernel
def t203264 : CertTree := (.conflictDup 4 6 8 11)
theorem t203264_ok : checkTreeNode 12 85 15 [1,8,3,0,5,14,10,7,13,2,4] [] [] t203264 = true := by
  decide +kernel
def t203263 : CertTree := (.conflictDup 3 5 8 11)
theorem t203263_ok : checkTreeNode 12 85 15 [1,8,3,14,5,0,10,7,13,2,4] [] [] t203263 = true := by
  decide +kernel
def t203262 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203262_ok : checkTreeNode 12 85 15 [1,8,3,0,5,0,10,7,13,2,4] [14] [] t203262 = true := by
  decide +kernel
def t203261 : CertTree := (.conflictDup 5 7 7 10)
theorem t203261_ok : checkTreeNode 12 85 15 [1,8,3,0,5,13,10,7,14,2,4] [] [] t203261 = true := by
  decide +kernel
def t203260 : CertTree := (.conflictDup 2 4 6 8)
theorem t203260_ok : checkTreeNode 12 85 15 [1,8,3,14,5,13,10,7,0,2,4] [] [] t203260 = true := by
  decide +kernel
def t203259 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203259_ok : checkTreeNode 12 85 15 [1,8,3,0,5,13,10,7,0,2,4] [14] [] t203259 = true := by
  decide +kernel
def t203258 : CertTree := (.conflictDup 6 8 8 11)
theorem t203258_ok : checkTreeNode 12 85 15 [1,8,3,0,5,10,13,7,14,2,4] [] [] t203258 = true := by
  decide +kernel
def t203257 : CertTree := (.conflictDup 1 5 5 8)
theorem t203257_ok : checkTreeNode 12 85 15 [1,8,3,14,5,10,13,7,0,2,4] [] [] t203257 = true := by
  decide +kernel
def t203256 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203256_ok : checkTreeNode 12 85 15 [1,8,3,0,5,10,13,7,0,2,4] [14] [] t203256 = true := by
  decide +kernel
def t203255 : CertTree := (.conflictDup 4 6 8 10)
theorem t203255_ok : checkTreeNode 12 85 15 [1,9,3,0,5,11,7,8,14,2,4] [] [] t203255 = true := by
  decide +kernel
def t203254 : CertTree := (.conflictDup 1 4 5 8)
theorem t203254_ok : checkTreeNode 12 85 15 [1,9,3,14,5,11,7,8,0,2,4] [] [] t203254 = true := by
  decide +kernel
def t203253 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203253_ok : checkTreeNode 12 85 15 [1,9,3,0,5,11,7,8,0,2,4] [14] [] t203253 = true := by
  decide +kernel
def t203252 : CertTree := (.conflictDup 4 6 8 11)
theorem t203252_ok : checkTreeNode 12 85 15 [1,8,3,0,5,14,7,10,13,2,4] [] [] t203252 = true := by
  decide +kernel
def t203251 : CertTree := (.conflictDup 3 5 8 11)
theorem t203251_ok : checkTreeNode 12 85 15 [1,8,3,14,5,0,7,10,13,2,4] [] [] t203251 = true := by
  decide +kernel
def t203250 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203250_ok : checkTreeNode 12 85 15 [1,8,3,0,5,0,7,10,13,2,4] [14] [] t203250 = true := by
  decide +kernel
def t203249 : CertTree := (.conflictDup 5 7 8 11)
theorem t203249_ok : checkTreeNode 12 85 15 [1,8,3,0,5,13,7,10,14,2,4] [] [] t203249 = true := by
  decide +kernel
def t203248 : CertTree := (.conflictDup 2 4 6 8)
theorem t203248_ok : checkTreeNode 12 85 15 [1,8,3,14,5,13,7,10,0,2,4] [] [] t203248 = true := by
  decide +kernel
def t203247 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203247_ok : checkTreeNode 12 85 15 [1,8,3,0,5,13,7,10,0,2,4] [14] [] t203247 = true := by
  decide +kernel
def t203246 : CertTree := (.conflictDup 2 4 8 10)
theorem t203246_ok : checkTreeNode 12 85 15 [1,8,3,13,5,0,7,10,14,2,4] [] [] t203246 = true := by
  decide +kernel
def t203245 : CertTree := (.conflictDup 2 5 5 7)
theorem t203245_ok : checkTreeNode 12 85 15 [1,8,3,13,5,14,7,10,0,2,4] [] [] t203245 = true := by
  decide +kernel
def t203244 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203244_ok : checkTreeNode 12 85 15 [1,8,3,13,5,0,7,10,0,2,4] [14] [] t203244 = true := by
  decide +kernel
def t203243 : CertTree := (.branch false t208749 [(3,t208750),(8,t208751)])
theorem t203243_ok : checkTreeNode 12 85 15 [1,10,3,0,5,7,9,8,0,2,4] [] [] t203243 = true := by
  dsimp only [t203243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208749_ok,t208750_ok,t208751_ok]
  decide +kernel
def t203242 : CertTree := (.advance 5 7 t208748)
theorem t203242_ok : checkTreeNode 12 85 15 [1,10,3,0,5,7,8,9,0,2,4] [] [] t203242 = true := by
  dsimp only [t203242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208748_ok]
  decide +kernel
def t190491 : CertTree := (.branch false t203265 [(3,t203266),(8,t203267)])
theorem t190491_ok : checkTreeNode 12 85 14 [1,9,3,0,5,11,8,7,0,2,4] [] [] t190491 = true := by
  dsimp only [t190491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203265_ok,t203266_ok,t203267_ok]
  decide +kernel
def t190490 : CertTree := (.branch false t203262 [(3,t203263),(5,t203264)])
theorem t190490_ok : checkTreeNode 12 85 14 [1,8,3,0,5,0,10,7,13,2,4] [] [] t190490 = true := by
  dsimp only [t190490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203262_ok,t203263_ok,t203264_ok]
  decide +kernel
def t190489 : CertTree := (.branch false t203259 [(3,t203260),(8,t203261)])
theorem t190489_ok : checkTreeNode 12 85 14 [1,8,3,0,5,13,10,7,0,2,4] [] [] t190489 = true := by
  dsimp only [t190489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203259_ok,t203260_ok,t203261_ok]
  decide +kernel
def t190488 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t190488_ok : checkTreeNode 12 85 14 [1,8,3,13,5,0,10,7,0,2,4] [] [] t190488 = true := by
  decide +kernel
def t190487 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t190487_ok : checkTreeNode 12 85 14 [1,8,3,0,5,0,10,7,0,2,4] [13] [] t190487 = true := by
  decide +kernel
def t190486 : CertTree := (.conflictDup 4 6 8 10)
theorem t190486_ok : checkTreeNode 12 85 14 [1,8,3,0,5,10,0,7,13,2,4] [] [] t190486 = true := by
  decide +kernel
def t190485 : CertTree := (.branch false t203256 [(3,t203257),(8,t203258)])
theorem t190485_ok : checkTreeNode 12 85 14 [1,8,3,0,5,10,13,7,0,2,4] [] [] t190485 = true := by
  dsimp only [t190485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203256_ok,t203257_ok,t203258_ok]
  decide +kernel
def t190484 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t190484_ok : checkTreeNode 12 85 14 [1,8,3,13,5,10,0,7,0,2,4] [] [] t190484 = true := by
  decide +kernel
def t190483 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t190483_ok : checkTreeNode 12 85 14 [1,8,3,0,5,10,0,7,0,2,4] [13] [] t190483 = true := by
  decide +kernel
def t190482 : CertTree := (.branch false t203253 [(3,t203254),(8,t203255)])
theorem t190482_ok : checkTreeNode 12 85 14 [1,9,3,0,5,11,7,8,0,2,4] [] [] t190482 = true := by
  dsimp only [t190482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203253_ok,t203254_ok,t203255_ok]
  decide +kernel
def t190481 : CertTree := (.branch false t203250 [(3,t203251),(5,t203252)])
theorem t190481_ok : checkTreeNode 12 85 14 [1,8,3,0,5,0,7,10,13,2,4] [] [] t190481 = true := by
  dsimp only [t190481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203250_ok,t203251_ok,t203252_ok]
  decide +kernel
def t190480 : CertTree := (.branch false t203247 [(3,t203248),(8,t203249)])
theorem t190480_ok : checkTreeNode 12 85 14 [1,8,3,0,5,13,7,10,0,2,4] [] [] t190480 = true := by
  dsimp only [t190480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203247_ok,t203248_ok,t203249_ok]
  decide +kernel
def t190479 : CertTree := (.branch false t203244 [(5,t203245),(8,t203246)])
theorem t190479_ok : checkTreeNode 12 85 14 [1,8,3,13,5,0,7,10,0,2,4] [] [] t190479 = true := by
  dsimp only [t190479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203244_ok,t203245_ok,t203246_ok]
  decide +kernel
def t190478 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t190478_ok : checkTreeNode 12 85 14 [1,8,3,0,5,0,7,10,0,2,4] [13] [] t190478 = true := by
  decide +kernel
def t190477 : CertTree := (.advance 0 3 t203243)
theorem t190477_ok : checkTreeNode 12 85 14 [1,10,3,0,5,7,9,8,0,2,4] [] [] t190477 = true := by
  dsimp only [t190477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203243_ok]
  decide +kernel
def t190476 : CertTree := (.advance 0 3 t203242)
theorem t190476_ok : checkTreeNode 12 85 14 [1,10,3,0,5,7,8,9,0,2,4] [] [] t190476 = true := by
  dsimp only [t190476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203242_ok]
  decide +kernel
def t165167 : CertTree := (.advance 0 3 t190491)
theorem t165167_ok : checkTreeNode 12 85 13 [1,9,3,0,5,11,8,7,0,2,4] [] [] t165167 = true := by
  dsimp only [t165167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190491_ok]
  decide +kernel
def t165166 : CertTree := (.branch false t190487 [(3,t190488),(5,t190489),(8,t190490)])
theorem t165166_ok : checkTreeNode 12 85 13 [1,8,3,0,5,0,10,7,0,2,4] [] [] t165166 = true := by
  dsimp only [t165166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190487_ok,t190488_ok,t190489_ok,t190490_ok]
  decide +kernel
def t165165 : CertTree := (.branch false t190483 [(3,t190484),(6,t190485),(8,t190486)])
theorem t165165_ok : checkTreeNode 12 85 13 [1,8,3,0,5,10,0,7,0,2,4] [] [] t165165 = true := by
  dsimp only [t165165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190483_ok,t190484_ok,t190485_ok,t190486_ok]
  decide +kernel
def t165164 : CertTree := (.advance 0 3 t190482)
theorem t165164_ok : checkTreeNode 12 85 13 [1,9,3,0,5,11,7,8,0,2,4] [] [] t165164 = true := by
  dsimp only [t165164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190482_ok]
  decide +kernel
def t165163 : CertTree := (.branch false t190478 [(3,t190479),(5,t190480),(8,t190481)])
theorem t165163_ok : checkTreeNode 12 85 13 [1,8,3,0,5,0,7,10,0,2,4] [] [] t165163 = true := by
  dsimp only [t165163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190478_ok,t190479_ok,t190480_ok,t190481_ok]
  decide +kernel
def t165162 : CertTree := (.advance 1 3 t190477)
theorem t165162_ok : checkTreeNode 12 85 13 [1,10,3,0,5,7,9,8,0,2,4] [] [] t165162 = true := by
  dsimp only [t165162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190477_ok]
  decide +kernel
def t165161 : CertTree := (.advance 1 3 t190476)
theorem t165161_ok : checkTreeNode 12 85 13 [1,10,3,0,5,7,8,9,0,2,4] [] [] t165161 = true := by
  dsimp only [t165161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190476_ok]
  decide +kernel
def t128364 : CertTree := (.conflictDup 0 3 8 10)
theorem t128364_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,8,7,11,2,4] [] [] t128364 = true := by
  decide +kernel
def t128363 : CertTree := (.advance 1 3 t165167)
theorem t128363_ok : checkTreeNode 12 85 12 [1,9,3,0,5,11,8,7,0,2,4] [] [] t128363 = true := by
  dsimp only [t128363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165167_ok]
  decide +kernel
def t128362 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t128362_ok : checkTreeNode 12 85 12 [1,9,3,11,5,0,8,7,0,2,4] [] [] t128362 = true := by
  decide +kernel
def t128361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128361_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,8,7,0,2,4] [11] [] t128361 = true := by
  decide +kernel
def t128360 : CertTree := (.advance 0 3 t165166)
theorem t128360_ok : checkTreeNode 12 85 12 [1,8,3,0,5,0,10,7,0,2,4] [] [] t128360 = true := by
  dsimp only [t128360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165166_ok]
  decide +kernel
def t128359 : CertTree := (.advance 0 3 t165165)
theorem t128359_ok : checkTreeNode 12 85 12 [1,8,3,0,5,10,0,7,0,2,4] [] [] t128359 = true := by
  dsimp only [t128359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165165_ok]
  decide +kernel
def t128358 : CertTree := (.conflictDup 0 3 8 10)
theorem t128358_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,7,8,11,2,4] [] [] t128358 = true := by
  decide +kernel
def t128357 : CertTree := (.advance 1 3 t165164)
theorem t128357_ok : checkTreeNode 12 85 12 [1,9,3,0,5,11,7,8,0,2,4] [] [] t128357 = true := by
  dsimp only [t128357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165164_ok]
  decide +kernel
def t128356 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t128356_ok : checkTreeNode 12 85 12 [1,9,3,11,5,0,7,8,0,2,4] [] [] t128356 = true := by
  decide +kernel
def t128355 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128355_ok : checkTreeNode 12 85 12 [1,9,3,0,5,0,7,8,0,2,4] [11] [] t128355 = true := by
  decide +kernel
def t128354 : CertTree := (.advance 0 3 t165163)
theorem t128354_ok : checkTreeNode 12 85 12 [1,8,3,0,5,0,7,10,0,2,4] [] [] t128354 = true := by
  dsimp only [t128354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165163_ok]
  decide +kernel
def t128353 : CertTree := (.advance 4 6 t165162)
theorem t128353_ok : checkTreeNode 12 85 12 [1,10,3,0,5,7,9,8,0,2,4] [] [] t128353 = true := by
  dsimp only [t128353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165162_ok]
  decide +kernel
def t128352 : CertTree := (.advance 4 6 t165161)
theorem t128352_ok : checkTreeNode 12 85 12 [1,10,3,0,5,7,8,9,0,2,4] [] [] t128352 = true := by
  dsimp only [t128352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165161_ok]
  decide +kernel
def t90969 : CertTree := (.conflictDup 5 7 7 9)
theorem t90969_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,8,7,10,2,4] [] [] t90969 = true := by
  decide +kernel
def t90968 : CertTree := (.conflictDup 3 5 6 8)
theorem t90968_ok : checkTreeNode 12 85 11 [1,0,3,10,5,9,8,7,0,2,4] [] [] t90968 = true := by
  decide +kernel
def t90967 : CertTree := (.conflictDup 0 3 4 6)
theorem t90967_ok : checkTreeNode 12 85 11 [1,10,3,0,5,9,8,7,0,2,4] [] [] t90967 = true := by
  decide +kernel
def t90966 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90966_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,8,7,0,2,4] [10] [] t90966 = true := by
  decide +kernel
def t90965 : CertTree := (.branch false t128361 [(3,t128362),(5,t128363),(8,t128364)])
theorem t90965_ok : checkTreeNode 12 85 11 [1,9,3,0,5,0,8,7,0,2,4] [] [] t90965 = true := by
  dsimp only [t90965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128361_ok,t128362_ok,t128363_ok,t128364_ok]
  decide +kernel
def t90964 : CertTree := (.conflictDup 6 8 8 11)
theorem t90964_ok : checkTreeNode 12 85 11 [1,0,3,0,5,8,9,7,10,2,4] [] [] t90964 = true := by
  decide +kernel
def t90963 : CertTree := (.conflictDup 2 4 4 6)
theorem t90963_ok : checkTreeNode 12 85 11 [1,0,3,10,5,8,9,7,0,2,4] [] [] t90963 = true := by
  decide +kernel
def t90962 : CertTree := (.conflictDup 1 3 4 6)
theorem t90962_ok : checkTreeNode 12 85 11 [1,10,3,0,5,8,9,7,0,2,4] [] [] t90962 = true := by
  decide +kernel
def t90961 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90961_ok : checkTreeNode 12 85 11 [1,0,3,0,5,8,9,7,0,2,4] [10] [] t90961 = true := by
  decide +kernel
def t90960 : CertTree := (.conflictDup 0 3 8 10)
theorem t90960_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,0,7,10,2,4] [] [] t90960 = true := by
  decide +kernel
def t90959 : CertTree := (.advance 1 3 t128360)
theorem t90959_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,10,7,0,2,4] [] [] t90959 = true := by
  dsimp only [t90959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128360_ok]
  decide +kernel
def t90958 : CertTree := (.advance 1 3 t128359)
theorem t90958_ok : checkTreeNode 12 85 11 [1,8,3,0,5,10,0,7,0,2,4] [] [] t90958 = true := by
  dsimp only [t90958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128359_ok]
  decide +kernel
def t90957 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t90957_ok : checkTreeNode 12 85 11 [1,8,3,10,5,0,0,7,0,2,4] [] [] t90957 = true := by
  decide +kernel
def t90956 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t90956_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,0,7,0,2,4] [10] [] t90956 = true := by
  decide +kernel
def t90955 : CertTree := (.conflictDup 5 7 8 11)
theorem t90955_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,7,8,10,2,4] [] [] t90955 = true := by
  decide +kernel
def t90954 : CertTree := (.conflictDup 3 5 6 8)
theorem t90954_ok : checkTreeNode 12 85 11 [1,0,3,10,5,9,7,8,0,2,4] [] [] t90954 = true := by
  decide +kernel
def t90953 : CertTree := (.conflictDup 0 3 4 6)
theorem t90953_ok : checkTreeNode 12 85 11 [1,10,3,0,5,9,7,8,0,2,4] [] [] t90953 = true := by
  decide +kernel
def t90952 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90952_ok : checkTreeNode 12 85 11 [1,0,3,0,5,9,7,8,0,2,4] [10] [] t90952 = true := by
  decide +kernel
def t90951 : CertTree := (.branch false t128355 [(3,t128356),(5,t128357),(8,t128358)])
theorem t90951_ok : checkTreeNode 12 85 11 [1,9,3,0,5,0,7,8,0,2,4] [] [] t90951 = true := by
  dsimp only [t90951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128355_ok,t128356_ok,t128357_ok,t128358_ok]
  decide +kernel
def t90950 : CertTree := (.conflictDup 6 8 8 11)
theorem t90950_ok : checkTreeNode 12 85 11 [1,0,3,0,5,8,7,9,10,2,4] [] [] t90950 = true := by
  decide +kernel
def t90949 : CertTree := (.conflictDup 3 5 5 7)
theorem t90949_ok : checkTreeNode 12 85 11 [1,0,3,10,5,8,7,9,0,2,4] [] [] t90949 = true := by
  decide +kernel
def t90948 : CertTree := (.conflictDup 1 3 4 6)
theorem t90948_ok : checkTreeNode 12 85 11 [1,10,3,0,5,8,7,9,0,2,4] [] [] t90948 = true := by
  decide +kernel
def t90947 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90947_ok : checkTreeNode 12 85 11 [1,0,3,0,5,8,7,9,0,2,4] [10] [] t90947 = true := by
  decide +kernel
def t90946 : CertTree := (.conflictDup 0 3 8 10)
theorem t90946_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,7,0,10,2,4] [] [] t90946 = true := by
  decide +kernel
def t90945 : CertTree := (.advance 1 3 t128354)
theorem t90945_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,7,10,0,2,4] [] [] t90945 = true := by
  dsimp only [t90945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128354_ok]
  decide +kernel
def t90944 : CertTree := (.dual 10000 [(3333,p 0x5d12107162106),(3334,p 0x4210)] [])
theorem t90944_ok : checkTreeNode 12 85 11 [1,8,3,0,5,10,7,0,0,2,4] [] [] t90944 = true := by
  decide +kernel
def t90943 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t90943_ok : checkTreeNode 12 85 11 [1,8,3,10,5,0,7,0,0,2,4] [] [] t90943 = true := by
  decide +kernel
def t90942 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t90942_ok : checkTreeNode 12 85 11 [1,8,3,0,5,0,7,0,0,2,4] [10] [] t90942 = true := by
  decide +kernel
def t90941 : CertTree := (.conflictDup 5 7 8 11)
theorem t90941_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,9,8,10,2,4] [] [] t90941 = true := by
  decide +kernel
def t90940 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t90940_ok : checkTreeNode 12 85 11 [1,0,3,10,5,7,9,8,0,2,4] [] [] t90940 = true := by
  decide +kernel
def t90939 : CertTree := (.advance 0 2 t128353)
theorem t90939_ok : checkTreeNode 12 85 11 [1,10,3,0,5,7,9,8,0,2,4] [] [] t90939 = true := by
  dsimp only [t90939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128353_ok]
  decide +kernel
def t90938 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90938_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,9,8,0,2,4] [10] [] t90938 = true := by
  decide +kernel
def t90937 : CertTree := (.conflictDup 4 6 8 10)
theorem t90937_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,8,9,10,2,4] [] [] t90937 = true := by
  decide +kernel
def t90936 : CertTree := (.conflictDup 3 5 5 7)
theorem t90936_ok : checkTreeNode 12 85 11 [1,0,3,10,5,7,8,9,0,2,4] [] [] t90936 = true := by
  decide +kernel
def t90935 : CertTree := (.advance 0 2 t128352)
theorem t90935_ok : checkTreeNode 12 85 11 [1,10,3,0,5,7,8,9,0,2,4] [] [] t90935 = true := by
  dsimp only [t90935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128352_ok]
  decide +kernel
def t90934 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90934_ok : checkTreeNode 12 85 11 [1,0,3,0,5,7,8,9,0,2,4] [10] [] t90934 = true := by
  decide +kernel
def t54657 : CertTree := (.conflictDup 6 8 8 11)
theorem t54657_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,8,7,9,2,4] [] [] t54657 = true := by
  decide +kernel
def t54656 : CertTree := (.branch false t90966 [(1,t90967),(3,t90968),(8,t90969)])
theorem t54656_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,8,7,0,2,4] [] [] t54656 = true := by
  dsimp only [t54656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90966_ok,t90967_ok,t90968_ok,t90969_ok]
  decide +kernel
def t54655 : CertTree := (.dual 10000 [(588,p 0x5cb4a05a4e4c8314398818c3162882),(294,p 0x5cb4a0524e448314318818c3162882),(147,p 0x16948f1cc50e1882),(368,p 0x16948d18c50e1882),(221,p 0x12948d18c50e1882)] [])
theorem t54655_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,8,7,0,2,4] [] [] t54655 = true := by
  decide +kernel
def t54654 : CertTree := (.advance 0 2 t90965)
theorem t54654_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,8,7,0,2,4] [] [] t54654 = true := by
  dsimp only [t54654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90965_ok]
  decide +kernel
def t54653 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54653_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,8,7,0,2,4] [9] [] t54653 = true := by
  decide +kernel
def t54652 : CertTree := (.dual 16 [(3,p 0x1120e60e728b14830e1882),(1,p 0xe738b14830e1882)] [])
theorem t54652_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,0,7,9,2,4] [] [] t54652 = true := by
  decide +kernel
def t54651 : CertTree := (.branch false t90961 [(1,t90962),(3,t90963),(8,t90964)])
theorem t54651_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,9,7,0,2,4] [] [] t54651 = true := by
  dsimp only [t54651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90961_ok,t90962_ok,t90963_ok,t90964_ok]
  decide +kernel
def t54650 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54650_ok : checkTreeNode 12 85 10 [1,0,3,9,5,8,0,7,0,2,4] [] [] t54650 = true := by
  decide +kernel
def t54649 : CertTree := (.conflictDup 0 3 4 6)
theorem t54649_ok : checkTreeNode 12 85 10 [1,9,3,0,5,8,0,7,0,2,4] [] [] t54649 = true := by
  decide +kernel
def t54648 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54648_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,0,7,0,2,4] [9] [] t54648 = true := by
  decide +kernel
def t54647 : CertTree := (.branch false t90956 [(3,t90957),(5,t90958),(6,t90959),(8,t90960)])
theorem t54647_ok : checkTreeNode 12 85 10 [1,8,3,0,5,0,0,7,0,2,4] [] [] t54647 = true := by
  dsimp only [t54647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90956_ok,t90957_ok,t90958_ok,t90959_ok,t90960_ok]
  decide +kernel
def t54646 : CertTree := (.conflictDup 6 8 8 11)
theorem t54646_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,8,9,2,4] [] [] t54646 = true := by
  decide +kernel
def t54645 : CertTree := (.branch false t90952 [(1,t90953),(3,t90954),(8,t90955)])
theorem t54645_ok : checkTreeNode 12 85 10 [1,0,3,0,5,9,7,8,0,2,4] [] [] t54645 = true := by
  dsimp only [t54645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90952_ok,t90953_ok,t90954_ok,t90955_ok]
  decide +kernel
def t54644 : CertTree := (.dual 10000 [(117,p 0x5cb4a05a4e4c831439881cc3162882),(430,p 0x5cb4a05a4e4c8314398818c3162882),(117,p 0x5cb4a05a4e448314398818c3162882),(78,p 0x172d281693911cc5122082),(860,p 0x16948f18c50e1882),(195,p 0x4a521cc60e1882)] [])
theorem t54644_ok : checkTreeNode 12 85 10 [1,0,3,9,5,0,7,8,0,2,4] [] [] t54644 = true := by
  decide +kernel
def t54643 : CertTree := (.advance 0 2 t90951)
theorem t54643_ok : checkTreeNode 12 85 10 [1,9,3,0,5,0,7,8,0,2,4] [] [] t54643 = true := by
  dsimp only [t54643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90951_ok]
  decide +kernel
def t54642 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54642_ok : checkTreeNode 12 85 10 [1,0,3,0,5,0,7,8,0,2,4] [9] [] t54642 = true := by
  decide +kernel
def t54641 : CertTree := (.conflictDup 5 7 8 11)
theorem t54641_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,7,0,9,2,4] [] [] t54641 = true := by
  decide +kernel
def t54640 : CertTree := (.branch false t90947 [(1,t90948),(3,t90949),(8,t90950)])
theorem t54640_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,7,9,0,2,4] [] [] t54640 = true := by
  dsimp only [t54640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90947_ok,t90948_ok,t90949_ok,t90950_ok]
  decide +kernel
def t54639 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t54639_ok : checkTreeNode 12 85 10 [1,0,3,9,5,8,7,0,0,2,4] [] [] t54639 = true := by
  decide +kernel
def t54638 : CertTree := (.conflictDup 0 3 4 6)
theorem t54638_ok : checkTreeNode 12 85 10 [1,9,3,0,5,8,7,0,0,2,4] [] [] t54638 = true := by
  decide +kernel
def t54637 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t54637_ok : checkTreeNode 12 85 10 [1,0,3,0,5,8,7,0,0,2,4] [9] [] t54637 = true := by
  decide +kernel
def t54636 : CertTree := (.branch false t90942 [(3,t90943),(5,t90944),(7,t90945),(8,t90946)])
theorem t54636_ok : checkTreeNode 12 85 10 [1,8,3,0,5,0,7,0,0,2,4] [] [] t54636 = true := by
  dsimp only [t54636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90942_ok,t90943_ok,t90944_ok,t90945_ok,t90946_ok]
  decide +kernel
def t54635 : CertTree := (.dual 16 [(3,p 0x1120e60e728b14830e1882),(1,p 0xe738b14830e1882)] [])
theorem t54635_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,0,8,9,2,4] [] [] t54635 = true := by
  decide +kernel
def t54634 : CertTree := (.branch false t90938 [(1,t90939),(3,t90940),(8,t90941)])
theorem t54634_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,9,8,0,2,4] [] [] t54634 = true := by
  dsimp only [t54634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90938_ok,t90939_ok,t90940_ok,t90941_ok]
  decide +kernel
def t54633 : CertTree := (.conflictDup 2 4 4 6)
theorem t54633_ok : checkTreeNode 12 85 10 [1,0,3,9,5,7,0,8,0,2,4] [] [] t54633 = true := by
  decide +kernel
def t54632 : CertTree := (.conflictDup 1 3 4 6)
theorem t54632_ok : checkTreeNode 12 85 10 [1,9,3,0,5,7,0,8,0,2,4] [] [] t54632 = true := by
  decide +kernel
def t54631 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54631_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,0,8,0,2,4] [9] [] t54631 = true := by
  decide +kernel
def t54630 : CertTree := (.conflictDup 5 7 8 11)
theorem t54630_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,8,0,9,2,4] [] [] t54630 = true := by
  decide +kernel
def t54629 : CertTree := (.branch false t90934 [(1,t90935),(3,t90936),(8,t90937)])
theorem t54629_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,8,9,0,2,4] [] [] t54629 = true := by
  dsimp only [t54629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90934_ok,t90935_ok,t90936_ok,t90937_ok]
  decide +kernel
def t54628 : CertTree := (.conflictDup 2 4 4 6)
theorem t54628_ok : checkTreeNode 12 85 10 [1,0,3,9,5,7,8,0,0,2,4] [] [] t54628 = true := by
  decide +kernel
def t54627 : CertTree := (.conflictDup 1 3 4 6)
theorem t54627_ok : checkTreeNode 12 85 10 [1,9,3,0,5,7,8,0,0,2,4] [] [] t54627 = true := by
  decide +kernel
def t54626 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t54626_ok : checkTreeNode 12 85 10 [1,0,3,0,5,7,8,0,0,2,4] [9] [] t54626 = true := by
  decide +kernel
def t29153 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t29153_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,0,7,8,2,4] [] [] t29153 = true := by
  decide +kernel
def t29152 : CertTree := (.branch false t54653 [(1,t54654),(3,t54655),(5,t54656),(8,t54657)])
theorem t29152_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,8,7,0,2,4] [] [] t29152 = true := by
  dsimp only [t29152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54653_ok,t54654_ok,t54655_ok,t54656_ok,t54657_ok]
  decide +kernel
def t29151 : CertTree := (.branch false t54648 [(1,t54649),(3,t54650),(6,t54651),(8,t54652)])
theorem t29151_ok : checkTreeNode 12 85 9 [1,0,3,0,5,8,0,7,0,2,4] [] [] t29151 = true := by
  dsimp only [t29151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54648_ok,t54649_ok,t54650_ok,t54651_ok,t54652_ok]
  decide +kernel
def t29150 : CertTree := (.dual 10000 [(588,p 0xb9694174c8314398818c3162882),(294,p 0xb969415448314318818c3162882),(147,p 0x5a5244f1cc50e1882),(368,p 0x5a523cd18c50e1882),(221,p 0x4a523cd18c50e1882)] [])
theorem t29150_ok : checkTreeNode 12 85 9 [1,0,3,8,5,0,0,7,0,2,4] [] [] t29150 = true := by
  decide +kernel
def t29149 : CertTree := (.advance 0 2 t54647)
theorem t29149_ok : checkTreeNode 12 85 9 [1,8,3,0,5,0,0,7,0,2,4] [] [] t29149 = true := by
  dsimp only [t29149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54647_ok]
  decide +kernel
def t29148 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29148_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,0,7,0,2,4] [8] [] t29148 = true := by
  decide +kernel
def t29147 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t29147_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,7,0,8,2,4] [] [] t29147 = true := by
  decide +kernel
def t29146 : CertTree := (.branch false t54642 [(1,t54643),(3,t54644),(5,t54645),(8,t54646)])
theorem t29146_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,7,8,0,2,4] [] [] t29146 = true := by
  dsimp only [t29146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54642_ok,t54643_ok,t54644_ok,t54645_ok,t54646_ok]
  decide +kernel
def t29145 : CertTree := (.branch false t54637 [(1,t54638),(3,t54639),(7,t54640),(8,t54641)])
theorem t29145_ok : checkTreeNode 12 85 9 [1,0,3,0,5,8,7,0,0,2,4] [] [] t29145 = true := by
  dsimp only [t29145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54637_ok,t54638_ok,t54639_ok,t54640_ok,t54641_ok]
  decide +kernel
def t29144 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t29144_ok : checkTreeNode 12 85 9 [1,0,3,8,5,0,7,0,0,2,4] [] [] t29144 = true := by
  decide +kernel
def t29143 : CertTree := (.advance 0 2 t54636)
theorem t29143_ok : checkTreeNode 12 85 9 [1,8,3,0,5,0,7,0,0,2,4] [] [] t29143 = true := by
  dsimp only [t29143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54636_ok]
  decide +kernel
def t29142 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29142_ok : checkTreeNode 12 85 9 [1,0,3,0,5,0,7,0,0,2,4] [8] [] t29142 = true := by
  decide +kernel
def t29141 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t29141_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,0,0,8,2,4] [] [] t29141 = true := by
  decide +kernel
def t29140 : CertTree := (.branch false t54631 [(1,t54632),(3,t54633),(6,t54634),(8,t54635)])
theorem t29140_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,0,8,0,2,4] [] [] t29140 = true := by
  dsimp only [t29140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54631_ok,t54632_ok,t54633_ok,t54634_ok,t54635_ok]
  decide +kernel
def t29139 : CertTree := (.branch false t54626 [(1,t54627),(3,t54628),(7,t54629),(8,t54630)])
theorem t29139_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,8,0,0,2,4] [] [] t29139 = true := by
  dsimp only [t29139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54626_ok,t54627_ok,t54628_ok,t54629_ok,t54630_ok]
  decide +kernel
def t29138 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29138_ok : checkTreeNode 12 85 9 [1,0,3,8,5,7,0,0,0,2,4] [] [] t29138 = true := by
  decide +kernel
def t29137 : CertTree := (.conflictDup 0 3 4 6)
theorem t29137_ok : checkTreeNode 12 85 9 [1,8,3,0,5,7,0,0,0,2,4] [] [] t29137 = true := by
  decide +kernel
def t29136 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29136_ok : checkTreeNode 12 85 9 [1,0,3,0,5,7,0,0,0,2,4] [8] [] t29136 = true := by
  decide +kernel
def t14832 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t14832_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,0,7,2,4] [] [] t14832 = true := by
  decide +kernel
def t14831 : CertTree := (.branch false t29148 [(1,t29149),(3,t29150),(5,t29151),(6,t29152),(8,t29153)])
theorem t14831_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,7,0,2,4] [] [] t14831 = true := by
  dsimp only [t14831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29148_ok,t29149_ok,t29150_ok,t29151_ok,t29152_ok,t29153_ok]
  decide +kernel
def t14830 : CertTree := (.branch false t29142 [(1,t29143),(3,t29144),(5,t29145),(7,t29146),(8,t29147)])
theorem t14830_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,7,0,0,2,4] [] [] t14830 = true := by
  dsimp only [t14830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29142_ok,t29143_ok,t29144_ok,t29145_ok,t29146_ok,t29147_ok]
  decide +kernel
def t14829 : CertTree := (.branch false t29136 [(1,t29137),(3,t29138),(6,t29139),(7,t29140),(8,t29141)])
theorem t14829_ok : checkTreeNode 12 85 8 [1,0,3,0,5,7,0,0,0,2,4] [] [] t14829 = true := by
  dsimp only [t14829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29136_ok,t29137_ok,t29138_ok,t29139_ok,t29140_ok,t29141_ok]
  decide +kernel
def t14828 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t14828_ok : checkTreeNode 12 85 8 [1,0,3,7,5,0,0,0,0,2,4] [] [] t14828 = true := by
  decide +kernel
def t14827 : CertTree := (.dual 2 [(1,p 0x5513c63182108),(1,p 0x113c63182108)] [])
theorem t14827_ok : checkTreeNode 12 85 8 [1,7,3,0,5,0,0,0,0,2,4] [] [] t14827 = true := by
  decide +kernel
def t14826 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t14826_ok : checkTreeNode 12 85 8 [1,0,3,0,5,0,0,0,0,2,4] [7] [] t14826 = true := by
  decide +kernel
def t6934 : CertTree := (.branch false t14826 [(1,t14827),(3,t14828),(5,t14829),(6,t14830),(7,t14831),(8,t14832)])
theorem t6934_ok : checkTreeNode 12 85 7 [1,0,3,0,5,0,0,0,0,2,4] [] [] t6934 = true := by
  dsimp only [t6934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14826_ok,t14827_ok,t14828_ok,t14829_ok,t14830_ok,t14831_ok,t14832_ok]
  decide +kernel
def t2615 : CertTree := (.advance 9 11 t6934)
theorem t2615_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,0,0,0,2,4] [] [] t2615 = true := by
  dsimp only [t2615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6934_ok]
  decide +kernel
end Pure12L85
