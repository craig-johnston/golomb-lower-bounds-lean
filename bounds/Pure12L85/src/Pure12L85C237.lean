import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210374 : CertTree := (.dual 5 [(1,p 0x2c520c2104)] [])
theorem t210374_ok : checkTreeNode 12 85 17 [1,10,3,0,9,8,7,5,16,2,4] [] [] t210374 = true := by
  decide +kernel
def t210373 : CertTree := (.conflictDup 1 4 4 8)
theorem t210373_ok : checkTreeNode 12 85 17 [1,10,3,16,9,8,7,5,0,2,4] [] [] t210373 = true := by
  decide +kernel
def t210372 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210372_ok : checkTreeNode 12 85 17 [1,10,3,0,9,8,7,5,0,2,4] [16] [] t210372 = true := by
  decide +kernel
def t210371 : CertTree := (.conflictDup 5 7 7 10)
theorem t210371_ok : checkTreeNode 12 85 17 [1,8,3,14,7,13,10,5,16,2,4] [] [] t210371 = true := by
  decide +kernel
def t210370 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210370_ok : checkTreeNode 12 85 17 [1,8,3,14,7,13,10,5,0,2,4] [16] [] t210370 = true := by
  decide +kernel
def t208759 : CertTree := (.branch false t210372 [(3,t210373),(8,t210374)])
theorem t208759_ok : checkTreeNode 12 85 16 [1,10,3,0,9,8,7,5,0,2,4] [] [] t208759 = true := by
  dsimp only [t208759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210372_ok,t210373_ok,t210374_ok]
  decide +kernel
def t208758 : CertTree := (.conflictDup 5 8 8 11)
theorem t208758_ok : checkTreeNode 12 85 16 [1,10,3,0,8,9,7,5,15,2,4] [] [] t208758 = true := by
  decide +kernel
def t208757 : CertTree := (.conflictDup 0 4 4 8)
theorem t208757_ok : checkTreeNode 12 85 16 [1,10,3,15,8,9,7,5,0,2,4] [] [] t208757 = true := by
  decide +kernel
def t208756 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208756_ok : checkTreeNode 12 85 16 [1,10,3,0,8,9,7,5,0,2,4] [15] [] t208756 = true := by
  decide +kernel
def t208755 : CertTree := (.branch false t210370 [(8,t210371)])
theorem t208755_ok : checkTreeNode 12 85 16 [1,8,3,14,7,13,10,5,0,2,4] [] [] t208755 = true := by
  dsimp only [t208755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210370_ok,t210371_ok]
  decide +kernel
def t208754 : CertTree := (.conflictDup 2 5 7 11)
theorem t208754_ok : checkTreeNode 12 85 16 [1,8,3,15,7,10,13,5,14,2,4] [] [] t208754 = true := by
  decide +kernel
def t208753 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208753_ok : checkTreeNode 12 85 16 [1,8,3,0,7,10,13,5,14,2,4] [15] [] t208753 = true := by
  decide +kernel
def t203299 : CertTree := (.advance 5 7 t208759)
theorem t203299_ok : checkTreeNode 12 85 15 [1,10,3,0,9,8,7,5,0,2,4] [] [] t203299 = true := by
  dsimp only [t203299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208759_ok]
  decide +kernel
def t203298 : CertTree := (.branch false t208756 [(3,t208757),(8,t208758)])
theorem t203298_ok : checkTreeNode 12 85 15 [1,10,3,0,8,9,7,5,0,2,4] [] [] t203298 = true := by
  dsimp only [t203298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208756_ok,t208757_ok,t208758_ok]
  decide +kernel
def t203297 : CertTree := (.conflictDup 6 8 8 10)
theorem t203297_ok : checkTreeNode 12 85 15 [1,9,3,0,8,7,11,5,14,2,4] [] [] t203297 = true := by
  decide +kernel
def t203296 : CertTree := (.conflictDup 1 4 4 7)
theorem t203296_ok : checkTreeNode 12 85 15 [1,9,3,14,8,7,11,5,0,2,4] [] [] t203296 = true := by
  decide +kernel
def t203295 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203295_ok : checkTreeNode 12 85 15 [1,9,3,0,8,7,11,5,0,2,4] [14] [] t203295 = true := by
  decide +kernel
def t203294 : CertTree := (.conflictDup 4 6 8 11)
theorem t203294_ok : checkTreeNode 12 85 15 [1,8,3,0,13,7,10,5,14,2,4] [] [] t203294 = true := by
  decide +kernel
def t203293 : CertTree := (.conflictDup 2 4 5 7)
theorem t203293_ok : checkTreeNode 12 85 15 [1,8,3,14,13,7,10,5,0,2,4] [] [] t203293 = true := by
  decide +kernel
def t203292 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203292_ok : checkTreeNode 12 85 15 [1,8,3,0,13,7,10,5,0,2,4] [14] [] t203292 = true := by
  decide +kernel
def t203291 : CertTree := (.conflictDup 5 7 8 11)
theorem t203291_ok : checkTreeNode 12 85 15 [1,8,3,0,10,7,13,5,14,2,4] [] [] t203291 = true := by
  decide +kernel
def t203290 : CertTree := (.conflictDup 1 4 5 8)
theorem t203290_ok : checkTreeNode 12 85 15 [1,8,3,14,10,7,13,5,0,2,4] [] [] t203290 = true := by
  decide +kernel
def t203289 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203289_ok : checkTreeNode 12 85 15 [1,8,3,0,10,7,13,5,0,2,4] [14] [] t203289 = true := by
  decide +kernel
def t203288 : CertTree := (.conflictDup 2 4 8 10)
theorem t203288_ok : checkTreeNode 12 85 15 [1,8,3,13,10,7,0,5,14,2,4] [] [] t203288 = true := by
  decide +kernel
def t203287 : CertTree := (.conflictDup 2 5 5 8)
theorem t203287_ok : checkTreeNode 12 85 15 [1,8,3,13,10,7,14,5,0,2,4] [] [] t203287 = true := by
  decide +kernel
def t203286 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203286_ok : checkTreeNode 12 85 15 [1,8,3,13,10,7,0,5,0,2,4] [14] [] t203286 = true := by
  decide +kernel
def t203285 : CertTree := (.conflictDup 6 8 8 10)
theorem t203285_ok : checkTreeNode 12 85 15 [1,9,3,0,7,8,11,5,14,2,4] [] [] t203285 = true := by
  decide +kernel
def t203284 : CertTree := (.conflictDup 2 5 5 8)
theorem t203284_ok : checkTreeNode 12 85 15 [1,9,3,14,7,8,11,5,0,2,4] [] [] t203284 = true := by
  decide +kernel
def t203283 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203283_ok : checkTreeNode 12 85 15 [1,9,3,0,7,8,11,5,0,2,4] [14] [] t203283 = true := by
  decide +kernel
def t203282 : CertTree := (.conflictDup 4 6 8 11)
theorem t203282_ok : checkTreeNode 12 85 15 [1,8,3,0,7,13,10,5,14,2,4] [] [] t203282 = true := by
  decide +kernel
def t203281 : CertTree := (.advance 6 8 t208755)
theorem t203281_ok : checkTreeNode 12 85 15 [1,8,3,14,7,13,10,5,0,2,4] [] [] t203281 = true := by
  dsimp only [t203281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208755_ok]
  decide +kernel
def t203280 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203280_ok : checkTreeNode 12 85 15 [1,8,3,0,7,13,10,5,0,2,4] [14] [] t203280 = true := by
  decide +kernel
def t203279 : CertTree := (.branch false t208753 [(3,t208754)])
theorem t203279_ok : checkTreeNode 12 85 15 [1,8,3,0,7,10,13,5,14,2,4] [] [] t203279 = true := by
  dsimp only [t203279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208753_ok,t208754_ok]
  decide +kernel
def t203278 : CertTree := (.conflictDup 2 4 4 6)
theorem t203278_ok : checkTreeNode 12 85 15 [1,8,3,14,7,10,13,5,0,2,4] [] [] t203278 = true := by
  decide +kernel
def t203277 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203277_ok : checkTreeNode 12 85 15 [1,8,3,0,7,10,13,5,0,2,4] [14] [] t203277 = true := by
  decide +kernel
def t190519 : CertTree := (.advance 0 3 t203299)
theorem t190519_ok : checkTreeNode 12 85 14 [1,10,3,0,9,8,7,5,0,2,4] [] [] t190519 = true := by
  dsimp only [t190519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203299_ok]
  decide +kernel
def t190518 : CertTree := (.advance 0 3 t203298)
theorem t190518_ok : checkTreeNode 12 85 14 [1,10,3,0,8,9,7,5,0,2,4] [] [] t190518 = true := by
  dsimp only [t190518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203298_ok]
  decide +kernel
def t190517 : CertTree := (.branch false t203295 [(3,t203296),(8,t203297)])
theorem t190517_ok : checkTreeNode 12 85 14 [1,9,3,0,8,7,11,5,0,2,4] [] [] t190517 = true := by
  dsimp only [t190517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203295_ok,t203296_ok,t203297_ok]
  decide +kernel
def t190516 : CertTree := (.conflictDup 6 8 8 10)
theorem t190516_ok : checkTreeNode 12 85 14 [1,8,3,0,0,7,10,5,13,2,4] [] [] t190516 = true := by
  decide +kernel
def t190515 : CertTree := (.branch false t203292 [(3,t203293),(8,t203294)])
theorem t190515_ok : checkTreeNode 12 85 14 [1,8,3,0,13,7,10,5,0,2,4] [] [] t190515 = true := by
  dsimp only [t190515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203292_ok,t203293_ok,t203294_ok]
  decide +kernel
def t190514 : CertTree := (.dual 2 [(1,p 0xa4a4294a)] [])
theorem t190514_ok : checkTreeNode 12 85 14 [1,8,3,13,0,7,10,5,0,2,4] [] [] t190514 = true := by
  decide +kernel
def t190513 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t190513_ok : checkTreeNode 12 85 14 [1,8,3,0,0,7,10,5,0,2,4] [13] [] t190513 = true := by
  decide +kernel
def t190512 : CertTree := (.dual 10001 [(1667,p 0x44839858841842082102),(1666,p 0x839c2108)] [])
theorem t190512_ok : checkTreeNode 12 85 14 [1,8,3,0,10,7,0,5,13,2,4] [] [] t190512 = true := by
  decide +kernel
def t190511 : CertTree := (.branch false t203289 [(3,t203290),(8,t203291)])
theorem t190511_ok : checkTreeNode 12 85 14 [1,8,3,0,10,7,13,5,0,2,4] [] [] t190511 = true := by
  dsimp only [t190511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203289_ok,t203290_ok,t203291_ok]
  decide +kernel
def t190510 : CertTree := (.branch false t203286 [(6,t203287),(8,t203288)])
theorem t190510_ok : checkTreeNode 12 85 14 [1,8,3,13,10,7,0,5,0,2,4] [] [] t190510 = true := by
  dsimp only [t190510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203286_ok,t203287_ok,t203288_ok]
  decide +kernel
def t190509 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t190509_ok : checkTreeNode 12 85 14 [1,8,3,0,10,7,0,5,0,2,4] [13] [] t190509 = true := by
  decide +kernel
def t190508 : CertTree := (.branch false t203283 [(3,t203284),(8,t203285)])
theorem t190508_ok : checkTreeNode 12 85 14 [1,9,3,0,7,8,11,5,0,2,4] [] [] t190508 = true := by
  dsimp only [t190508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203283_ok,t203284_ok,t203285_ok]
  decide +kernel
def t190507 : CertTree := (.conflictDup 6 8 8 10)
theorem t190507_ok : checkTreeNode 12 85 14 [1,8,3,0,7,0,10,5,13,2,4] [] [] t190507 = true := by
  decide +kernel
def t190506 : CertTree := (.branch false t203280 [(3,t203281),(8,t203282)])
theorem t190506_ok : checkTreeNode 12 85 14 [1,8,3,0,7,13,10,5,0,2,4] [] [] t190506 = true := by
  dsimp only [t190506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203280_ok,t203281_ok,t203282_ok]
  decide +kernel
def t190505 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t190505_ok : checkTreeNode 12 85 14 [1,8,3,13,7,0,10,5,0,2,4] [] [] t190505 = true := by
  decide +kernel
def t190504 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t190504_ok : checkTreeNode 12 85 14 [1,8,3,0,7,0,10,5,0,2,4] [13] [] t190504 = true := by
  decide +kernel
def t190503 : CertTree := (.dual 10000 [(769,p 0x44839868a41842082102),(2308,p 0x111ce6122106)] [])
theorem t190503_ok : checkTreeNode 12 85 14 [1,8,3,0,7,10,0,5,13,2,4] [] [] t190503 = true := by
  decide +kernel
def t190502 : CertTree := (.branch false t203277 [(3,t203278),(8,t203279)])
theorem t190502_ok : checkTreeNode 12 85 14 [1,8,3,0,7,10,13,5,0,2,4] [] [] t190502 = true := by
  dsimp only [t190502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203277_ok,t203278_ok,t203279_ok]
  decide +kernel
def t190501 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t190501_ok : checkTreeNode 12 85 14 [1,8,3,13,7,10,0,5,0,2,4] [] [] t190501 = true := by
  decide +kernel
def t190500 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t190500_ok : checkTreeNode 12 85 14 [1,8,3,0,7,10,0,5,0,2,4] [13] [] t190500 = true := by
  decide +kernel
def t165177 : CertTree := (.advance 1 3 t190519)
theorem t165177_ok : checkTreeNode 12 85 13 [1,10,3,0,9,8,7,5,0,2,4] [] [] t165177 = true := by
  dsimp only [t165177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190519_ok]
  decide +kernel
def t165176 : CertTree := (.advance 1 3 t190518)
theorem t165176_ok : checkTreeNode 12 85 13 [1,10,3,0,8,9,7,5,0,2,4] [] [] t165176 = true := by
  dsimp only [t165176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190518_ok]
  decide +kernel
def t165175 : CertTree := (.advance 0 3 t190517)
theorem t165175_ok : checkTreeNode 12 85 13 [1,9,3,0,8,7,11,5,0,2,4] [] [] t165175 = true := by
  dsimp only [t165175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190517_ok]
  decide +kernel
def t165174 : CertTree := (.branch false t190513 [(3,t190514),(4,t190515),(8,t190516)])
theorem t165174_ok : checkTreeNode 12 85 13 [1,8,3,0,0,7,10,5,0,2,4] [] [] t165174 = true := by
  dsimp only [t165174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190513_ok,t190514_ok,t190515_ok,t190516_ok]
  decide +kernel
def t165173 : CertTree := (.branch false t190509 [(3,t190510),(6,t190511),(8,t190512)])
theorem t165173_ok : checkTreeNode 12 85 13 [1,8,3,0,10,7,0,5,0,2,4] [] [] t165173 = true := by
  dsimp only [t165173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190509_ok,t190510_ok,t190511_ok,t190512_ok]
  decide +kernel
def t165172 : CertTree := (.advance 0 3 t190508)
theorem t165172_ok : checkTreeNode 12 85 13 [1,9,3,0,7,8,11,5,0,2,4] [] [] t165172 = true := by
  dsimp only [t165172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190508_ok]
  decide +kernel
def t165171 : CertTree := (.branch false t190504 [(3,t190505),(5,t190506),(8,t190507)])
theorem t165171_ok : checkTreeNode 12 85 13 [1,8,3,0,7,0,10,5,0,2,4] [] [] t165171 = true := by
  dsimp only [t165171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190504_ok,t190505_ok,t190506_ok,t190507_ok]
  decide +kernel
def t165170 : CertTree := (.branch false t190500 [(3,t190501),(6,t190502),(8,t190503)])
theorem t165170_ok : checkTreeNode 12 85 13 [1,8,3,0,7,10,0,5,0,2,4] [] [] t165170 = true := by
  dsimp only [t165170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190500_ok,t190501_ok,t190502_ok,t190503_ok]
  decide +kernel
def t128396 : CertTree := (.advance 6 8 t165177)
theorem t128396_ok : checkTreeNode 12 85 12 [1,10,3,0,9,8,7,5,0,2,4] [] [] t128396 = true := by
  dsimp only [t128396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165177_ok]
  decide +kernel
def t128395 : CertTree := (.advance 6 8 t165176)
theorem t128395_ok : checkTreeNode 12 85 12 [1,10,3,0,8,9,7,5,0,2,4] [] [] t128395 = true := by
  dsimp only [t128395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165176_ok]
  decide +kernel
def t128394 : CertTree := (.conflictDup 0 3 8 10)
theorem t128394_ok : checkTreeNode 12 85 12 [1,9,3,0,8,7,0,5,11,2,4] [] [] t128394 = true := by
  decide +kernel
def t128393 : CertTree := (.advance 1 3 t165175)
theorem t128393_ok : checkTreeNode 12 85 12 [1,9,3,0,8,7,11,5,0,2,4] [] [] t128393 = true := by
  dsimp only [t128393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165175_ok]
  decide +kernel
def t128392 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t128392_ok : checkTreeNode 12 85 12 [1,9,3,11,8,7,0,5,0,2,4] [] [] t128392 = true := by
  decide +kernel
def t128391 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128391_ok : checkTreeNode 12 85 12 [1,9,3,0,8,7,0,5,0,2,4] [11] [] t128391 = true := by
  decide +kernel
def t128390 : CertTree := (.advance 0 3 t165174)
theorem t128390_ok : checkTreeNode 12 85 12 [1,8,3,0,0,7,10,5,0,2,4] [] [] t128390 = true := by
  dsimp only [t128390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165174_ok]
  decide +kernel
def t128389 : CertTree := (.advance 0 3 t165173)
theorem t128389_ok : checkTreeNode 12 85 12 [1,8,3,0,10,7,0,5,0,2,4] [] [] t128389 = true := by
  dsimp only [t128389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165173_ok]
  decide +kernel
def t128388 : CertTree := (.conflictDup 0 3 8 10)
theorem t128388_ok : checkTreeNode 12 85 12 [1,9,3,0,7,8,0,5,11,2,4] [] [] t128388 = true := by
  decide +kernel
def t128387 : CertTree := (.advance 1 3 t165172)
theorem t128387_ok : checkTreeNode 12 85 12 [1,9,3,0,7,8,11,5,0,2,4] [] [] t128387 = true := by
  dsimp only [t128387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165172_ok]
  decide +kernel
def t128386 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t128386_ok : checkTreeNode 12 85 12 [1,9,3,11,7,8,0,5,0,2,4] [] [] t128386 = true := by
  decide +kernel
def t128385 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128385_ok : checkTreeNode 12 85 12 [1,9,3,0,7,8,0,5,0,2,4] [11] [] t128385 = true := by
  decide +kernel
def t128384 : CertTree := (.advance 0 3 t165171)
theorem t128384_ok : checkTreeNode 12 85 12 [1,8,3,0,7,0,10,5,0,2,4] [] [] t128384 = true := by
  dsimp only [t128384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165171_ok]
  decide +kernel
def t128383 : CertTree := (.advance 0 3 t165170)
theorem t128383_ok : checkTreeNode 12 85 12 [1,8,3,0,7,10,0,5,0,2,4] [] [] t128383 = true := by
  dsimp only [t128383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165170_ok]
  decide +kernel
def t91111 : CertTree := (.conflictDup 6 8 8 10)
theorem t91111_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,7,5,10,2,4] [] [] t91111 = true := by
  decide +kernel
def t91110 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t91110_ok : checkTreeNode 12 85 11 [1,0,3,10,9,8,7,5,0,2,4] [] [] t91110 = true := by
  decide +kernel
def t91109 : CertTree := (.advance 0 2 t128396)
theorem t91109_ok : checkTreeNode 12 85 11 [1,10,3,0,9,8,7,5,0,2,4] [] [] t91109 = true := by
  dsimp only [t91109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128396_ok]
  decide +kernel
def t91108 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91108_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,7,5,0,2,4] [10] [] t91108 = true := by
  decide +kernel
def t91107 : CertTree := (.conflictDup 5 7 8 11)
theorem t91107_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,7,5,10,2,4] [] [] t91107 = true := by
  decide +kernel
def t91106 : CertTree := (.conflictDup 2 5 5 8)
theorem t91106_ok : checkTreeNode 12 85 11 [1,0,3,10,8,9,7,5,0,2,4] [] [] t91106 = true := by
  decide +kernel
def t91105 : CertTree := (.advance 0 2 t128395)
theorem t91105_ok : checkTreeNode 12 85 11 [1,10,3,0,8,9,7,5,0,2,4] [] [] t91105 = true := by
  dsimp only [t91105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128395_ok]
  decide +kernel
def t91104 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91104_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,7,5,0,2,4] [10] [] t91104 = true := by
  decide +kernel
def t91103 : CertTree := (.conflictDup 5 7 8 11)
theorem t91103_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,7,5,10,2,4] [] [] t91103 = true := by
  decide +kernel
def t91102 : CertTree := (.conflictDup 2 5 5 8)
theorem t91102_ok : checkTreeNode 12 85 11 [1,0,3,8,10,9,7,5,0,2,4] [] [] t91102 = true := by
  decide +kernel
def t91101 : CertTree := (.conflictDup 1 4 5 8)
theorem t91101_ok : checkTreeNode 12 85 11 [1,10,3,8,0,9,7,5,0,2,4] [] [] t91101 = true := by
  decide +kernel
def t91100 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91100_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,7,5,0,2,4] [10] [] t91100 = true := by
  decide +kernel
def t91099 : CertTree := (.conflictDup 4 6 8 11)
theorem t91099_ok : checkTreeNode 12 85 11 [1,0,3,0,9,7,8,5,10,2,4] [] [] t91099 = true := by
  decide +kernel
def t91098 : CertTree := (.conflictDup 2 4 6 8)
theorem t91098_ok : checkTreeNode 12 85 11 [1,0,3,10,9,7,8,5,0,2,4] [] [] t91098 = true := by
  decide +kernel
def t91097 : CertTree := (.conflictDup 1 3 6 8)
theorem t91097_ok : checkTreeNode 12 85 11 [1,10,3,0,9,7,8,5,0,2,4] [] [] t91097 = true := by
  decide +kernel
def t91096 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91096_ok : checkTreeNode 12 85 11 [1,0,3,0,9,7,8,5,0,2,4] [10] [] t91096 = true := by
  decide +kernel
def t91095 : CertTree := (.conflictDup 2 4 8 10)
theorem t91095_ok : checkTreeNode 12 85 11 [1,0,3,9,0,7,8,5,10,2,4] [] [] t91095 = true := by
  decide +kernel
def t91094 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t91094_ok : checkTreeNode 12 85 11 [1,0,3,9,10,7,8,5,0,2,4] [] [] t91094 = true := by
  decide +kernel
def t91093 : CertTree := (.conflictDup 1 3 6 8)
theorem t91093_ok : checkTreeNode 12 85 11 [1,10,3,9,0,7,8,5,0,2,4] [] [] t91093 = true := by
  decide +kernel
def t91092 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91092_ok : checkTreeNode 12 85 11 [1,0,3,9,0,7,8,5,0,2,4] [10] [] t91092 = true := by
  decide +kernel
def t91091 : CertTree := (.conflictDup 5 7 8 11)
theorem t91091_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,9,5,10,2,4] [] [] t91091 = true := by
  decide +kernel
def t91090 : CertTree := (.conflictDup 2 5 5 8)
theorem t91090_ok : checkTreeNode 12 85 11 [1,0,3,10,8,7,9,5,0,2,4] [] [] t91090 = true := by
  decide +kernel
def t91089 : CertTree := (.conflictDup 0 3 6 8)
theorem t91089_ok : checkTreeNode 12 85 11 [1,10,3,0,8,7,9,5,0,2,4] [] [] t91089 = true := by
  decide +kernel
def t91088 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91088_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,9,5,0,2,4] [10] [] t91088 = true := by
  decide +kernel
def t91087 : CertTree := (.branch false t128391 [(3,t128392),(6,t128393),(8,t128394)])
theorem t91087_ok : checkTreeNode 12 85 11 [1,9,3,0,8,7,0,5,0,2,4] [] [] t91087 = true := by
  dsimp only [t91087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128391_ok,t128392_ok,t128393_ok,t128394_ok]
  decide +kernel
def t91086 : CertTree := (.conflictDup 5 7 8 11)
theorem t91086_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,9,5,10,2,4] [] [] t91086 = true := by
  decide +kernel
def t91085 : CertTree := (.conflictDup 2 5 5 8)
theorem t91085_ok : checkTreeNode 12 85 11 [1,0,3,8,10,7,9,5,0,2,4] [] [] t91085 = true := by
  decide +kernel
def t91084 : CertTree := (.conflictDup 0 3 6 8)
theorem t91084_ok : checkTreeNode 12 85 11 [1,10,3,8,0,7,9,5,0,2,4] [] [] t91084 = true := by
  decide +kernel
def t91083 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91083_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,9,5,0,2,4] [10] [] t91083 = true := by
  decide +kernel
def t91082 : CertTree := (.conflictDup 0 3 8 10)
theorem t91082_ok : checkTreeNode 12 85 11 [1,8,3,0,0,7,0,5,10,2,4] [] [] t91082 = true := by
  decide +kernel
def t91081 : CertTree := (.advance 1 3 t128390)
theorem t91081_ok : checkTreeNode 12 85 11 [1,8,3,0,0,7,10,5,0,2,4] [] [] t91081 = true := by
  dsimp only [t91081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128390_ok]
  decide +kernel
def t91080 : CertTree := (.advance 1 3 t128389)
theorem t91080_ok : checkTreeNode 12 85 11 [1,8,3,0,10,7,0,5,0,2,4] [] [] t91080 = true := by
  dsimp only [t91080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128389_ok]
  decide +kernel
def t91079 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a2948),(2,p 0x739c294a)] [])
theorem t91079_ok : checkTreeNode 12 85 11 [1,8,3,10,0,7,0,5,0,2,4] [] [] t91079 = true := by
  decide +kernel
def t91078 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91078_ok : checkTreeNode 12 85 11 [1,8,3,0,0,7,0,5,0,2,4] [10] [] t91078 = true := by
  decide +kernel
def t91077 : CertTree := (.conflictDup 4 6 8 11)
theorem t91077_ok : checkTreeNode 12 85 11 [1,0,3,0,7,9,8,5,10,2,4] [] [] t91077 = true := by
  decide +kernel
def t91076 : CertTree := (.conflictDup 2 4 6 8)
theorem t91076_ok : checkTreeNode 12 85 11 [1,0,3,10,7,9,8,5,0,2,4] [] [] t91076 = true := by
  decide +kernel
def t91075 : CertTree := (.conflictDup 1 3 6 8)
theorem t91075_ok : checkTreeNode 12 85 11 [1,10,3,0,7,9,8,5,0,2,4] [] [] t91075 = true := by
  decide +kernel
def t91074 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91074_ok : checkTreeNode 12 85 11 [1,0,3,0,7,9,8,5,0,2,4] [10] [] t91074 = true := by
  decide +kernel
def t91073 : CertTree := (.conflictDup 5 7 7 10)
theorem t91073_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,9,5,10,2,4] [] [] t91073 = true := by
  decide +kernel
def t91072 : CertTree := (.conflictDup 3 5 5 7)
theorem t91072_ok : checkTreeNode 12 85 11 [1,0,3,10,7,8,9,5,0,2,4] [] [] t91072 = true := by
  decide +kernel
def t91071 : CertTree := (.conflictDup 0 3 6 8)
theorem t91071_ok : checkTreeNode 12 85 11 [1,10,3,0,7,8,9,5,0,2,4] [] [] t91071 = true := by
  decide +kernel
def t91070 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91070_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,9,5,0,2,4] [10] [] t91070 = true := by
  decide +kernel
def t91069 : CertTree := (.branch false t128385 [(3,t128386),(6,t128387),(8,t128388)])
theorem t91069_ok : checkTreeNode 12 85 11 [1,9,3,0,7,8,0,5,0,2,4] [] [] t91069 = true := by
  dsimp only [t91069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128385_ok,t128386_ok,t128387_ok,t128388_ok]
  decide +kernel
def t91068 : CertTree := (.conflictDup 0 3 8 10)
theorem t91068_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,0,5,10,2,4] [] [] t91068 = true := by
  decide +kernel
def t91067 : CertTree := (.advance 1 3 t128384)
theorem t91067_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,10,5,0,2,4] [] [] t91067 = true := by
  dsimp only [t91067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128384_ok]
  decide +kernel
def t91066 : CertTree := (.advance 1 3 t128383)
theorem t91066_ok : checkTreeNode 12 85 11 [1,8,3,0,7,10,0,5,0,2,4] [] [] t91066 = true := by
  dsimp only [t91066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128383_ok]
  decide +kernel
def t91065 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t91065_ok : checkTreeNode 12 85 11 [1,8,3,10,7,0,0,5,0,2,4] [] [] t91065 = true := by
  decide +kernel
def t91064 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91064_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,0,5,0,2,4] [10] [] t91064 = true := by
  decide +kernel
def t54817 : CertTree := (.conflictDup 5 7 8 11)
theorem t54817_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,7,5,9,2,4] [] [] t54817 = true := by
  decide +kernel
def t54816 : CertTree := (.branch false t91108 [(1,t91109),(3,t91110),(8,t91111)])
theorem t54816_ok : checkTreeNode 12 85 10 [1,0,3,0,9,8,7,5,0,2,4] [] [] t54816 = true := by
  dsimp only [t54816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91108_ok,t91109_ok,t91110_ok,t91111_ok]
  decide +kernel
def t54815 : CertTree := (.conflictDup 2 4 6 8)
theorem t54815_ok : checkTreeNode 12 85 10 [1,0,3,9,0,8,7,5,0,2,4] [] [] t54815 = true := by
  decide +kernel
def t54814 : CertTree := (.conflictDup 1 3 6 8)
theorem t54814_ok : checkTreeNode 12 85 10 [1,9,3,0,0,8,7,5,0,2,4] [] [] t54814 = true := by
  decide +kernel
def t54813 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t54813_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,7,5,0,2,4] [9] [] t54813 = true := by
  decide +kernel
def t54812 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54812_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,7,5,9,2,4] [] [] t54812 = true := by
  decide +kernel
def t54811 : CertTree := (.branch false t91104 [(1,t91105),(3,t91106),(8,t91107)])
theorem t54811_ok : checkTreeNode 12 85 10 [1,0,3,0,8,9,7,5,0,2,4] [] [] t54811 = true := by
  dsimp only [t54811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91104_ok,t91105_ok,t91106_ok,t91107_ok]
  decide +kernel
def t54810 : CertTree := (.conflictDup 2 4 6 8)
theorem t54810_ok : checkTreeNode 12 85 10 [1,0,3,9,8,0,7,5,0,2,4] [] [] t54810 = true := by
  decide +kernel
def t54809 : CertTree := (.conflictDup 1 3 6 8)
theorem t54809_ok : checkTreeNode 12 85 10 [1,9,3,0,8,0,7,5,0,2,4] [] [] t54809 = true := by
  decide +kernel
def t54808 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54808_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,7,5,0,2,4] [9] [] t54808 = true := by
  decide +kernel
def t54807 : CertTree := (.conflictDup 2 4 8 10)
theorem t54807_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,7,5,9,2,4] [] [] t54807 = true := by
  decide +kernel
def t54806 : CertTree := (.branch false t91100 [(1,t91101),(4,t91102),(8,t91103)])
theorem t54806_ok : checkTreeNode 12 85 10 [1,0,3,8,0,9,7,5,0,2,4] [] [] t54806 = true := by
  dsimp only [t54806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91100_ok,t91101_ok,t91102_ok,t91103_ok]
  decide +kernel
def t54805 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t54805_ok : checkTreeNode 12 85 10 [1,0,3,8,9,0,7,5,0,2,4] [] [] t54805 = true := by
  decide +kernel
def t54804 : CertTree := (.conflictDup 1 3 6 8)
theorem t54804_ok : checkTreeNode 12 85 10 [1,9,3,8,0,0,7,5,0,2,4] [] [] t54804 = true := by
  decide +kernel
def t54803 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t54803_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,7,5,0,2,4] [9] [] t54803 = true := by
  decide +kernel
def t54802 : CertTree := (.conflictDup 5 7 8 11)
theorem t54802_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,8,5,9,2,4] [] [] t54802 = true := by
  decide +kernel
def t54801 : CertTree := (.branch false t91096 [(1,t91097),(3,t91098),(8,t91099)])
theorem t54801_ok : checkTreeNode 12 85 10 [1,0,3,0,9,7,8,5,0,2,4] [] [] t54801 = true := by
  dsimp only [t54801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91096_ok,t91097_ok,t91098_ok,t91099_ok]
  decide +kernel
def t54800 : CertTree := (.branch false t91092 [(1,t91093),(4,t91094),(8,t91095)])
theorem t54800_ok : checkTreeNode 12 85 10 [1,0,3,9,0,7,8,5,0,2,4] [] [] t54800 = true := by
  dsimp only [t54800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91092_ok,t91093_ok,t91094_ok,t91095_ok]
  decide +kernel
def t54799 : CertTree := (.conflictDup 0 3 6 8)
theorem t54799_ok : checkTreeNode 12 85 10 [1,9,3,0,0,7,8,5,0,2,4] [] [] t54799 = true := by
  decide +kernel
def t54798 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t54798_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,8,5,0,2,4] [9] [] t54798 = true := by
  decide +kernel
def t54797 : CertTree := (.conflictDup 4 6 8 11)
theorem t54797_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,0,5,9,2,4] [] [] t54797 = true := by
  decide +kernel
def t54796 : CertTree := (.branch false t91088 [(1,t91089),(3,t91090),(8,t91091)])
theorem t54796_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,9,5,0,2,4] [] [] t54796 = true := by
  dsimp only [t54796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91088_ok,t91089_ok,t91090_ok,t91091_ok]
  decide +kernel
def t54795 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t54795_ok : checkTreeNode 12 85 10 [1,0,3,9,8,7,0,5,0,2,4] [] [] t54795 = true := by
  decide +kernel
def t54794 : CertTree := (.advance 0 2 t91087)
theorem t54794_ok : checkTreeNode 12 85 10 [1,9,3,0,8,7,0,5,0,2,4] [] [] t54794 = true := by
  dsimp only [t54794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91087_ok]
  decide +kernel
def t54793 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54793_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,0,5,0,2,4] [9] [] t54793 = true := by
  decide +kernel
def t54792 : CertTree := (.conflictDup 2 4 8 10)
theorem t54792_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,0,5,9,2,4] [] [] t54792 = true := by
  decide +kernel
def t54791 : CertTree := (.branch false t91083 [(1,t91084),(4,t91085),(8,t91086)])
theorem t54791_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,9,5,0,2,4] [] [] t54791 = true := by
  dsimp only [t54791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91083_ok,t91084_ok,t91085_ok,t91086_ok]
  decide +kernel
def t54790 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t54790_ok : checkTreeNode 12 85 10 [1,0,3,8,9,7,0,5,0,2,4] [] [] t54790 = true := by
  decide +kernel
def t54789 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a2948),(2,p 0x739c294a)] [])
theorem t54789_ok : checkTreeNode 12 85 10 [1,9,3,8,0,7,0,5,0,2,4] [] [] t54789 = true := by
  decide +kernel
def t54788 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t54788_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,0,5,0,2,4] [9] [] t54788 = true := by
  decide +kernel
def t54787 : CertTree := (.branch false t91078 [(3,t91079),(4,t91080),(6,t91081),(8,t91082)])
theorem t54787_ok : checkTreeNode 12 85 10 [1,8,3,0,0,7,0,5,0,2,4] [] [] t54787 = true := by
  dsimp only [t54787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91078_ok,t91079_ok,t91080_ok,t91081_ok,t91082_ok]
  decide +kernel
def t54786 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54786_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,8,5,9,2,4] [] [] t54786 = true := by
  decide +kernel
def t54785 : CertTree := (.branch false t91074 [(1,t91075),(3,t91076),(8,t91077)])
theorem t54785_ok : checkTreeNode 12 85 10 [1,0,3,0,7,9,8,5,0,2,4] [] [] t54785 = true := by
  dsimp only [t54785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91074_ok,t91075_ok,t91076_ok,t91077_ok]
  decide +kernel
def t54784 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t54784_ok : checkTreeNode 12 85 10 [1,0,3,9,7,0,8,5,0,2,4] [] [] t54784 = true := by
  decide +kernel
def t54783 : CertTree := (.conflictDup 0 3 6 8)
theorem t54783_ok : checkTreeNode 12 85 10 [1,9,3,0,7,0,8,5,0,2,4] [] [] t54783 = true := by
  decide +kernel
def t54782 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54782_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,8,5,0,2,4] [9] [] t54782 = true := by
  decide +kernel
def t54781 : CertTree := (.conflictDup 4 6 8 11)
theorem t54781_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,0,5,9,2,4] [] [] t54781 = true := by
  decide +kernel
def t54780 : CertTree := (.branch false t91070 [(1,t91071),(3,t91072),(8,t91073)])
theorem t54780_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,9,5,0,2,4] [] [] t54780 = true := by
  dsimp only [t54780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91070_ok,t91071_ok,t91072_ok,t91073_ok]
  decide +kernel
def t54779 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t54779_ok : checkTreeNode 12 85 10 [1,0,3,9,7,8,0,5,0,2,4] [] [] t54779 = true := by
  decide +kernel
def t54778 : CertTree := (.advance 0 2 t91069)
theorem t54778_ok : checkTreeNode 12 85 10 [1,9,3,0,7,8,0,5,0,2,4] [] [] t54778 = true := by
  dsimp only [t54778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91069_ok]
  decide +kernel
def t54777 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54777_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,0,5,0,2,4] [9] [] t54777 = true := by
  decide +kernel
def t54776 : CertTree := (.branch false t91064 [(3,t91065),(5,t91066),(6,t91067),(8,t91068)])
theorem t54776_ok : checkTreeNode 12 85 10 [1,8,3,0,7,0,0,5,0,2,4] [] [] t54776 = true := by
  dsimp only [t54776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91064_ok,t91065_ok,t91066_ok,t91067_ok,t91068_ok]
  decide +kernel
def t29231 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29231_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,7,5,8,2,4] [] [] t29231 = true := by
  decide +kernel
def t29230 : CertTree := (.branch false t54813 [(1,t54814),(3,t54815),(4,t54816),(8,t54817)])
theorem t29230_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,7,5,0,2,4] [] [] t29230 = true := by
  dsimp only [t29230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54813_ok,t54814_ok,t54815_ok,t54816_ok,t54817_ok]
  decide +kernel
def t29229 : CertTree := (.branch false t54808 [(1,t54809),(3,t54810),(5,t54811),(8,t54812)])
theorem t29229_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,7,5,0,2,4] [] [] t29229 = true := by
  dsimp only [t29229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54808_ok,t54809_ok,t54810_ok,t54811_ok,t54812_ok]
  decide +kernel
def t29228 : CertTree := (.branch false t54803 [(1,t54804),(4,t54805),(5,t54806),(8,t54807)])
theorem t29228_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,7,5,0,2,4] [] [] t29228 = true := by
  dsimp only [t29228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54803_ok,t54804_ok,t54805_ok,t54806_ok,t54807_ok]
  decide +kernel
def t29227 : CertTree := (.conflictDup 0 3 6 8)
theorem t29227_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,7,5,0,2,4] [] [] t29227 = true := by
  decide +kernel
def t29226 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29226_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,7,5,0,2,4] [8] [] t29226 = true := by
  decide +kernel
def t29225 : CertTree := (.dual 10000 [(111,p 0x2e59cc44d1883122082),(1111,p 0x2641cc3cd1483122082),(667,p 0x88e730d14840e1882)] [])
theorem t29225_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,0,5,8,2,4] [] [] t29225 = true := by
  decide +kernel
def t29224 : CertTree := (.branch false t54798 [(1,t54799),(3,t54800),(4,t54801),(8,t54802)])
theorem t29224_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,8,5,0,2,4] [] [] t29224 = true := by
  dsimp only [t29224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54798_ok,t54799_ok,t54800_ok,t54801_ok,t54802_ok]
  decide +kernel
def t29223 : CertTree := (.branch false t54793 [(1,t54794),(3,t54795),(6,t54796),(8,t54797)])
theorem t29223_ok : checkTreeNode 12 85 9 [1,0,3,0,8,7,0,5,0,2,4] [] [] t29223 = true := by
  dsimp only [t29223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54793_ok,t54794_ok,t54795_ok,t54796_ok,t54797_ok]
  decide +kernel
def t29222 : CertTree := (.branch false t54788 [(1,t54789),(4,t54790),(6,t54791),(8,t54792)])
theorem t29222_ok : checkTreeNode 12 85 9 [1,0,3,8,0,7,0,5,0,2,4] [] [] t29222 = true := by
  dsimp only [t29222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54788_ok,t54789_ok,t54790_ok,t54791_ok,t54792_ok]
  decide +kernel
def t29221 : CertTree := (.advance 0 2 t54787)
theorem t29221_ok : checkTreeNode 12 85 9 [1,8,3,0,0,7,0,5,0,2,4] [] [] t29221 = true := by
  dsimp only [t29221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54787_ok]
  decide +kernel
def t29220 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29220_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,0,5,0,2,4] [8] [] t29220 = true := by
  decide +kernel
def t29219 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t29219_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,0,5,8,2,4] [] [] t29219 = true := by
  decide +kernel
def t29218 : CertTree := (.branch false t54782 [(1,t54783),(3,t54784),(5,t54785),(8,t54786)])
theorem t29218_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,8,5,0,2,4] [] [] t29218 = true := by
  dsimp only [t29218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54782_ok,t54783_ok,t54784_ok,t54785_ok,t54786_ok]
  decide +kernel
def t29217 : CertTree := (.branch false t54777 [(1,t54778),(3,t54779),(6,t54780),(8,t54781)])
theorem t29217_ok : checkTreeNode 12 85 9 [1,0,3,0,7,8,0,5,0,2,4] [] [] t29217 = true := by
  dsimp only [t29217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54777_ok,t54778_ok,t54779_ok,t54780_ok,t54781_ok]
  decide +kernel
def t29216 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29216_ok : checkTreeNode 12 85 9 [1,0,3,8,7,0,0,5,0,2,4] [] [] t29216 = true := by
  decide +kernel
def t29215 : CertTree := (.advance 0 2 t54776)
theorem t29215_ok : checkTreeNode 12 85 9 [1,8,3,0,7,0,0,5,0,2,4] [] [] t29215 = true := by
  dsimp only [t29215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54776_ok]
  decide +kernel
def t29214 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29214_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,0,5,0,2,4] [8] [] t29214 = true := by
  decide +kernel
def t14853 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14853_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,0,5,7,2,4] [] [] t14853 = true := by
  decide +kernel
def t14852 : CertTree := (.branch false t29226 [(1,t29227),(3,t29228),(4,t29229),(5,t29230),(8,t29231)])
theorem t14852_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,7,5,0,2,4] [] [] t14852 = true := by
  dsimp only [t14852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29226_ok,t29227_ok,t29228_ok,t29229_ok,t29230_ok,t29231_ok]
  decide +kernel
def t14851 : CertTree := (.branch false t29220 [(1,t29221),(3,t29222),(4,t29223),(6,t29224),(8,t29225)])
theorem t14851_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,0,5,0,2,4] [] [] t14851 = true := by
  dsimp only [t14851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29220_ok,t29221_ok,t29222_ok,t29223_ok,t29224_ok,t29225_ok]
  decide +kernel
def t14850 : CertTree := (.branch false t29214 [(1,t29215),(3,t29216),(5,t29217),(6,t29218),(8,t29219)])
theorem t14850_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,0,5,0,2,4] [] [] t14850 = true := by
  dsimp only [t14850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29214_ok,t29215_ok,t29216_ok,t29217_ok,t29218_ok,t29219_ok]
  decide +kernel
def t14849 : CertTree := (.dual 10000 [(385,p 0x172d282e8a2394818a3162882),(384,p 0x172d282689e314818a3122082),(769,p 0x1729282289a294814a3122082),(770,p 0x1e318c)] [])
theorem t14849_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,0,5,0,2,4] [] [] t14849 = true := by
  decide +kernel
def t14848 : CertTree := (.dual 8 [(1,p 0x172d282289a58a41842082102),(2,p 0x25291e6962108),(2,p 0x79a294a)] [])
theorem t14848_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,0,5,0,2,4] [] [] t14848 = true := by
  decide +kernel
def t14847 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t14847_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,0,5,0,2,4] [7] [] t14847 = true := by
  decide +kernel
def t6937 : CertTree := (.branch false t14847 [(1,t14848),(3,t14849),(4,t14850),(5,t14851),(6,t14852),(8,t14853)])
theorem t6937_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,5,0,2,4] [] [] t6937 = true := by
  dsimp only [t6937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14847_ok,t14848_ok,t14849_ok,t14850_ok,t14851_ok,t14852_ok,t14853_ok]
  decide +kernel
def t2648 : CertTree := (.dual 10 [(1,p 0x2ebaa89062873106962882),(1,p 0x1544f18c60a1082)] [])
theorem t2648_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,0,0,0,2,4] [] [] t2648 = true := by
  decide +kernel
def t2647 : CertTree := (.dual 9999 [(312,p 0x2ebaa89e394818a3162882),(626,p 0x2eba689e314814a3122082),(624,p 0x2eaa289a314814a3122082),(625,p 0x1e318c),(626,p 0x39ce)] [])
theorem t2647_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,0,0,0,2,4] [] [] t2647 = true := by
  decide +kernel
def t2646 : CertTree := (.conflictDup 0 2 9 11)
theorem t2646_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,0,0,0,2,4] [] [] t2646 = true := by
  decide +kernel
def t2645 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t2645_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,0,0,2,4] [5] [] t2645 = true := by
  decide +kernel
def t2619 : CertTree := (.dual 4 [(1,p 0x1544f34b14830e1882),(1,p 0x1e318c)] [])
theorem t2619_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,0,5,2,4] [] [] t2619 = true := by
  decide +kernel
def t2618 : CertTree := (.advance 9 11 t6937)
theorem t2618_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,5,0,2,4] [] [] t2618 = true := by
  dsimp only [t2618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6937_ok]
  decide +kernel
end Pure12L85
