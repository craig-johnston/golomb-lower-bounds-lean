import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210051 : CertTree := (.conflictDup 5 8 8 11)
theorem t210051_ok : checkTreeNode 12 85 16 [4,1,11,0,3,10,8,6,15,7,2] [] [] t210051 = true := by
  decide +kernel
def t210050 : CertTree := (.conflictDup 3 5 5 7)
theorem t210050_ok : checkTreeNode 12 85 16 [4,1,11,15,3,10,8,6,0,7,2] [] [] t210050 = true := by
  decide +kernel
def t210049 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210049_ok : checkTreeNode 12 85 16 [4,1,11,0,3,10,8,6,0,7,2] [15] [] t210049 = true := by
  decide +kernel
def t207492 : CertTree := (.branch false t210049 [(3,t210050),(8,t210051)])
theorem t207492_ok : checkTreeNode 12 85 15 [4,1,11,0,3,10,8,6,0,7,2] [] [] t207492 = true := by
  dsimp only [t207492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210049_ok,t210050_ok,t210051_ok]
  decide +kernel
def t207491 : CertTree := (.conflictDup 2 4 7 10)
theorem t207491_ok : checkTreeNode 12 85 15 [4,1,14,12,3,8,10,6,13,7,2] [] [] t207491 = true := by
  decide +kernel
def t207490 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207490_ok : checkTreeNode 12 85 15 [4,1,0,12,3,8,10,6,13,7,2] [14] [] t207490 = true := by
  decide +kernel
def t207489 : CertTree := (.conflictDup 4 7 8 10)
theorem t207489_ok : checkTreeNode 12 85 15 [4,1,12,0,3,8,10,6,14,7,2] [] [] t207489 = true := by
  decide +kernel
def t207488 : CertTree := (.conflictDup 1 4 4 8)
theorem t207488_ok : checkTreeNode 12 85 15 [4,1,12,14,3,8,10,6,0,7,2] [] [] t207488 = true := by
  decide +kernel
def t207487 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207487_ok : checkTreeNode 12 85 15 [4,1,12,0,3,8,10,6,0,7,2] [14] [] t207487 = true := by
  decide +kernel
def t200469 : CertTree := (.advance 6 8 t207492)
theorem t200469_ok : checkTreeNode 12 85 14 [4,1,11,0,3,10,8,6,0,7,2] [] [] t200469 = true := by
  dsimp only [t200469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207492_ok]
  decide +kernel
def t200468 : CertTree := (.conflictDup 5 7 8 11)
theorem t200468_ok : checkTreeNode 12 85 14 [4,1,10,0,3,13,8,6,12,7,2] [] [] t200468 = true := by
  decide +kernel
def t200467 : CertTree := (.conflictDup 1 5 7 11)
theorem t200467_ok : checkTreeNode 12 85 14 [4,1,10,13,3,0,8,6,12,7,2] [] [] t200467 = true := by
  decide +kernel
def t200466 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t200466_ok : checkTreeNode 12 85 14 [4,1,10,0,3,0,8,6,12,7,2] [13] [] t200466 = true := by
  decide +kernel
def t200465 : CertTree := (.branch false t207490 [(2,t207491)])
theorem t200465_ok : checkTreeNode 12 85 14 [4,1,0,12,3,8,10,6,13,7,2] [] [] t200465 = true := by
  dsimp only [t200465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207490_ok,t207491_ok]
  decide +kernel
def t200464 : CertTree := (.conflictDup 0 3 5 7)
theorem t200464_ok : checkTreeNode 12 85 14 [4,1,13,12,3,8,10,6,0,7,2] [] [] t200464 = true := by
  decide +kernel
def t200463 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200463_ok : checkTreeNode 12 85 14 [4,1,0,12,3,8,10,6,0,7,2] [13] [] t200463 = true := by
  decide +kernel
def t200462 : CertTree := (.branch false t207487 [(3,t207488),(8,t207489)])
theorem t200462_ok : checkTreeNode 12 85 14 [4,1,12,0,3,8,10,6,0,7,2] [] [] t200462 = true := by
  dsimp only [t200462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207487_ok,t207488_ok,t207489_ok]
  decide +kernel
def t200461 : CertTree := (.conflictDup 6 8 8 11)
theorem t200461_ok : checkTreeNode 12 85 14 [4,1,0,12,3,7,13,6,8,9,2] [] [] t200461 = true := by
  decide +kernel
def t200460 : CertTree := (.conflictDup 2 4 7 11)
theorem t200460_ok : checkTreeNode 12 85 14 [4,1,13,12,3,7,0,6,8,9,2] [] [] t200460 = true := by
  decide +kernel
def t200459 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200459_ok : checkTreeNode 12 85 14 [4,1,0,12,3,7,0,6,8,9,2] [13] [] t200459 = true := by
  decide +kernel
def t184126 : CertTree := (.advance 4 6 t200469)
theorem t184126_ok : checkTreeNode 12 85 13 [4,1,11,0,3,10,8,6,0,7,2] [] [] t184126 = true := by
  dsimp only [t184126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200469_ok]
  decide +kernel
def t184125 : CertTree := (.branch false t200466 [(3,t200467),(5,t200468)])
theorem t184125_ok : checkTreeNode 12 85 13 [4,1,10,0,3,0,8,6,12,7,2] [] [] t184125 = true := by
  dsimp only [t184125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200466_ok,t200467_ok,t200468_ok]
  decide +kernel
def t184124 : CertTree := (.conflictDup 0 3 4 6)
theorem t184124_ok : checkTreeNode 12 85 13 [4,1,10,0,3,12,8,6,0,7,2] [] [] t184124 = true := by
  decide +kernel
def t184123 : CertTree := (.conflictDup 0 3 3 5)
theorem t184123_ok : checkTreeNode 12 85 13 [4,1,10,12,3,0,8,6,0,7,2] [] [] t184123 = true := by
  decide +kernel
def t184122 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184122_ok : checkTreeNode 12 85 13 [4,1,10,0,3,0,8,6,0,7,2] [12] [] t184122 = true := by
  decide +kernel
def t184121 : CertTree := (.conflictDup 4 7 7 10)
theorem t184121_ok : checkTreeNode 12 85 13 [4,1,0,0,3,8,12,6,10,7,2] [] [] t184121 = true := by
  decide +kernel
def t184120 : CertTree := (.conflictDup 3 6 7 10)
theorem t184120_ok : checkTreeNode 12 85 13 [4,1,0,12,3,8,0,6,10,7,2] [] [] t184120 = true := by
  decide +kernel
def t184119 : CertTree := (.conflictDup 0 3 8 10)
theorem t184119_ok : checkTreeNode 12 85 13 [4,1,12,0,3,8,0,6,10,7,2] [] [] t184119 = true := by
  decide +kernel
def t184118 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184118_ok : checkTreeNode 12 85 13 [4,1,0,0,3,8,0,6,10,7,2] [12] [] t184118 = true := by
  decide +kernel
def t184117 : CertTree := (.conflictDup 4 7 8 11)
theorem t184117_ok : checkTreeNode 12 85 13 [4,1,0,0,3,8,10,6,12,7,2] [] [] t184117 = true := by
  decide +kernel
def t184116 : CertTree := (.branch false t200463 [(2,t200464),(8,t200465)])
theorem t184116_ok : checkTreeNode 12 85 13 [4,1,0,12,3,8,10,6,0,7,2] [] [] t184116 = true := by
  dsimp only [t184116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200463_ok,t200464_ok,t200465_ok]
  decide +kernel
def t184115 : CertTree := (.advance 1 3 t200462)
theorem t184115_ok : checkTreeNode 12 85 13 [4,1,12,0,3,8,10,6,0,7,2] [] [] t184115 = true := by
  dsimp only [t184115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200462_ok]
  decide +kernel
def t184114 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184114_ok : checkTreeNode 12 85 13 [4,1,0,0,3,8,10,6,0,7,2] [12] [] t184114 = true := by
  decide +kernel
def t184113 : CertTree := (.conflictDup 3 6 8 11)
theorem t184113_ok : checkTreeNode 12 85 13 [4,1,0,10,3,8,0,6,12,7,2] [] [] t184113 = true := by
  decide +kernel
def t184112 : CertTree := (.dual 9997 [(833,p 0x172d281693894984a4a34618830c2),(834,p 0x4a52)] [])
theorem t184112_ok : checkTreeNode 12 85 13 [4,1,0,10,3,8,12,6,0,7,2] [] [] t184112 = true := by
  decide +kernel
def t184111 : CertTree := (.conflictDup 1 3 3 5)
theorem t184111_ok : checkTreeNode 12 85 13 [4,1,12,10,3,8,0,6,0,7,2] [] [] t184111 = true := by
  decide +kernel
def t184110 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184110_ok : checkTreeNode 12 85 13 [4,1,0,10,3,8,0,6,0,7,2] [12] [] t184110 = true := by
  decide +kernel
def t184109 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t184109_ok : checkTreeNode 12 85 13 [4,1,0,8,3,0,12,6,10,7,2] [] [] t184109 = true := by
  decide +kernel
def t184108 : CertTree := (.conflictDup 3 6 7 10)
theorem t184108_ok : checkTreeNode 12 85 13 [4,1,0,8,3,12,0,6,10,7,2] [] [] t184108 = true := by
  decide +kernel
def t184107 : CertTree := (.conflictDup 0 3 8 10)
theorem t184107_ok : checkTreeNode 12 85 13 [4,1,12,8,3,0,0,6,10,7,2] [] [] t184107 = true := by
  decide +kernel
def t184106 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t184106_ok : checkTreeNode 12 85 13 [4,1,0,8,3,0,0,6,10,7,2] [12] [] t184106 = true := by
  decide +kernel
def t184105 : CertTree := (.conflictDup 5 7 8 11)
theorem t184105_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,12,6,8,9,2] [] [] t184105 = true := by
  decide +kernel
def t184104 : CertTree := (.branch false t200459 [(2,t200460),(6,t200461)])
theorem t184104_ok : checkTreeNode 12 85 13 [4,1,0,12,3,7,0,6,8,9,2] [] [] t184104 = true := by
  dsimp only [t184104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200459_ok,t200460_ok,t200461_ok]
  decide +kernel
def t184103 : CertTree := (.conflictDup 0 3 8 10)
theorem t184103_ok : checkTreeNode 12 85 13 [4,1,12,0,3,7,0,6,8,9,2] [] [] t184103 = true := by
  decide +kernel
def t184102 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184102_ok : checkTreeNode 12 85 13 [4,1,0,0,3,7,0,6,8,9,2] [12] [] t184102 = true := by
  decide +kernel
def t154539 : CertTree := (.conflictDup 6 8 8 11)
theorem t154539_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,11,6,8,7,2] [] [] t154539 = true := by
  decide +kernel
def t154538 : CertTree := (.conflictDup 3 5 7 9)
theorem t154538_ok : checkTreeNode 12 85 12 [4,1,0,11,3,10,0,6,8,7,2] [] [] t154538 = true := by
  decide +kernel
def t154537 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t154537_ok : checkTreeNode 12 85 12 [4,1,11,0,3,10,0,6,8,7,2] [] [] t154537 = true := by
  decide +kernel
def t154536 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154536_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,0,6,8,7,2] [11] [] t154536 = true := by
  decide +kernel
def t154535 : CertTree := (.conflictDup 6 8 8 11)
theorem t154535_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,11,6,8,7,2] [] [] t154535 = true := by
  decide +kernel
def t154534 : CertTree := (.conflictDup 4 6 7 9)
theorem t154534_ok : checkTreeNode 12 85 12 [4,1,0,10,3,11,0,6,8,7,2] [] [] t154534 = true := by
  decide +kernel
def t154533 : CertTree := (.conflictDup 2 4 7 10)
theorem t154533_ok : checkTreeNode 12 85 12 [4,1,11,10,3,0,0,6,8,7,2] [] [] t154533 = true := by
  decide +kernel
def t154532 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t154532_ok : checkTreeNode 12 85 12 [4,1,0,10,3,0,0,6,8,7,2] [11] [] t154532 = true := by
  decide +kernel
def t154531 : CertTree := (.conflictDup 5 7 8 11)
theorem t154531_ok : checkTreeNode 12 85 12 [4,1,0,0,3,11,8,6,10,7,2] [] [] t154531 = true := by
  decide +kernel
def t154530 : CertTree := (.conflictDup 3 5 6 8)
theorem t154530_ok : checkTreeNode 12 85 12 [4,1,0,11,3,0,8,6,10,7,2] [] [] t154530 = true := by
  decide +kernel
def t154529 : CertTree := (.conflictDup 0 3 7 9)
theorem t154529_ok : checkTreeNode 12 85 12 [4,1,11,0,3,0,8,6,10,7,2] [] [] t154529 = true := by
  decide +kernel
def t154528 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t154528_ok : checkTreeNode 12 85 12 [4,1,0,0,3,0,8,6,10,7,2] [11] [] t154528 = true := by
  decide +kernel
def t154527 : CertTree := (.conflictDup 5 7 8 10)
theorem t154527_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,8,6,11,7,2] [] [] t154527 = true := by
  decide +kernel
def t154526 : CertTree := (.conflictDup 3 5 6 8)
theorem t154526_ok : checkTreeNode 12 85 12 [4,1,0,11,3,10,8,6,0,7,2] [] [] t154526 = true := by
  decide +kernel
def t154525 : CertTree := (.advance 1 3 t184126)
theorem t154525_ok : checkTreeNode 12 85 12 [4,1,11,0,3,10,8,6,0,7,2] [] [] t154525 = true := by
  dsimp only [t154525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184126_ok]
  decide +kernel
def t154524 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154524_ok : checkTreeNode 12 85 12 [4,1,0,0,3,10,8,6,0,7,2] [11] [] t154524 = true := by
  decide +kernel
def t154523 : CertTree := (.branch false t184122 [(3,t184123),(5,t184124),(8,t184125)])
theorem t154523_ok : checkTreeNode 12 85 12 [4,1,10,0,3,0,8,6,0,7,2] [] [] t154523 = true := by
  dsimp only [t154523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184122_ok,t184123_ok,t184124_ok,t184125_ok]
  decide +kernel
def t154522 : CertTree := (.branch false t184118 [(2,t184119),(3,t184120),(6,t184121)])
theorem t154522_ok : checkTreeNode 12 85 12 [4,1,0,0,3,8,0,6,10,7,2] [] [] t154522 = true := by
  dsimp only [t154522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184118_ok,t184119_ok,t184120_ok,t184121_ok]
  decide +kernel
def t154521 : CertTree := (.branch false t184114 [(2,t184115),(3,t184116),(8,t184117)])
theorem t154521_ok : checkTreeNode 12 85 12 [4,1,0,0,3,8,10,6,0,7,2] [] [] t154521 = true := by
  dsimp only [t154521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184114_ok,t184115_ok,t184116_ok,t184117_ok]
  decide +kernel
def t154520 : CertTree := (.branch false t184110 [(2,t184111),(6,t184112),(8,t184113)])
theorem t154520_ok : checkTreeNode 12 85 12 [4,1,0,10,3,8,0,6,0,7,2] [] [] t154520 = true := by
  dsimp only [t154520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184110_ok,t184111_ok,t184112_ok,t184113_ok]
  decide +kernel
def t154519 : CertTree := (.branch false t184106 [(2,t184107),(5,t184108),(6,t184109)])
theorem t154519_ok : checkTreeNode 12 85 12 [4,1,0,8,3,0,0,6,10,7,2] [] [] t154519 = true := by
  dsimp only [t154519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184106_ok,t184107_ok,t184108_ok,t184109_ok]
  decide +kernel
def t154518 : CertTree := (.conflictDup 6 8 8 11)
theorem t154518_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,11,6,7,8,2] [] [] t154518 = true := by
  decide +kernel
def t154517 : CertTree := (.conflictDup 3 6 7 11)
theorem t154517_ok : checkTreeNode 12 85 12 [4,1,0,9,3,11,0,6,7,8,2] [] [] t154517 = true := by
  decide +kernel
def t154516 : CertTree := (.conflictDup 2 5 7 11)
theorem t154516_ok : checkTreeNode 12 85 12 [4,1,11,9,3,0,0,6,7,8,2] [] [] t154516 = true := by
  decide +kernel
def t154515 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t154515_ok : checkTreeNode 12 85 12 [4,1,0,9,3,0,0,6,7,8,2] [11] [] t154515 = true := by
  decide +kernel
def t154514 : CertTree := (.conflictDup 4 7 8 10)
theorem t154514_ok : checkTreeNode 12 85 12 [4,1,0,0,3,9,7,6,11,8,2] [] [] t154514 = true := by
  decide +kernel
def t154513 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a3c718830c2),(1429,p 0x4a52)] [])
theorem t154513_ok : checkTreeNode 12 85 12 [4,1,0,11,3,9,7,6,0,8,2] [] [] t154513 = true := by
  decide +kernel
def t154512 : CertTree := (.conflictDup 0 3 5 7)
theorem t154512_ok : checkTreeNode 12 85 12 [4,1,11,0,3,9,7,6,0,8,2] [] [] t154512 = true := by
  decide +kernel
def t154511 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154511_ok : checkTreeNode 12 85 12 [4,1,0,0,3,9,7,6,0,8,2] [11] [] t154511 = true := by
  decide +kernel
def t154510 : CertTree := (.branch false t184102 [(2,t184103),(3,t184104),(6,t184105)])
theorem t154510_ok : checkTreeNode 12 85 12 [4,1,0,0,3,7,0,6,8,9,2] [] [] t154510 = true := by
  dsimp only [t154510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184102_ok,t184103_ok,t184104_ok,t184105_ok]
  decide +kernel
def t114617 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t114617_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,10,6,8,7,2] [] [] t114617 = true := by
  decide +kernel
def t114616 : CertTree := (.branch false t154536 [(2,t154537),(3,t154538),(6,t154539)])
theorem t114616_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,0,6,8,7,2] [] [] t114616 = true := by
  dsimp only [t114616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154536_ok,t154537_ok,t154538_ok,t154539_ok]
  decide +kernel
def t114615 : CertTree := (.branch false t154532 [(2,t154533),(5,t154534),(6,t154535)])
theorem t114615_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,0,6,8,7,2] [] [] t114615 = true := by
  dsimp only [t114615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154532_ok,t154533_ok,t154534_ok,t154535_ok]
  decide +kernel
def t114614 : CertTree := (.conflictDup 0 3 8 10)
theorem t114614_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,0,6,8,7,2] [] [] t114614 = true := by
  decide +kernel
def t114613 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t114613_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,0,6,8,7,2] [10] [] t114613 = true := by
  decide +kernel
def t114612 : CertTree := (.branch false t154528 [(2,t154529),(3,t154530),(5,t154531)])
theorem t114612_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,8,6,10,7,2] [] [] t114612 = true := by
  dsimp only [t114612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154528_ok,t154529_ok,t154530_ok,t154531_ok]
  decide +kernel
def t114611 : CertTree := (.branch false t154524 [(2,t154525),(3,t154526),(8,t154527)])
theorem t114611_ok : checkTreeNode 12 85 11 [4,1,0,0,3,10,8,6,0,7,2] [] [] t114611 = true := by
  dsimp only [t114611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154524_ok,t154525_ok,t154526_ok,t154527_ok]
  decide +kernel
def t114610 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114610_ok : checkTreeNode 12 85 11 [4,1,0,10,3,0,8,6,0,7,2] [] [] t114610 = true := by
  decide +kernel
def t114609 : CertTree := (.advance 1 3 t154523)
theorem t114609_ok : checkTreeNode 12 85 11 [4,1,10,0,3,0,8,6,0,7,2] [] [] t114609 = true := by
  dsimp only [t114609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154523_ok]
  decide +kernel
def t114608 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114608_ok : checkTreeNode 12 85 11 [4,1,0,0,3,0,8,6,0,7,2] [10] [] t114608 = true := by
  decide +kernel
def t114607 : CertTree := (.advance 4 6 t154522)
theorem t114607_ok : checkTreeNode 12 85 11 [4,1,0,0,3,8,0,6,10,7,2] [] [] t114607 = true := by
  dsimp only [t114607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154522_ok]
  decide +kernel
def t114606 : CertTree := (.advance 4 6 t154521)
theorem t114606_ok : checkTreeNode 12 85 11 [4,1,0,0,3,8,10,6,0,7,2] [] [] t114606 = true := by
  dsimp only [t114606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154521_ok]
  decide +kernel
def t114605 : CertTree := (.advance 4 6 t154520)
theorem t114605_ok : checkTreeNode 12 85 11 [4,1,0,10,3,8,0,6,0,7,2] [] [] t114605 = true := by
  dsimp only [t114605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154520_ok]
  decide +kernel
def t114604 : CertTree := (.conflictDup 1 3 4 6)
theorem t114604_ok : checkTreeNode 12 85 11 [4,1,10,0,3,8,0,6,0,7,2] [] [] t114604 = true := by
  decide +kernel
def t114603 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114603_ok : checkTreeNode 12 85 11 [4,1,0,0,3,8,0,6,0,7,2] [10] [] t114603 = true := by
  decide +kernel
def t114602 : CertTree := (.advance 3 5 t154519)
theorem t114602_ok : checkTreeNode 12 85 11 [4,1,0,8,3,0,0,6,10,7,2] [] [] t114602 = true := by
  dsimp only [t114602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154519_ok]
  decide +kernel
def t114601 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t114601_ok : checkTreeNode 12 85 11 [4,1,0,8,3,0,10,6,0,7,2] [] [] t114601 = true := by
  decide +kernel
def t114600 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839439c82c518828c2),(1,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t114600_ok : checkTreeNode 12 85 11 [4,1,0,8,3,10,0,6,0,7,2] [] [] t114600 = true := by
  decide +kernel
def t114599 : CertTree := (.conflictDup 1 3 3 5)
theorem t114599_ok : checkTreeNode 12 85 11 [4,1,10,8,3,0,0,6,0,7,2] [] [] t114599 = true := by
  decide +kernel
def t114598 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t114598_ok : checkTreeNode 12 85 11 [4,1,0,8,3,0,0,6,0,7,2] [10] [] t114598 = true := by
  decide +kernel
def t114597 : CertTree := (.branch false t154515 [(2,t154516),(5,t154517),(6,t154518)])
theorem t114597_ok : checkTreeNode 12 85 11 [4,1,0,9,3,0,0,6,7,8,2] [] [] t114597 = true := by
  dsimp only [t114597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154515_ok,t154516_ok,t154517_ok,t154518_ok]
  decide +kernel
def t114596 : CertTree := (.branch false t154511 [(2,t154512),(3,t154513),(8,t154514)])
theorem t114596_ok : checkTreeNode 12 85 11 [4,1,0,0,3,9,7,6,0,8,2] [] [] t114596 = true := by
  dsimp only [t114596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154511_ok,t154512_ok,t154513_ok,t154514_ok]
  decide +kernel
def t114595 : CertTree := (.advance 9 11 t154510)
theorem t114595_ok : checkTreeNode 12 85 11 [4,1,0,0,3,7,0,6,8,9,2] [] [] t114595 = true := by
  dsimp only [t114595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154510_ok]
  decide +kernel
def t75437 : CertTree := (.branch false t114613 [(2,t114614),(3,t114615),(5,t114616),(6,t114617)])
theorem t75437_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,0,6,8,7,2] [] [] t75437 = true := by
  dsimp only [t75437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114613_ok,t114614_ok,t114615_ok,t114616_ok,t114617_ok]
  decide +kernel
def t75436 : CertTree := (.branch false t114608 [(2,t114609),(3,t114610),(5,t114611),(8,t114612)])
theorem t75436_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,8,6,0,7,2] [] [] t75436 = true := by
  dsimp only [t75436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114608_ok,t114609_ok,t114610_ok,t114611_ok,t114612_ok]
  decide +kernel
def t75435 : CertTree := (.branch false t114603 [(2,t114604),(3,t114605),(6,t114606),(8,t114607)])
theorem t75435_ok : checkTreeNode 12 85 10 [4,1,0,0,3,8,0,6,0,7,2] [] [] t75435 = true := by
  dsimp only [t75435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114603_ok,t114604_ok,t114605_ok,t114606_ok,t114607_ok]
  decide +kernel
def t75434 : CertTree := (.branch false t114598 [(2,t114599),(5,t114600),(6,t114601),(8,t114602)])
theorem t75434_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,0,6,0,7,2] [] [] t75434 = true := by
  dsimp only [t75434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114598_ok,t114599_ok,t114600_ok,t114601_ok,t114602_ok]
  decide +kernel
def t75433 : CertTree := (.conflictDup 6 8 8 10)
theorem t75433_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,9,6,7,8,2] [] [] t75433 = true := by
  decide +kernel
def t75432 : CertTree := (.dual 5 [(1,p 0x111ce60e728d1c318818c2),(1,p 0x739c58e18c4)] [])
theorem t75432_ok : checkTreeNode 12 85 10 [4,1,0,0,3,9,0,6,7,8,2] [] [] t75432 = true := by
  decide +kernel
def t75431 : CertTree := (.advance 9 11 t114597)
theorem t75431_ok : checkTreeNode 12 85 10 [4,1,0,9,3,0,0,6,7,8,2] [] [] t75431 = true := by
  dsimp only [t75431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114597_ok]
  decide +kernel
def t75430 : CertTree := (.conflictDup 1 3 9 11)
theorem t75430_ok : checkTreeNode 12 85 10 [4,1,9,0,3,0,0,6,7,8,2] [] [] t75430 = true := by
  decide +kernel
def t75429 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t75429_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,0,6,7,8,2] [9] [] t75429 = true := by
  decide +kernel
def t75428 : CertTree := (.conflictDup 4 6 9 11)
theorem t75428_ok : checkTreeNode 12 85 10 [4,1,0,0,3,8,0,6,7,9,2] [] [] t75428 = true := by
  decide +kernel
def t75427 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75427_ok : checkTreeNode 12 85 10 [4,1,0,0,3,8,9,6,7,0,2] [] [] t75427 = true := by
  decide +kernel
def t75426 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t75426_ok : checkTreeNode 12 85 10 [4,1,0,9,3,8,0,6,7,0,2] [] [] t75426 = true := by
  decide +kernel
def t75425 : CertTree := (.dual 10001 [(625,p 0xb96a48b520992730839468c41862082902),(938,p 0x5a944473982108),(2187,p 0x16a50739c2108)] [])
theorem t75425_ok : checkTreeNode 12 85 10 [4,1,9,0,3,8,0,6,7,0,2] [] [] t75425 = true := by
  decide +kernel
def t75424 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75424_ok : checkTreeNode 12 85 10 [4,1,0,0,3,8,0,6,7,0,2] [9] [] t75424 = true := by
  decide +kernel
def t75423 : CertTree := (.conflictDup 3 5 9 11)
theorem t75423_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,0,6,7,9,2] [] [] t75423 = true := by
  decide +kernel
def t75422 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t75422_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,9,6,7,0,2] [] [] t75422 = true := by
  decide +kernel
def t75421 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t75421_ok : checkTreeNode 12 85 10 [4,1,0,8,3,9,0,6,7,0,2] [] [] t75421 = true := by
  decide +kernel
def t75420 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t75420_ok : checkTreeNode 12 85 10 [4,1,9,8,3,0,0,6,7,0,2] [] [] t75420 = true := by
  decide +kernel
def t75419 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t75419_ok : checkTreeNode 12 85 10 [4,1,0,8,3,0,0,6,7,0,2] [9] [] t75419 = true := by
  decide +kernel
def t75418 : CertTree := (.dual 8 [(1,p 0x990628d2c518820c2)] [])
theorem t75418_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,7,6,9,8,2] [] [] t75418 = true := by
  decide +kernel
def t75417 : CertTree := (.advance 9 11 t114596)
theorem t75417_ok : checkTreeNode 12 85 10 [4,1,0,0,3,9,7,6,0,8,2] [] [] t75417 = true := by
  dsimp only [t75417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114596_ok]
  decide +kernel
def t75416 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t75416_ok : checkTreeNode 12 85 10 [4,1,0,9,3,0,7,6,0,8,2] [] [] t75416 = true := by
  decide +kernel
def t75415 : CertTree := (.conflictDup 1 3 9 11)
theorem t75415_ok : checkTreeNode 12 85 10 [4,1,9,0,3,0,7,6,0,8,2] [] [] t75415 = true := by
  decide +kernel
def t75414 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75414_ok : checkTreeNode 12 85 10 [4,1,0,0,3,0,7,6,0,8,2] [9] [] t75414 = true := by
  decide +kernel
def t75413 : CertTree := (.advance 4 6 t114595)
theorem t75413_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,0,6,8,9,2] [] [] t75413 = true := by
  dsimp only [t75413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114595_ok]
  decide +kernel
def t75412 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t75412_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,9,6,8,0,2] [] [] t75412 = true := by
  decide +kernel
def t75411 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t75411_ok : checkTreeNode 12 85 10 [4,1,0,9,3,7,0,6,8,0,2] [] [] t75411 = true := by
  decide +kernel
def t75410 : CertTree := (.conflictDup 0 3 7 9)
theorem t75410_ok : checkTreeNode 12 85 10 [4,1,9,0,3,7,0,6,8,0,2] [] [] t75410 = true := by
  decide +kernel
def t75409 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t75409_ok : checkTreeNode 12 85 10 [4,1,0,0,3,7,0,6,8,0,2] [9] [] t75409 = true := by
  decide +kernel
def t40584 : CertTree := (.advance 9 11 t75437)
theorem t40584_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,6,8,7,2] [] [] t40584 = true := by
  dsimp only [t40584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75437_ok]
  decide +kernel
def t40583 : CertTree := (.advance 9 11 t75436)
theorem t40583_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,8,6,0,7,2] [] [] t40583 = true := by
  dsimp only [t40583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75436_ok]
  decide +kernel
def t40582 : CertTree := (.advance 9 11 t75435)
theorem t40582_ok : checkTreeNode 12 85 9 [4,1,0,0,3,8,0,6,0,7,2] [] [] t40582 = true := by
  dsimp only [t40582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75435_ok]
  decide +kernel
def t40581 : CertTree := (.advance 9 11 t75434)
theorem t40581_ok : checkTreeNode 12 85 9 [4,1,0,8,3,0,0,6,0,7,2] [] [] t40581 = true := by
  dsimp only [t40581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75434_ok]
  decide +kernel
def t40580 : CertTree := (.conflictDup 1 3 9 11)
theorem t40580_ok : checkTreeNode 12 85 9 [4,1,8,0,3,0,0,6,0,7,2] [] [] t40580 = true := by
  decide +kernel
def t40579 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40579_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,6,0,7,2] [8] [] t40579 = true := by
  decide +kernel
def t40578 : CertTree := (.branch false t75429 [(2,t75430),(3,t75431),(5,t75432),(6,t75433)])
theorem t40578_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,6,7,8,2] [] [] t40578 = true := by
  dsimp only [t40578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75429_ok,t75430_ok,t75431_ok,t75432_ok,t75433_ok]
  decide +kernel
def t40577 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40577_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,8,6,7,0,2] [] [] t40577 = true := by
  decide +kernel
def t40576 : CertTree := (.branch false t75424 [(2,t75425),(3,t75426),(6,t75427),(9,t75428)])
theorem t40576_ok : checkTreeNode 12 85 9 [4,1,0,0,3,8,0,6,7,0,2] [] [] t40576 = true := by
  dsimp only [t40576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75424_ok,t75425_ok,t75426_ok,t75427_ok,t75428_ok]
  decide +kernel
def t40575 : CertTree := (.branch false t75419 [(2,t75420),(5,t75421),(6,t75422),(9,t75423)])
theorem t40575_ok : checkTreeNode 12 85 9 [4,1,0,8,3,0,0,6,7,0,2] [] [] t40575 = true := by
  dsimp only [t40575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75419_ok,t75420_ok,t75421_ok,t75422_ok,t75423_ok]
  decide +kernel
def t40574 : CertTree := (.conflictDup 0 3 7 9)
theorem t40574_ok : checkTreeNode 12 85 9 [4,1,8,0,3,0,0,6,7,0,2] [] [] t40574 = true := by
  decide +kernel
def t40573 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t40573_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,0,6,7,0,2] [8] [] t40573 = true := by
  decide +kernel
def t40572 : CertTree := (.branch false t75414 [(2,t75415),(3,t75416),(5,t75417),(8,t75418)])
theorem t40572_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,7,6,0,8,2] [] [] t40572 = true := by
  dsimp only [t40572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75414_ok,t75415_ok,t75416_ok,t75417_ok,t75418_ok]
  decide +kernel
def t40571 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40571_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,7,6,8,0,2] [] [] t40571 = true := by
  decide +kernel
def t40570 : CertTree := (.dual 9999 [(588,p 0x175cb4a05a4e292612929134618828c2),(588,p 0x2ea92940b1c318818c2),(589,p 0x2e992940b1c318818c2)] [])
theorem t40570_ok : checkTreeNode 12 85 9 [4,1,0,0,3,8,7,6,0,0,2] [] [] t40570 = true := by
  decide +kernel
def t40569 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40569_ok : checkTreeNode 12 85 9 [4,1,0,8,3,0,7,6,0,0,2] [] [] t40569 = true := by
  decide +kernel
def t40568 : CertTree := (.conflictDup 0 3 6 8)
theorem t40568_ok : checkTreeNode 12 85 9 [4,1,8,0,3,0,7,6,0,0,2] [] [] t40568 = true := by
  decide +kernel
def t40567 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t40567_ok : checkTreeNode 12 85 9 [4,1,0,0,3,0,7,6,0,0,2] [8] [] t40567 = true := by
  decide +kernel
def t40566 : CertTree := (.conflictDup 4 6 9 11)
theorem t40566_ok : checkTreeNode 12 85 9 [4,1,0,0,3,7,0,6,0,8,2] [] [] t40566 = true := by
  decide +kernel
def t40565 : CertTree := (.branch false t75409 [(2,t75410),(3,t75411),(6,t75412),(9,t75413)])
theorem t40565_ok : checkTreeNode 12 85 9 [4,1,0,0,3,7,0,6,8,0,2] [] [] t40565 = true := by
  dsimp only [t40565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75409_ok,t75410_ok,t75411_ok,t75412_ok,t75413_ok]
  decide +kernel
def t40564 : CertTree := (.dual 9999 [(588,p 0x175cb4a05a4e292612929134618828c2),(588,p 0x2ea92940b1c318818c2),(589,p 0x2e992940b1c318818c2)] [])
theorem t40564_ok : checkTreeNode 12 85 9 [4,1,0,0,3,7,8,6,0,0,2] [] [] t40564 = true := by
  decide +kernel
def t40563 : CertTree := (.dual 10000 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0992730839439c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t40563_ok : checkTreeNode 12 85 9 [4,1,0,8,3,7,0,6,0,0,2] [] [] t40563 = true := by
  decide +kernel
def t40562 : CertTree := (.dual 16 [(1,p 0x175cb4a0992730839468c41862082902),(3,p 0x2e992940839c2108),(2,p 0xb92948739c2108)] [])
theorem t40562_ok : checkTreeNode 12 85 9 [4,1,8,0,3,7,0,6,0,0,2] [] [] t40562 = true := by
  decide +kernel
def t40561 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40561_ok : checkTreeNode 12 85 9 [4,1,0,0,3,7,0,6,0,0,2] [8] [] t40561 = true := by
  decide +kernel
def t19942 : CertTree := (.branch false t40579 [(2,t40580),(3,t40581),(5,t40582),(6,t40583),(8,t40584)])
theorem t19942_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,0,6,0,7,2] [] [] t19942 = true := by
  dsimp only [t19942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40579_ok,t40580_ok,t40581_ok,t40582_ok,t40583_ok,t40584_ok]
  decide +kernel
def t19941 : CertTree := (.branch false t40573 [(2,t40574),(3,t40575),(5,t40576),(6,t40577),(9,t40578)])
theorem t19941_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,0,6,7,0,2] [] [] t19941 = true := by
  dsimp only [t19941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40573_ok,t40574_ok,t40575_ok,t40576_ok,t40577_ok,t40578_ok]
  decide +kernel
def t19940 : CertTree := (.branch false t40567 [(2,t40568),(3,t40569),(5,t40570),(8,t40571),(9,t40572)])
theorem t19940_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,7,6,0,0,2] [] [] t19940 = true := by
  dsimp only [t19940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40567_ok,t40568_ok,t40569_ok,t40570_ok,t40571_ok,t40572_ok]
  decide +kernel
def t19939 : CertTree := (.branch false t40561 [(2,t40562),(3,t40563),(6,t40564),(8,t40565),(9,t40566)])
theorem t19939_ok : checkTreeNode 12 85 8 [4,1,0,0,3,7,0,6,0,0,2] [] [] t19939 = true := by
  dsimp only [t19939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40561_ok,t40562_ok,t40563_ok,t40564_ok,t40565_ok,t40566_ok]
  decide +kernel
def t19938 : CertTree := (.dual 10000 [(833,p 0x2eb96941344831439882c518828c2),(278,p 0x2eb96941344731431882c518828c2),(1667,p 0x1725291e318c)] [])
theorem t19938_ok : checkTreeNode 12 85 8 [4,1,0,7,3,0,0,6,0,0,2] [] [] t19938 = true := by
  decide +kernel
def t19937 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t19937_ok : checkTreeNode 12 85 8 [4,1,7,0,3,0,0,6,0,0,2] [] [] t19937 = true := by
  decide +kernel
def t19936 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t19936_ok : checkTreeNode 12 85 8 [4,1,0,0,3,0,0,6,0,0,2] [7] [] t19936 = true := by
  decide +kernel
def t9121 : CertTree := (.branch false t19936 [(2,t19937),(3,t19938),(5,t19939),(6,t19940),(8,t19941),(9,t19942)])
theorem t9121_ok : checkTreeNode 12 85 7 [4,1,0,0,3,0,0,6,0,0,2] [] [] t9121 = true := by
  dsimp only [t9121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19936_ok,t19937_ok,t19938_ok,t19939_ok,t19940_ok,t19941_ok,t19942_ok]
  decide +kernel
end Pure12L85
