import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211031 : CertTree := (.conflictDup 1 4 7 11)
theorem t211031_ok : checkTreeNode 12 85 18 [1,5,9,17,3,4,12,8,10,11,2] [] [] t211031 = true := by
  decide +kernel
def t211030 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211030_ok : checkTreeNode 12 85 18 [1,5,9,0,3,4,12,8,10,11,2] [17] [] t211030 = true := by
  decide +kernel
def t210584 : CertTree := (.conflictDup 3 5 8 10)
theorem t210584_ok : checkTreeNode 12 85 17 [1,5,9,16,3,4,13,12,11,8,2] [] [] t210584 = true := by
  decide +kernel
def t210583 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210583_ok : checkTreeNode 12 85 17 [1,5,9,0,3,4,13,12,11,8,2] [16] [] t210583 = true := by
  decide +kernel
def t210582 : CertTree := (.branch false t211030 [(3,t211031)])
theorem t210582_ok : checkTreeNode 12 85 17 [1,5,9,0,3,4,12,8,10,11,2] [] [] t210582 = true := by
  dsimp only [t210582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211030_ok,t211031_ok]
  decide +kernel
def t209298 : CertTree := (.branch false t210583 [(3,t210584)])
theorem t209298_ok : checkTreeNode 12 85 16 [1,5,9,0,3,4,13,12,11,8,2] [] [] t209298 = true := by
  dsimp only [t209298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210583_ok,t210584_ok]
  decide +kernel
def t209297 : CertTree := (.advance 5 7 t210582)
theorem t209297_ok : checkTreeNode 12 85 16 [1,5,9,0,3,4,12,8,10,11,2] [] [] t209297 = true := by
  dsimp only [t209297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210582_ok]
  decide +kernel
def t209296 : CertTree := (.conflictDup 5 7 8 10)
theorem t209296_ok : checkTreeNode 12 85 16 [1,5,8,0,3,4,15,11,9,10,2] [] [] t209296 = true := by
  decide +kernel
def t209295 : CertTree := (.conflictDup 0 5 7 11)
theorem t209295_ok : checkTreeNode 12 85 16 [1,5,8,15,3,4,0,11,9,10,2] [] [] t209295 = true := by
  decide +kernel
def t209294 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209294_ok : checkTreeNode 12 85 16 [1,5,8,0,3,4,0,11,9,10,2] [15] [] t209294 = true := by
  decide +kernel
def t205253 : CertTree := (.advance 0 3 t209298)
theorem t205253_ok : checkTreeNode 12 85 15 [1,5,9,0,3,4,13,12,11,8,2] [] [] t205253 = true := by
  dsimp only [t205253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209298_ok]
  decide +kernel
def t205252 : CertTree := (.advance 0 3 t209297)
theorem t205252_ok : checkTreeNode 12 85 15 [1,5,9,0,3,4,12,8,10,11,2] [] [] t205252 = true := by
  dsimp only [t205252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209297_ok]
  decide +kernel
def t205251 : CertTree := (.branch false t209294 [(3,t209295),(6,t209296)])
theorem t205251_ok : checkTreeNode 12 85 15 [1,5,8,0,3,4,0,11,9,10,2] [] [] t205251 = true := by
  dsimp only [t205251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209294_ok,t209295_ok,t209296_ok]
  decide +kernel
def t194615 : CertTree := (.conflictDup 5 7 8 10)
theorem t194615_ok : checkTreeNode 12 85 14 [1,5,0,11,3,4,13,12,9,8,2] [] [] t194615 = true := by
  decide +kernel
def t194614 : CertTree := (.conflictDup 0 3 8 11)
theorem t194614_ok : checkTreeNode 12 85 14 [1,5,13,11,3,4,0,12,9,8,2] [] [] t194614 = true := by
  decide +kernel
def t194613 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194613_ok : checkTreeNode 12 85 14 [1,5,0,11,3,4,0,12,9,8,2] [13] [] t194613 = true := by
  decide +kernel
def t194612 : CertTree := (.conflictDup 4 7 7 9)
theorem t194612_ok : checkTreeNode 12 85 14 [1,5,12,0,3,4,13,9,11,8,2] [] [] t194612 = true := by
  decide +kernel
def t194611 : CertTree := (.conflictDup 1 4 7 11)
theorem t194611_ok : checkTreeNode 12 85 14 [1,5,12,13,3,4,0,9,11,8,2] [] [] t194611 = true := by
  decide +kernel
def t194610 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194610_ok : checkTreeNode 12 85 14 [1,5,12,0,3,4,0,9,11,8,2] [13] [] t194610 = true := by
  decide +kernel
def t194609 : CertTree := (.conflictDup 6 8 8 11)
theorem t194609_ok : checkTreeNode 12 85 14 [1,5,0,11,3,4,13,9,12,8,2] [] [] t194609 = true := by
  decide +kernel
def t194608 : CertTree := (.conflictDup 2 6 7 11)
theorem t194608_ok : checkTreeNode 12 85 14 [1,5,13,11,3,4,0,9,12,8,2] [] [] t194608 = true := by
  decide +kernel
def t194607 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194607_ok : checkTreeNode 12 85 14 [1,5,0,11,3,4,0,9,12,8,2] [13] [] t194607 = true := by
  decide +kernel
def t194606 : CertTree := (.conflictDup 6 8 8 10)
theorem t194606_ok : checkTreeNode 12 85 14 [1,5,0,11,3,4,12,9,13,8,2] [] [] t194606 = true := by
  decide +kernel
def t194605 : CertTree := (.conflictDup 0 3 4 7)
theorem t194605_ok : checkTreeNode 12 85 14 [1,5,13,11,3,4,12,9,0,8,2] [] [] t194605 = true := by
  decide +kernel
def t194604 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194604_ok : checkTreeNode 12 85 14 [1,5,0,11,3,4,12,9,0,8,2] [13] [] t194604 = true := by
  decide +kernel
def t194603 : CertTree := (.conflictDup 6 8 8 11)
theorem t194603_ok : checkTreeNode 12 85 14 [1,5,11,0,3,4,13,9,12,8,2] [] [] t194603 = true := by
  decide +kernel
def t194602 : CertTree := (.conflictDup 3 6 8 10)
theorem t194602_ok : checkTreeNode 12 85 14 [1,5,11,13,3,4,0,9,12,8,2] [] [] t194602 = true := by
  decide +kernel
def t194601 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194601_ok : checkTreeNode 12 85 14 [1,5,11,0,3,4,0,9,12,8,2] [13] [] t194601 = true := by
  decide +kernel
def t194600 : CertTree := (.advance 1 3 t205253)
theorem t194600_ok : checkTreeNode 12 85 14 [1,5,9,0,3,4,13,12,11,8,2] [] [] t194600 = true := by
  dsimp only [t194600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205253_ok]
  decide +kernel
def t194599 : CertTree := (.conflictDup 0 5 7 10)
theorem t194599_ok : checkTreeNode 12 85 14 [1,5,9,13,3,4,0,12,11,8,2] [] [] t194599 = true := by
  decide +kernel
def t194598 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194598_ok : checkTreeNode 12 85 14 [1,5,9,0,3,4,0,12,11,8,2] [13] [] t194598 = true := by
  decide +kernel
def t194597 : CertTree := (.conflictDup 4 7 8 10)
theorem t194597_ok : checkTreeNode 12 85 14 [1,5,9,0,3,4,13,11,12,8,2] [] [] t194597 = true := by
  decide +kernel
def t194596 : CertTree := (.conflictDup 2 4 8 11)
theorem t194596_ok : checkTreeNode 12 85 14 [1,5,9,13,3,4,0,11,12,8,2] [] [] t194596 = true := by
  decide +kernel
def t194595 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194595_ok : checkTreeNode 12 85 14 [1,5,9,0,3,4,0,11,12,8,2] [13] [] t194595 = true := by
  decide +kernel
def t194594 : CertTree := (.conflictDup 5 7 8 10)
theorem t194594_ok : checkTreeNode 12 85 14 [1,5,10,0,3,4,13,12,8,9,2] [] [] t194594 = true := by
  decide +kernel
def t194593 : CertTree := (.conflictDup 1 5 7 11)
theorem t194593_ok : checkTreeNode 12 85 14 [1,5,10,13,3,4,0,12,8,9,2] [] [] t194593 = true := by
  decide +kernel
def t194592 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194592_ok : checkTreeNode 12 85 14 [1,5,10,0,3,4,0,12,8,9,2] [13] [] t194592 = true := by
  decide +kernel
def t194591 : CertTree := (.conflictDup 4 7 8 11)
theorem t194591_ok : checkTreeNode 12 85 14 [1,5,9,0,3,4,13,11,8,10,2] [] [] t194591 = true := by
  decide +kernel
def t194590 : CertTree := (.conflictDup 3 6 8 11)
theorem t194590_ok : checkTreeNode 12 85 14 [1,5,9,13,3,4,0,11,8,10,2] [] [] t194590 = true := by
  decide +kernel
def t194589 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194589_ok : checkTreeNode 12 85 14 [1,5,9,0,3,4,0,11,8,10,2] [13] [] t194589 = true := by
  decide +kernel
def t194588 : CertTree := (.conflictDup 6 8 8 10)
theorem t194588_ok : checkTreeNode 12 85 14 [1,5,10,0,3,4,13,8,12,9,2] [] [] t194588 = true := by
  decide +kernel
def t194587 : CertTree := (.conflictDup 2 4 8 11)
theorem t194587_ok : checkTreeNode 12 85 14 [1,5,10,13,3,4,0,8,12,9,2] [] [] t194587 = true := by
  decide +kernel
def t194586 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194586_ok : checkTreeNode 12 85 14 [1,5,10,0,3,4,0,8,12,9,2] [13] [] t194586 = true := by
  decide +kernel
def t194585 : CertTree := (.conflictDup 6 8 8 11)
theorem t194585_ok : checkTreeNode 12 85 14 [1,5,0,11,3,4,13,8,9,10,2] [] [] t194585 = true := by
  decide +kernel
def t194584 : CertTree := (.conflictDup 0 3 8 10)
theorem t194584_ok : checkTreeNode 12 85 14 [1,5,13,11,3,4,0,8,9,10,2] [] [] t194584 = true := by
  decide +kernel
def t194583 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194583_ok : checkTreeNode 12 85 14 [1,5,0,11,3,4,0,8,9,10,2] [13] [] t194583 = true := by
  decide +kernel
def t194582 : CertTree := (.conflictDup 6 8 8 10)
theorem t194582_ok : checkTreeNode 12 85 14 [1,5,9,0,3,4,13,8,11,10,2] [] [] t194582 = true := by
  decide +kernel
def t194581 : CertTree := (.conflictDup 0 5 7 11)
theorem t194581_ok : checkTreeNode 12 85 14 [1,5,9,13,3,4,0,8,11,10,2] [] [] t194581 = true := by
  decide +kernel
def t194580 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194580_ok : checkTreeNode 12 85 14 [1,5,9,0,3,4,0,8,11,10,2] [13] [] t194580 = true := by
  decide +kernel
def t194579 : CertTree := (.advance 1 3 t205252)
theorem t194579_ok : checkTreeNode 12 85 14 [1,5,9,0,3,4,12,8,10,11,2] [] [] t194579 = true := by
  dsimp only [t194579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205252_ok]
  decide +kernel
def t194578 : CertTree := (.advance 0 3 t205251)
theorem t194578_ok : checkTreeNode 12 85 14 [1,5,8,0,3,4,0,11,9,10,2] [] [] t194578 = true := by
  dsimp only [t194578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205251_ok]
  decide +kernel
def t173129 : CertTree := (.conflictDup 4 7 8 11)
theorem t173129_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,12,11,9,8,2] [] [] t173129 = true := by
  decide +kernel
def t173128 : CertTree := (.conflictDup 3 6 8 11)
theorem t173128_ok : checkTreeNode 12 85 13 [1,5,0,12,3,4,0,11,9,8,2] [] [] t173128 = true := by
  decide +kernel
def t173127 : CertTree := (.conflictDup 1 3 8 10)
theorem t173127_ok : checkTreeNode 12 85 13 [1,5,12,0,3,4,0,11,9,8,2] [] [] t173127 = true := by
  decide +kernel
def t173126 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173126_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,0,11,9,8,2] [12] [] t173126 = true := by
  decide +kernel
def t173125 : CertTree := (.branch false t194613 [(2,t194614),(6,t194615)])
theorem t173125_ok : checkTreeNode 12 85 13 [1,5,0,11,3,4,0,12,9,8,2] [] [] t173125 = true := by
  dsimp only [t173125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194613_ok,t194614_ok,t194615_ok]
  decide +kernel
def t173124 : CertTree := (.conflictDup 4 7 8 11)
theorem t173124_ok : checkTreeNode 12 85 13 [1,5,0,11,3,4,12,0,9,8,2] [] [] t173124 = true := by
  decide +kernel
def t173123 : CertTree := (.conflictDup 1 3 8 10)
theorem t173123_ok : checkTreeNode 12 85 13 [1,5,12,11,3,4,0,0,9,8,2] [] [] t173123 = true := by
  decide +kernel
def t173122 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t173122_ok : checkTreeNode 12 85 13 [1,5,0,11,3,4,0,0,9,8,2] [12] [] t173122 = true := by
  decide +kernel
def t173121 : CertTree := (.conflictDup 6 8 8 11)
theorem t173121_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,12,9,11,8,2] [] [] t173121 = true := by
  decide +kernel
def t173120 : CertTree := (.conflictDup 3 6 8 10)
theorem t173120_ok : checkTreeNode 12 85 13 [1,5,0,12,3,4,0,9,11,8,2] [] [] t173120 = true := by
  decide +kernel
def t173119 : CertTree := (.branch false t194610 [(3,t194611),(6,t194612)])
theorem t173119_ok : checkTreeNode 12 85 13 [1,5,12,0,3,4,0,9,11,8,2] [] [] t173119 = true := by
  dsimp only [t173119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194610_ok,t194611_ok,t194612_ok]
  decide +kernel
def t173118 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173118_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,0,9,11,8,2] [12] [] t173118 = true := by
  decide +kernel
def t173117 : CertTree := (.conflictDup 6 8 8 10)
theorem t173117_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,11,9,12,8,2] [] [] t173117 = true := by
  decide +kernel
def t173116 : CertTree := (.conflictDup 3 5 5 7)
theorem t173116_ok : checkTreeNode 12 85 13 [1,5,0,12,3,4,11,9,0,8,2] [] [] t173116 = true := by
  decide +kernel
def t173115 : CertTree := (.conflictDup 0 3 4 7)
theorem t173115_ok : checkTreeNode 12 85 13 [1,5,12,0,3,4,11,9,0,8,2] [] [] t173115 = true := by
  decide +kernel
def t173114 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173114_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,11,9,0,8,2] [12] [] t173114 = true := by
  decide +kernel
def t173113 : CertTree := (.branch false t194607 [(2,t194608),(6,t194609)])
theorem t173113_ok : checkTreeNode 12 85 13 [1,5,0,11,3,4,0,9,12,8,2] [] [] t173113 = true := by
  dsimp only [t173113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194607_ok,t194608_ok,t194609_ok]
  decide +kernel
def t173112 : CertTree := (.branch false t194604 [(2,t194605),(8,t194606)])
theorem t173112_ok : checkTreeNode 12 85 13 [1,5,0,11,3,4,12,9,0,8,2] [] [] t173112 = true := by
  dsimp only [t173112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194604_ok,t194605_ok,t194606_ok]
  decide +kernel
def t173111 : CertTree := (.conflictDup 0 3 3 6)
theorem t173111_ok : checkTreeNode 12 85 13 [1,5,12,11,3,4,0,9,0,8,2] [] [] t173111 = true := by
  decide +kernel
def t173110 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173110_ok : checkTreeNode 12 85 13 [1,5,0,11,3,4,0,9,0,8,2] [12] [] t173110 = true := by
  decide +kernel
def t173109 : CertTree := (.branch false t194601 [(3,t194602),(6,t194603)])
theorem t173109_ok : checkTreeNode 12 85 13 [1,5,11,0,3,4,0,9,12,8,2] [] [] t173109 = true := by
  dsimp only [t173109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194601_ok,t194602_ok,t194603_ok]
  decide +kernel
def t173108 : CertTree := (.conflictDup 1 3 5 7)
theorem t173108_ok : checkTreeNode 12 85 13 [1,5,11,0,3,4,12,9,0,8,2] [] [] t173108 = true := by
  decide +kernel
def t173107 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t173107_ok : checkTreeNode 12 85 13 [1,5,11,12,3,4,0,9,0,8,2] [] [] t173107 = true := by
  decide +kernel
def t173106 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173106_ok : checkTreeNode 12 85 13 [1,5,11,0,3,4,0,9,0,8,2] [12] [] t173106 = true := by
  decide +kernel
def t173105 : CertTree := (.conflictDup 6 8 8 10)
theorem t173105_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,9,11,12,8,2] [] [] t173105 = true := by
  decide +kernel
def t173104 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t173104_ok : checkTreeNode 12 85 13 [1,5,0,12,3,4,9,11,0,8,2] [] [] t173104 = true := by
  decide +kernel
def t173103 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t173103_ok : checkTreeNode 12 85 13 [1,5,12,0,3,4,9,11,0,8,2] [] [] t173103 = true := by
  decide +kernel
def t173102 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173102_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,9,11,0,8,2] [12] [] t173102 = true := by
  decide +kernel
def t173101 : CertTree := (.branch false t194598 [(3,t194599),(6,t194600)])
theorem t173101_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,0,12,11,8,2] [] [] t173101 = true := by
  dsimp only [t173101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194598_ok,t194599_ok,t194600_ok]
  decide +kernel
def t173100 : CertTree := (.conflictDup 4 7 8 10)
theorem t173100_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,12,0,11,8,2] [] [] t173100 = true := by
  decide +kernel
def t173099 : CertTree := (.conflictDup 2 4 8 11)
theorem t173099_ok : checkTreeNode 12 85 13 [1,5,9,12,3,4,0,0,11,8,2] [] [] t173099 = true := by
  decide +kernel
def t173098 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t173098_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,0,0,11,8,2] [12] [] t173098 = true := by
  decide +kernel
def t173097 : CertTree := (.branch false t194595 [(3,t194596),(6,t194597)])
theorem t173097_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,0,11,12,8,2] [] [] t173097 = true := by
  dsimp only [t173097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194595_ok,t194596_ok,t194597_ok]
  decide +kernel
def t173096 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t173096_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,12,11,0,8,2] [] [] t173096 = true := by
  decide +kernel
def t173095 : CertTree := (.conflictDup 0 3 3 5)
theorem t173095_ok : checkTreeNode 12 85 13 [1,5,9,12,3,4,0,11,0,8,2] [] [] t173095 = true := by
  decide +kernel
def t173094 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173094_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,0,11,0,8,2] [12] [] t173094 = true := by
  decide +kernel
def t173093 : CertTree := (.conflictDup 4 7 8 11)
theorem t173093_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,12,10,8,9,2] [] [] t173093 = true := by
  decide +kernel
def t173092 : CertTree := (.conflictDup 3 6 8 11)
theorem t173092_ok : checkTreeNode 12 85 13 [1,5,0,12,3,4,0,10,8,9,2] [] [] t173092 = true := by
  decide +kernel
def t173091 : CertTree := (.conflictDup 1 3 8 10)
theorem t173091_ok : checkTreeNode 12 85 13 [1,5,12,0,3,4,0,10,8,9,2] [] [] t173091 = true := by
  decide +kernel
def t173090 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173090_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,0,10,8,9,2] [12] [] t173090 = true := by
  decide +kernel
def t173089 : CertTree := (.branch false t194592 [(3,t194593),(6,t194594)])
theorem t173089_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,0,12,8,9,2] [] [] t173089 = true := by
  dsimp only [t173089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194592_ok,t194593_ok,t194594_ok]
  decide +kernel
def t173088 : CertTree := (.conflictDup 4 7 8 11)
theorem t173088_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,12,0,8,9,2] [] [] t173088 = true := by
  decide +kernel
def t173087 : CertTree := (.conflictDup 3 6 8 11)
theorem t173087_ok : checkTreeNode 12 85 13 [1,5,10,12,3,4,0,0,8,9,2] [] [] t173087 = true := by
  decide +kernel
def t173086 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t173086_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,0,0,8,9,2] [12] [] t173086 = true := by
  decide +kernel
def t173085 : CertTree := (.conflictDup 6 8 8 11)
theorem t173085_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,12,9,8,11,2] [] [] t173085 = true := by
  decide +kernel
def t173084 : CertTree := (.conflictDup 3 6 8 10)
theorem t173084_ok : checkTreeNode 12 85 13 [1,5,10,12,3,4,0,9,8,11,2] [] [] t173084 = true := by
  decide +kernel
def t173083 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t173083_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,0,9,8,11,2] [12] [] t173083 = true := by
  decide +kernel
def t173082 : CertTree := (.branch false t194589 [(3,t194590),(6,t194591)])
theorem t173082_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,0,11,8,10,2] [] [] t173082 = true := by
  dsimp only [t173082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194589_ok,t194590_ok,t194591_ok]
  decide +kernel
def t173081 : CertTree := (.conflictDup 4 7 8 10)
theorem t173081_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,12,10,8,11,2] [] [] t173081 = true := by
  decide +kernel
def t173080 : CertTree := (.conflictDup 2 4 8 11)
theorem t173080_ok : checkTreeNode 12 85 13 [1,5,9,12,3,4,0,10,8,11,2] [] [] t173080 = true := by
  decide +kernel
def t173079 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t173079_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,0,10,8,11,2] [12] [] t173079 = true := by
  decide +kernel
def t173078 : CertTree := (.conflictDup 4 7 8 10)
theorem t173078_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,12,8,10,9,2] [] [] t173078 = true := by
  decide +kernel
def t173077 : CertTree := (.conflictDup 3 6 8 10)
theorem t173077_ok : checkTreeNode 12 85 13 [1,5,0,12,3,4,0,8,10,9,2] [] [] t173077 = true := by
  decide +kernel
def t173076 : CertTree := (.conflictDup 0 3 7 9)
theorem t173076_ok : checkTreeNode 12 85 13 [1,5,12,0,3,4,0,8,10,9,2] [] [] t173076 = true := by
  decide +kernel
def t173075 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173075_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,0,8,10,9,2] [12] [] t173075 = true := by
  decide +kernel
def t173074 : CertTree := (.dual 9999 [(3333,p 0xd1c318818c2)] [])
theorem t173074_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,10,8,12,9,2] [] [] t173074 = true := by
  decide +kernel
def t173073 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t173073_ok : checkTreeNode 12 85 13 [1,5,0,12,3,4,10,8,0,9,2] [] [] t173073 = true := by
  decide +kernel
def t173072 : CertTree := (.conflictDup 0 3 6 8)
theorem t173072_ok : checkTreeNode 12 85 13 [1,5,12,0,3,4,10,8,0,9,2] [] [] t173072 = true := by
  decide +kernel
def t173071 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173071_ok : checkTreeNode 12 85 13 [1,5,0,0,3,4,10,8,0,9,2] [12] [] t173071 = true := by
  decide +kernel
def t173070 : CertTree := (.branch false t194586 [(3,t194587),(6,t194588)])
theorem t173070_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,0,8,12,9,2] [] [] t173070 = true := by
  dsimp only [t173070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194586_ok,t194587_ok,t194588_ok]
  decide +kernel
def t173069 : CertTree := (.conflictDup 0 3 5 7)
theorem t173069_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,12,8,0,9,2] [] [] t173069 = true := by
  decide +kernel
def t173068 : CertTree := (.conflictDup 1 3 3 5)
theorem t173068_ok : checkTreeNode 12 85 13 [1,5,10,12,3,4,0,8,0,9,2] [] [] t173068 = true := by
  decide +kernel
def t173067 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173067_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,0,8,0,9,2] [12] [] t173067 = true := by
  decide +kernel
def t173066 : CertTree := (.branch false t194583 [(2,t194584),(6,t194585)])
theorem t173066_ok : checkTreeNode 12 85 13 [1,5,0,11,3,4,0,8,9,10,2] [] [] t173066 = true := by
  dsimp only [t173066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194583_ok,t194584_ok,t194585_ok]
  decide +kernel
def t173065 : CertTree := (.conflictDup 6 8 8 10)
theorem t173065_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,12,8,9,11,2] [] [] t173065 = true := by
  decide +kernel
def t173064 : CertTree := (.conflictDup 2 4 8 11)
theorem t173064_ok : checkTreeNode 12 85 13 [1,5,10,12,3,4,0,8,9,11,2] [] [] t173064 = true := by
  decide +kernel
def t173063 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t173063_ok : checkTreeNode 12 85 13 [1,5,10,0,3,4,0,8,9,11,2] [12] [] t173063 = true := by
  decide +kernel
def t173062 : CertTree := (.branch false t194580 [(3,t194581),(6,t194582)])
theorem t173062_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,0,8,11,10,2] [] [] t173062 = true := by
  dsimp only [t173062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194580_ok,t194581_ok,t194582_ok]
  decide +kernel
def t173061 : CertTree := (.advance 9 11 t194579)
theorem t173061_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,12,8,10,11,2] [] [] t173061 = true := by
  dsimp only [t173061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194579_ok]
  decide +kernel
def t173060 : CertTree := (.conflictDup 2 4 8 10)
theorem t173060_ok : checkTreeNode 12 85 13 [1,5,9,12,3,4,0,8,10,11,2] [] [] t173060 = true := by
  decide +kernel
def t173059 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t173059_ok : checkTreeNode 12 85 13 [1,5,9,0,3,4,0,8,10,11,2] [12] [] t173059 = true := by
  decide +kernel
def t173058 : CertTree := (.advance 1 3 t194578)
theorem t173058_ok : checkTreeNode 12 85 13 [1,5,8,0,3,4,0,11,9,10,2] [] [] t173058 = true := by
  dsimp only [t173058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194578_ok]
  decide +kernel
def t138906 : CertTree := (.branch false t173126 [(2,t173127),(3,t173128),(6,t173129)])
theorem t138906_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,0,11,9,8,2] [] [] t138906 = true := by
  dsimp only [t138906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173126_ok,t173127_ok,t173128_ok,t173129_ok]
  decide +kernel
def t138905 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t138905_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,11,0,9,8,2] [] [] t138905 = true := by
  decide +kernel
def t138904 : CertTree := (.branch false t173122 [(2,t173123),(6,t173124),(7,t173125)])
theorem t138904_ok : checkTreeNode 12 85 12 [1,5,0,11,3,4,0,0,9,8,2] [] [] t138904 = true := by
  dsimp only [t138904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173122_ok,t173123_ok,t173124_ok,t173125_ok]
  decide +kernel
def t138903 : CertTree := (.conflictDup 0 3 8 10)
theorem t138903_ok : checkTreeNode 12 85 12 [1,5,11,0,3,4,0,0,9,8,2] [] [] t138903 = true := by
  decide +kernel
def t138902 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t138902_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,0,0,9,8,2] [11] [] t138902 = true := by
  decide +kernel
def t138901 : CertTree := (.branch false t173118 [(2,t173119),(3,t173120),(6,t173121)])
theorem t138901_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,0,9,11,8,2] [] [] t138901 = true := by
  dsimp only [t138901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173118_ok,t173119_ok,t173120_ok,t173121_ok]
  decide +kernel
def t138900 : CertTree := (.branch false t173114 [(2,t173115),(3,t173116),(8,t173117)])
theorem t138900_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,11,9,0,8,2] [] [] t138900 = true := by
  dsimp only [t138900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173114_ok,t173115_ok,t173116_ok,t173117_ok]
  decide +kernel
def t138899 : CertTree := (.branch false t173110 [(2,t173111),(6,t173112),(8,t173113)])
theorem t138899_ok : checkTreeNode 12 85 12 [1,5,0,11,3,4,0,9,0,8,2] [] [] t138899 = true := by
  dsimp only [t138899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173110_ok,t173111_ok,t173112_ok,t173113_ok]
  decide +kernel
def t138898 : CertTree := (.branch false t173106 [(3,t173107),(6,t173108),(8,t173109)])
theorem t138898_ok : checkTreeNode 12 85 12 [1,5,11,0,3,4,0,9,0,8,2] [] [] t138898 = true := by
  dsimp only [t138898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173106_ok,t173107_ok,t173108_ok,t173109_ok]
  decide +kernel
def t138897 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138897_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,0,9,0,8,2] [11] [] t138897 = true := by
  decide +kernel
def t138896 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t138896_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,9,0,11,8,2] [] [] t138896 = true := by
  decide +kernel
def t138895 : CertTree := (.branch false t173102 [(2,t173103),(3,t173104),(8,t173105)])
theorem t138895_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,9,11,0,8,2] [] [] t138895 = true := by
  dsimp only [t138895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173102_ok,t173103_ok,t173104_ok,t173105_ok]
  decide +kernel
def t138894 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t138894_ok : checkTreeNode 12 85 12 [1,5,0,11,3,4,9,0,0,8,2] [] [] t138894 = true := by
  decide +kernel
def t138893 : CertTree := (.conflictDup 1 3 4 7)
theorem t138893_ok : checkTreeNode 12 85 12 [1,5,11,0,3,4,9,0,0,8,2] [] [] t138893 = true := by
  decide +kernel
def t138892 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t138892_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,9,0,0,8,2] [11] [] t138892 = true := by
  decide +kernel
def t138891 : CertTree := (.branch false t173098 [(3,t173099),(6,t173100),(7,t173101)])
theorem t138891_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,0,11,8,2] [] [] t138891 = true := by
  dsimp only [t138891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173098_ok,t173099_ok,t173100_ok,t173101_ok]
  decide +kernel
def t138890 : CertTree := (.branch false t173094 [(3,t173095),(6,t173096),(8,t173097)])
theorem t138890_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,11,0,8,2] [] [] t138890 = true := by
  dsimp only [t138890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173094_ok,t173095_ok,t173096_ok,t173097_ok]
  decide +kernel
def t138889 : CertTree := (.conflictDup 0 3 5 7)
theorem t138889_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,11,0,0,8,2] [] [] t138889 = true := by
  decide +kernel
def t138888 : CertTree := (.conflictDup 1 3 3 5)
theorem t138888_ok : checkTreeNode 12 85 12 [1,5,9,11,3,4,0,0,0,8,2] [] [] t138888 = true := by
  decide +kernel
def t138887 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t138887_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,0,0,8,2] [11] [] t138887 = true := by
  decide +kernel
def t138886 : CertTree := (.branch false t173090 [(2,t173091),(3,t173092),(6,t173093)])
theorem t138886_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,0,10,8,9,2] [] [] t138886 = true := by
  dsimp only [t138886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173090_ok,t173091_ok,t173092_ok,t173093_ok]
  decide +kernel
def t138885 : CertTree := (.branch false t173086 [(3,t173087),(6,t173088),(7,t173089)])
theorem t138885_ok : checkTreeNode 12 85 12 [1,5,10,0,3,4,0,0,8,9,2] [] [] t138885 = true := by
  dsimp only [t138885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173086_ok,t173087_ok,t173088_ok,t173089_ok]
  decide +kernel
def t138884 : CertTree := (.conflictDup 6 8 8 11)
theorem t138884_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,11,9,8,10,2] [] [] t138884 = true := by
  decide +kernel
def t138883 : CertTree := (.conflictDup 3 6 8 10)
theorem t138883_ok : checkTreeNode 12 85 12 [1,5,0,11,3,4,0,9,8,10,2] [] [] t138883 = true := by
  decide +kernel
def t138882 : CertTree := (.conflictDup 0 3 7 9)
theorem t138882_ok : checkTreeNode 12 85 12 [1,5,11,0,3,4,0,9,8,10,2] [] [] t138882 = true := by
  decide +kernel
def t138881 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138881_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,0,9,8,10,2] [11] [] t138881 = true := by
  decide +kernel
def t138880 : CertTree := (.branch false t173083 [(3,t173084),(6,t173085)])
theorem t138880_ok : checkTreeNode 12 85 12 [1,5,10,0,3,4,0,9,8,11,2] [] [] t138880 = true := by
  dsimp only [t138880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173083_ok,t173084_ok,t173085_ok]
  decide +kernel
def t138879 : CertTree := (.conflictDup 1 3 5 7)
theorem t138879_ok : checkTreeNode 12 85 12 [1,5,10,0,3,4,11,9,8,0,2] [] [] t138879 = true := by
  decide +kernel
def t138878 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138878_ok : checkTreeNode 12 85 12 [1,5,10,11,3,4,0,9,8,0,2] [] [] t138878 = true := by
  decide +kernel
def t138877 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138877_ok : checkTreeNode 12 85 12 [1,5,10,0,3,4,0,9,8,0,2] [11] [] t138877 = true := by
  decide +kernel
def t138876 : CertTree := (.advance 9 11 t173082)
theorem t138876_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,11,8,10,2] [] [] t138876 = true := by
  dsimp only [t138876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173082_ok]
  decide +kernel
def t138875 : CertTree := (.conflictDup 4 7 8 10)
theorem t138875_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,11,0,8,10,2] [] [] t138875 = true := by
  decide +kernel
def t138874 : CertTree := (.conflictDup 2 4 8 11)
theorem t138874_ok : checkTreeNode 12 85 12 [1,5,9,11,3,4,0,0,8,10,2] [] [] t138874 = true := by
  decide +kernel
def t138873 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t138873_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,0,8,10,2] [11] [] t138873 = true := by
  decide +kernel
def t138872 : CertTree := (.branch false t173079 [(3,t173080),(6,t173081)])
theorem t138872_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,10,8,11,2] [] [] t138872 = true := by
  dsimp only [t138872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173079_ok,t173080_ok,t173081_ok]
  decide +kernel
def t138871 : CertTree := (.conflictDup 4 7 7 9)
theorem t138871_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,11,10,8,0,2] [] [] t138871 = true := by
  decide +kernel
def t138870 : CertTree := (.conflictDup 3 6 7 9)
theorem t138870_ok : checkTreeNode 12 85 12 [1,5,9,11,3,4,0,10,8,0,2] [] [] t138870 = true := by
  decide +kernel
def t138869 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138869_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,10,8,0,2] [11] [] t138869 = true := by
  decide +kernel
def t138868 : CertTree := (.branch false t173075 [(2,t173076),(3,t173077),(6,t173078)])
theorem t138868_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,0,8,10,9,2] [] [] t138868 = true := by
  dsimp only [t138868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173075_ok,t173076_ok,t173077_ok,t173078_ok]
  decide +kernel
def t138867 : CertTree := (.branch false t173071 [(2,t173072),(3,t173073),(8,t173074)])
theorem t138867_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,10,8,0,9,2] [] [] t138867 = true := by
  dsimp only [t138867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173071_ok,t173072_ok,t173073_ok,t173074_ok]
  decide +kernel
def t138866 : CertTree := (.branch false t173067 [(3,t173068),(6,t173069),(8,t173070)])
theorem t138866_ok : checkTreeNode 12 85 12 [1,5,10,0,3,4,0,8,0,9,2] [] [] t138866 = true := by
  dsimp only [t138866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173067_ok,t173068_ok,t173069_ok,t173070_ok]
  decide +kernel
def t138865 : CertTree := (.conflictDup 6 8 8 10)
theorem t138865_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,11,8,9,10,2] [] [] t138865 = true := by
  decide +kernel
def t138864 : CertTree := (.advance 9 11 t173066)
theorem t138864_ok : checkTreeNode 12 85 12 [1,5,0,11,3,4,0,8,9,10,2] [] [] t138864 = true := by
  dsimp only [t138864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173066_ok]
  decide +kernel
def t138863 : CertTree := (.conflictDup 0 3 7 9)
theorem t138863_ok : checkTreeNode 12 85 12 [1,5,11,0,3,4,0,8,9,10,2] [] [] t138863 = true := by
  decide +kernel
def t138862 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138862_ok : checkTreeNode 12 85 12 [1,5,0,0,3,4,0,8,9,10,2] [11] [] t138862 = true := by
  decide +kernel
def t138861 : CertTree := (.branch false t173063 [(3,t173064),(6,t173065)])
theorem t138861_ok : checkTreeNode 12 85 12 [1,5,10,0,3,4,0,8,9,11,2] [] [] t138861 = true := by
  dsimp only [t138861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173063_ok,t173064_ok,t173065_ok]
  decide +kernel
def t138860 : CertTree := (.conflictDup 1 3 5 7)
theorem t138860_ok : checkTreeNode 12 85 12 [1,5,10,0,3,4,11,8,9,0,2] [] [] t138860 = true := by
  decide +kernel
def t138859 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138859_ok : checkTreeNode 12 85 12 [1,5,10,11,3,4,0,8,9,0,2] [] [] t138859 = true := by
  decide +kernel
def t138858 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138858_ok : checkTreeNode 12 85 12 [1,5,10,0,3,4,0,8,9,0,2] [11] [] t138858 = true := by
  decide +kernel
def t138857 : CertTree := (.advance 9 11 t173062)
theorem t138857_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,8,11,10,2] [] [] t138857 = true := by
  dsimp only [t138857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173062_ok]
  decide +kernel
def t138856 : CertTree := (.conflictDup 0 3 5 7)
theorem t138856_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,11,8,0,10,2] [] [] t138856 = true := by
  decide +kernel
def t138855 : CertTree := (.conflictDup 1 3 3 5)
theorem t138855_ok : checkTreeNode 12 85 12 [1,5,9,11,3,4,0,8,0,10,2] [] [] t138855 = true := by
  decide +kernel
def t138854 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t138854_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,8,0,10,2] [11] [] t138854 = true := by
  decide +kernel
def t138853 : CertTree := (.branch false t173059 [(3,t173060),(6,t173061)])
theorem t138853_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,8,10,11,2] [] [] t138853 = true := by
  dsimp only [t138853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173059_ok,t173060_ok,t173061_ok]
  decide +kernel
def t138852 : CertTree := (.conflictDup 4 7 7 9)
theorem t138852_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,11,8,10,0,2] [] [] t138852 = true := by
  decide +kernel
def t138851 : CertTree := (.conflictDup 3 6 7 9)
theorem t138851_ok : checkTreeNode 12 85 12 [1,5,9,11,3,4,0,8,10,0,2] [] [] t138851 = true := by
  decide +kernel
def t138850 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138850_ok : checkTreeNode 12 85 12 [1,5,9,0,3,4,0,8,10,0,2] [11] [] t138850 = true := by
  decide +kernel
def t138849 : CertTree := (.advance 9 11 t173058)
theorem t138849_ok : checkTreeNode 12 85 12 [1,5,8,0,3,4,0,11,9,10,2] [] [] t138849 = true := by
  dsimp only [t138849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173058_ok]
  decide +kernel
def t138848 : CertTree := (.dual 4 [(2,p 0x94202908)] [])
theorem t138848_ok : checkTreeNode 12 85 12 [1,5,8,0,3,4,11,0,9,10,2] [] [] t138848 = true := by
  decide +kernel
def t138847 : CertTree := (.conflictDup 2 4 8 10)
theorem t138847_ok : checkTreeNode 12 85 12 [1,5,8,11,3,4,0,0,9,10,2] [] [] t138847 = true := by
  decide +kernel
def t138846 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t138846_ok : checkTreeNode 12 85 12 [1,5,8,0,3,4,0,0,9,10,2] [11] [] t138846 = true := by
  decide +kernel
def t138845 : CertTree := (.conflictDup 1 3 9 11)
theorem t138845_ok : checkTreeNode 12 85 12 [1,5,8,0,3,4,0,10,9,11,2] [] [] t138845 = true := by
  decide +kernel
def t138844 : CertTree := (.dual 10000 [(769,p 0xb96a48b52078c41862083102),(2693,p 0x5a94)] [])
theorem t138844_ok : checkTreeNode 12 85 12 [1,5,8,0,3,4,11,10,9,0,2] [] [] t138844 = true := by
  decide +kernel
def t138843 : CertTree := (.conflictDup 2 4 7 9)
theorem t138843_ok : checkTreeNode 12 85 12 [1,5,8,11,3,4,0,10,9,0,2] [] [] t138843 = true := by
  decide +kernel
def t138842 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138842_ok : checkTreeNode 12 85 12 [1,5,8,0,3,4,0,10,9,0,2] [11] [] t138842 = true := by
  decide +kernel
def t138841 : CertTree := (.conflictDup 1 3 9 11)
theorem t138841_ok : checkTreeNode 12 85 12 [1,5,8,0,3,4,0,9,10,11,2] [] [] t138841 = true := by
  decide +kernel
def t138840 : CertTree := (.dual 10000 [(769,p 0xb96a48b52078c41862083102),(2693,p 0x5a94)] [])
theorem t138840_ok : checkTreeNode 12 85 12 [1,5,8,0,3,4,11,9,10,0,2] [] [] t138840 = true := by
  decide +kernel
def t138839 : CertTree := (.conflictDup 2 4 7 9)
theorem t138839_ok : checkTreeNode 12 85 12 [1,5,8,11,3,4,0,9,10,0,2] [] [] t138839 = true := by
  decide +kernel
def t138838 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138838_ok : checkTreeNode 12 85 12 [1,5,8,0,3,4,0,9,10,0,2] [11] [] t138838 = true := by
  decide +kernel
def t100133 : CertTree := (.branch false t138902 [(2,t138903),(3,t138904),(6,t138905),(7,t138906)])
theorem t100133_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,0,9,8,2] [] [] t100133 = true := by
  dsimp only [t100133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138902_ok,t138903_ok,t138904_ok,t138905_ok,t138906_ok]
  decide +kernel
def t100132 : CertTree := (.branch false t138897 [(2,t138898),(3,t138899),(6,t138900),(8,t138901)])
theorem t100132_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,9,0,8,2] [] [] t100132 = true := by
  dsimp only [t100132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138897_ok,t138898_ok,t138899_ok,t138900_ok,t138901_ok]
  decide +kernel
def t100131 : CertTree := (.branch false t138892 [(2,t138893),(3,t138894),(7,t138895),(8,t138896)])
theorem t100131_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,9,0,0,8,2] [] [] t100131 = true := by
  dsimp only [t100131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138892_ok,t138893_ok,t138894_ok,t138895_ok,t138896_ok]
  decide +kernel
def t100130 : CertTree := (.branch false t138887 [(3,t138888),(6,t138889),(7,t138890),(8,t138891)])
theorem t100130_ok : checkTreeNode 12 85 11 [1,5,9,0,3,4,0,0,0,8,2] [] [] t100130 = true := by
  dsimp only [t100130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138887_ok,t138888_ok,t138889_ok,t138890_ok,t138891_ok]
  decide +kernel
def t100129 : CertTree := (.advance 9 11 t138886)
theorem t100129_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,10,8,9,2] [] [] t100129 = true := by
  dsimp only [t100129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138886_ok]
  decide +kernel
def t100128 : CertTree := (.conflictDup 4 7 8 10)
theorem t100128_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,10,0,8,9,2] [] [] t100128 = true := by
  decide +kernel
def t100127 : CertTree := (.conflictDup 3 6 8 10)
theorem t100127_ok : checkTreeNode 12 85 11 [1,5,0,10,3,4,0,0,8,9,2] [] [] t100127 = true := by
  decide +kernel
def t100126 : CertTree := (.advance 9 11 t138885)
theorem t100126_ok : checkTreeNode 12 85 11 [1,5,10,0,3,4,0,0,8,9,2] [] [] t100126 = true := by
  dsimp only [t100126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138885_ok]
  decide +kernel
def t100125 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t100125_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,0,8,9,2] [10] [] t100125 = true := by
  decide +kernel
def t100124 : CertTree := (.branch false t138881 [(2,t138882),(3,t138883),(6,t138884)])
theorem t100124_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,9,8,10,2] [] [] t100124 = true := by
  dsimp only [t100124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138881_ok,t138882_ok,t138883_ok,t138884_ok]
  decide +kernel
def t100123 : CertTree := (.conflictDup 4 7 7 9)
theorem t100123_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,10,9,8,0,2] [] [] t100123 = true := by
  decide +kernel
def t100122 : CertTree := (.conflictDup 3 6 7 9)
theorem t100122_ok : checkTreeNode 12 85 11 [1,5,0,10,3,4,0,9,8,0,2] [] [] t100122 = true := by
  decide +kernel
def t100121 : CertTree := (.branch false t138877 [(3,t138878),(6,t138879),(9,t138880)])
theorem t100121_ok : checkTreeNode 12 85 11 [1,5,10,0,3,4,0,9,8,0,2] [] [] t100121 = true := by
  dsimp only [t100121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138877_ok,t138878_ok,t138879_ok,t138880_ok]
  decide +kernel
def t100120 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100120_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,9,8,0,2] [10] [] t100120 = true := by
  decide +kernel
def t100119 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t100119_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,9,0,8,10,2] [] [] t100119 = true := by
  decide +kernel
def t100118 : CertTree := (.dual 20 [(1,p 0x2e5a922d4816a38f34518828c2),(3,p 0xb96a48d1c318818c2)] [])
theorem t100118_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,9,10,8,0,2] [] [] t100118 = true := by
  decide +kernel
def t100117 : CertTree := (.conflictDup 3 5 5 7)
theorem t100117_ok : checkTreeNode 12 85 11 [1,5,0,10,3,4,9,0,8,0,2] [] [] t100117 = true := by
  decide +kernel
def t100116 : CertTree := (.conflictDup 0 3 4 7)
theorem t100116_ok : checkTreeNode 12 85 11 [1,5,10,0,3,4,9,0,8,0,2] [] [] t100116 = true := by
  decide +kernel
def t100115 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t100115_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,9,0,8,0,2] [10] [] t100115 = true := by
  decide +kernel
def t100114 : CertTree := (.branch false t138873 [(3,t138874),(6,t138875),(7,t138876)])
theorem t100114_ok : checkTreeNode 12 85 11 [1,5,9,0,3,4,0,0,8,10,2] [] [] t100114 = true := by
  dsimp only [t100114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138873_ok,t138874_ok,t138875_ok,t138876_ok]
  decide +kernel
def t100113 : CertTree := (.branch false t138869 [(3,t138870),(6,t138871),(9,t138872)])
theorem t100113_ok : checkTreeNode 12 85 11 [1,5,9,0,3,4,0,10,8,0,2] [] [] t100113 = true := by
  dsimp only [t100113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138869_ok,t138870_ok,t138871_ok,t138872_ok]
  decide +kernel
def t100112 : CertTree := (.conflictDup 1 3 5 7)
theorem t100112_ok : checkTreeNode 12 85 11 [1,5,9,0,3,4,10,0,8,0,2] [] [] t100112 = true := by
  decide +kernel
def t100111 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t100111_ok : checkTreeNode 12 85 11 [1,5,9,10,3,4,0,0,8,0,2] [] [] t100111 = true := by
  decide +kernel
def t100110 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t100110_ok : checkTreeNode 12 85 11 [1,5,9,0,3,4,0,0,8,0,2] [10] [] t100110 = true := by
  decide +kernel
def t100109 : CertTree := (.advance 9 11 t138868)
theorem t100109_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,8,10,9,2] [] [] t100109 = true := by
  dsimp only [t100109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138868_ok]
  decide +kernel
def t100108 : CertTree := (.advance 9 11 t138867)
theorem t100108_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,10,8,0,9,2] [] [] t100108 = true := by
  dsimp only [t100108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138867_ok]
  decide +kernel
def t100107 : CertTree := (.dual 9998 [(833,p 0x5cb4a0992730839441c834618830c2),(1667,p 0x94a439ce),(1667,p 0x4a52)] [])
theorem t100107_ok : checkTreeNode 12 85 11 [1,5,0,10,3,4,0,8,0,9,2] [] [] t100107 = true := by
  decide +kernel
def t100106 : CertTree := (.advance 9 11 t138866)
theorem t100106_ok : checkTreeNode 12 85 11 [1,5,10,0,3,4,0,8,0,9,2] [] [] t100106 = true := by
  dsimp only [t100106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138866_ok]
  decide +kernel
def t100105 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100105_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,8,0,9,2] [10] [] t100105 = true := by
  decide +kernel
def t100104 : CertTree := (.branch false t138862 [(2,t138863),(3,t138864),(6,t138865)])
theorem t100104_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,8,9,10,2] [] [] t100104 = true := by
  dsimp only [t100104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138862_ok,t138863_ok,t138864_ok,t138865_ok]
  decide +kernel
def t100103 : CertTree := (.conflictDup 4 7 7 9)
theorem t100103_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,10,8,9,0,2] [] [] t100103 = true := by
  decide +kernel
def t100102 : CertTree := (.conflictDup 3 6 7 9)
theorem t100102_ok : checkTreeNode 12 85 11 [1,5,0,10,3,4,0,8,9,0,2] [] [] t100102 = true := by
  decide +kernel
def t100101 : CertTree := (.branch false t138858 [(3,t138859),(6,t138860),(9,t138861)])
theorem t100101_ok : checkTreeNode 12 85 11 [1,5,10,0,3,4,0,8,9,0,2] [] [] t100101 = true := by
  dsimp only [t100101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138858_ok,t138859_ok,t138860_ok,t138861_ok]
  decide +kernel
def t100100 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100100_ok : checkTreeNode 12 85 11 [1,5,0,0,3,4,0,8,9,0,2] [10] [] t100100 = true := by
  decide +kernel
def t100099 : CertTree := (.branch false t138854 [(3,t138855),(6,t138856),(8,t138857)])
theorem t100099_ok : checkTreeNode 12 85 11 [1,5,9,0,3,4,0,8,0,10,2] [] [] t100099 = true := by
  dsimp only [t100099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138854_ok,t138855_ok,t138856_ok,t138857_ok]
  decide +kernel
def t100098 : CertTree := (.branch false t138850 [(3,t138851),(6,t138852),(9,t138853)])
theorem t100098_ok : checkTreeNode 12 85 11 [1,5,9,0,3,4,0,8,10,0,2] [] [] t100098 = true := by
  dsimp only [t100098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138850_ok,t138851_ok,t138852_ok,t138853_ok]
  decide +kernel
def t100097 : CertTree := (.conflictDup 1 3 5 7)
theorem t100097_ok : checkTreeNode 12 85 11 [1,5,9,0,3,4,10,8,0,0,2] [] [] t100097 = true := by
  decide +kernel
def t100096 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t100096_ok : checkTreeNode 12 85 11 [1,5,9,10,3,4,0,8,0,0,2] [] [] t100096 = true := by
  decide +kernel
def t100095 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t100095_ok : checkTreeNode 12 85 11 [1,5,9,0,3,4,0,8,0,0,2] [10] [] t100095 = true := by
  decide +kernel
def t100094 : CertTree := (.branch false t138846 [(3,t138847),(6,t138848),(7,t138849)])
theorem t100094_ok : checkTreeNode 12 85 11 [1,5,8,0,3,4,0,0,9,10,2] [] [] t100094 = true := by
  dsimp only [t100094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138846_ok,t138847_ok,t138848_ok,t138849_ok]
  decide +kernel
def t100093 : CertTree := (.branch false t138842 [(3,t138843),(6,t138844),(9,t138845)])
theorem t100093_ok : checkTreeNode 12 85 11 [1,5,8,0,3,4,0,10,9,0,2] [] [] t100093 = true := by
  dsimp only [t100093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138842_ok,t138843_ok,t138844_ok,t138845_ok]
  decide +kernel
def t100092 : CertTree := (.conflictDup 0 3 5 7)
theorem t100092_ok : checkTreeNode 12 85 11 [1,5,8,0,3,4,10,0,9,0,2] [] [] t100092 = true := by
  decide +kernel
def t100091 : CertTree := (.conflictDup 1 3 3 5)
theorem t100091_ok : checkTreeNode 12 85 11 [1,5,8,10,3,4,0,0,9,0,2] [] [] t100091 = true := by
  decide +kernel
def t100090 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t100090_ok : checkTreeNode 12 85 11 [1,5,8,0,3,4,0,0,9,0,2] [10] [] t100090 = true := by
  decide +kernel
def t100089 : CertTree := (.dual 9998 [(769,p 0x5cb4a0992730839478c41862083102),(3077,p 0x94a439ce)] [])
theorem t100089_ok : checkTreeNode 12 85 11 [1,5,8,0,3,4,0,9,0,10,2] [] [] t100089 = true := by
  decide +kernel
def t100088 : CertTree := (.branch false t138838 [(3,t138839),(6,t138840),(9,t138841)])
theorem t100088_ok : checkTreeNode 12 85 11 [1,5,8,0,3,4,0,9,10,0,2] [] [] t100088 = true := by
  dsimp only [t100088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138838_ok,t138839_ok,t138840_ok,t138841_ok]
  decide +kernel
def t100087 : CertTree := (.conflictDup 0 3 5 7)
theorem t100087_ok : checkTreeNode 12 85 11 [1,5,8,0,3,4,10,9,0,0,2] [] [] t100087 = true := by
  decide +kernel
def t100086 : CertTree := (.conflictDup 1 3 3 5)
theorem t100086_ok : checkTreeNode 12 85 11 [1,5,8,10,3,4,0,9,0,0,2] [] [] t100086 = true := by
  decide +kernel
def t100085 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t100085_ok : checkTreeNode 12 85 11 [1,5,8,0,3,4,0,9,0,0,2] [10] [] t100085 = true := by
  decide +kernel
def t62194 : CertTree := (.advance 9 11 t100133)
theorem t62194_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,0,0,9,8,2] [] [] t62194 = true := by
  dsimp only [t62194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100133_ok]
  decide +kernel
def t62193 : CertTree := (.advance 9 11 t100132)
theorem t62193_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,0,9,0,8,2] [] [] t62193 = true := by
  dsimp only [t62193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100132_ok]
  decide +kernel
def t62192 : CertTree := (.advance 9 11 t100131)
theorem t62192_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,9,0,0,8,2] [] [] t62192 = true := by
  dsimp only [t62192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100131_ok]
  decide +kernel
def t62191 : CertTree := (.dual 9998 [(833,p 0xbae890730839439c834618830c2),(4167,p 0x9a239ce)] [])
theorem t62191_ok : checkTreeNode 12 85 10 [1,5,0,9,3,4,0,0,0,8,2] [] [] t62191 = true := by
  decide +kernel
def t62190 : CertTree := (.advance 9 11 t100130)
theorem t62190_ok : checkTreeNode 12 85 10 [1,5,9,0,3,4,0,0,0,8,2] [] [] t62190 = true := by
  dsimp only [t62190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100130_ok]
  decide +kernel
def t62189 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t62189_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,0,0,0,8,2] [9] [] t62189 = true := by
  decide +kernel
def t62188 : CertTree := (.branch false t100125 [(2,t100126),(3,t100127),(6,t100128),(7,t100129)])
theorem t62188_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,0,0,8,9,2] [] [] t62188 = true := by
  dsimp only [t62188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100125_ok,t100126_ok,t100127_ok,t100128_ok,t100129_ok]
  decide +kernel
def t62187 : CertTree := (.branch false t100120 [(2,t100121),(3,t100122),(6,t100123),(9,t100124)])
theorem t62187_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,0,9,8,0,2] [] [] t62187 = true := by
  dsimp only [t62187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100120_ok,t100121_ok,t100122_ok,t100123_ok,t100124_ok]
  decide +kernel
def t62186 : CertTree := (.branch false t100115 [(2,t100116),(3,t100117),(7,t100118),(9,t100119)])
theorem t62186_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,9,0,8,0,2] [] [] t62186 = true := by
  dsimp only [t62186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100115_ok,t100116_ok,t100117_ok,t100118_ok,t100119_ok]
  decide +kernel
def t62185 : CertTree := (.dual 12 [(1,p 0x172d492ea92730939441c834618830c2)] [])
theorem t62185_ok : checkTreeNode 12 85 10 [1,5,0,9,3,4,0,0,8,0,2] [] [] t62185 = true := by
  decide +kernel
def t62184 : CertTree := (.branch false t100110 [(3,t100111),(6,t100112),(7,t100113),(9,t100114)])
theorem t62184_ok : checkTreeNode 12 85 10 [1,5,9,0,3,4,0,0,8,0,2] [] [] t62184 = true := by
  dsimp only [t62184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100110_ok,t100111_ok,t100112_ok,t100113_ok,t100114_ok]
  decide +kernel
def t62183 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t62183_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,0,0,8,0,2] [9] [] t62183 = true := by
  decide +kernel
def t62182 : CertTree := (.branch false t100105 [(2,t100106),(3,t100107),(6,t100108),(8,t100109)])
theorem t62182_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,0,8,0,9,2] [] [] t62182 = true := by
  dsimp only [t62182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100105_ok,t100106_ok,t100107_ok,t100108_ok,t100109_ok]
  decide +kernel
def t62181 : CertTree := (.branch false t100100 [(2,t100101),(3,t100102),(6,t100103),(9,t100104)])
theorem t62181_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,0,8,9,0,2] [] [] t62181 = true := by
  dsimp only [t62181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100100_ok,t100101_ok,t100102_ok,t100103_ok,t100104_ok]
  decide +kernel
def t62180 : CertTree := (.dual 40 [(1,p 0x175cb4a0524e25261292913c618830c2),(7,p 0x2eb92940d1c318818c2),(2,p 0xb92948b1c318818c2)] [])
theorem t62180_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,9,8,0,0,2] [] [] t62180 = true := by
  decide +kernel
def t62179 : CertTree := (.dual 9999 [(667,p 0x175cb4a0b92730939441c834618830c2),(166,p 0x175cb4a0990730839439c834618830c2)] [])
theorem t62179_ok : checkTreeNode 12 85 10 [1,5,0,9,3,4,0,8,0,0,2] [] [] t62179 = true := by
  decide +kernel
def t62178 : CertTree := (.branch false t100095 [(3,t100096),(6,t100097),(8,t100098),(9,t100099)])
theorem t62178_ok : checkTreeNode 12 85 10 [1,5,9,0,3,4,0,8,0,0,2] [] [] t62178 = true := by
  dsimp only [t62178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100095_ok,t100096_ok,t100097_ok,t100098_ok,t100099_ok]
  decide +kernel
def t62177 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t62177_ok : checkTreeNode 12 85 10 [1,5,0,0,3,4,0,8,0,0,2] [9] [] t62177 = true := by
  decide +kernel
def t62176 : CertTree := (.dual 9998 [(769,p 0xbae992730839478c41862083102),(3077,p 0x9a239ce)] [])
theorem t62176_ok : checkTreeNode 12 85 10 [1,5,8,0,3,4,0,0,0,9,2] [] [] t62176 = true := by
  decide +kernel
def t62175 : CertTree := (.branch false t100090 [(3,t100091),(6,t100092),(7,t100093),(9,t100094)])
theorem t62175_ok : checkTreeNode 12 85 10 [1,5,8,0,3,4,0,0,9,0,2] [] [] t62175 = true := by
  dsimp only [t62175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100090_ok,t100091_ok,t100092_ok,t100093_ok,t100094_ok]
  decide +kernel
def t62174 : CertTree := (.branch false t100085 [(3,t100086),(6,t100087),(8,t100088),(9,t100089)])
theorem t62174_ok : checkTreeNode 12 85 10 [1,5,8,0,3,4,0,9,0,0,2] [] [] t62174 = true := by
  dsimp only [t62174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100085_ok,t100086_ok,t100087_ok,t100088_ok,t100089_ok]
  decide +kernel
def t62173 : CertTree := (.conflictDup 1 3 5 7)
theorem t62173_ok : checkTreeNode 12 85 10 [1,5,8,0,3,4,9,0,0,0,2] [] [] t62173 = true := by
  decide +kernel
def t62172 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c8),(1,p 0x175d74c839839ca),(2,p 0x175d744839839ca),(3,p 0xbae8a239cc),(1,p 0x2d4a2239ce)] [])
theorem t62172_ok : checkTreeNode 12 85 10 [1,5,8,9,3,4,0,0,0,0,2] [] [] t62172 = true := by
  decide +kernel
def t62171 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839478c41852082902),(1,p 0x2ebae990730739468a41842082102),(2,p 0x2ebae890730739468841842082102),(3,p 0x175d14473982908),(1,p 0x5a9444739c2108)] [])
theorem t62171_ok : checkTreeNode 12 85 10 [1,5,8,0,3,4,0,0,0,0,2] [9] [] t62171 = true := by
  decide +kernel
def t33072 : CertTree := (.branch false t62189 [(2,t62190),(3,t62191),(6,t62192),(7,t62193),(8,t62194)])
theorem t33072_ok : checkTreeNode 12 85 9 [1,5,0,0,3,4,0,0,0,8,2] [] [] t33072 = true := by
  dsimp only [t33072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62189_ok,t62190_ok,t62191_ok,t62192_ok,t62193_ok,t62194_ok]
  decide +kernel
def t33071 : CertTree := (.branch false t62183 [(2,t62184),(3,t62185),(6,t62186),(7,t62187),(9,t62188)])
theorem t33071_ok : checkTreeNode 12 85 9 [1,5,0,0,3,4,0,0,8,0,2] [] [] t33071 = true := by
  dsimp only [t33071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62183_ok,t62184_ok,t62185_ok,t62186_ok,t62187_ok,t62188_ok]
  decide +kernel
def t33070 : CertTree := (.branch false t62177 [(2,t62178),(3,t62179),(6,t62180),(8,t62181),(9,t62182)])
theorem t33070_ok : checkTreeNode 12 85 9 [1,5,0,0,3,4,0,8,0,0,2] [] [] t33070 = true := by
  dsimp only [t33070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62177_ok,t62178_ok,t62179_ok,t62180_ok,t62181_ok,t62182_ok]
  decide +kernel
def t33069 : CertTree := (.dual 10003 [(278,p 0x2ebae5a0e2d061682913c718838c2),(972,p 0x175d3210710830d1c318818c2),(417,p 0xbae890838d1c318818c2),(555,p 0x2e990840b1c318818c2)] [])
theorem t33069_ok : checkTreeNode 12 85 9 [1,5,0,0,3,4,8,0,0,0,2] [] [] t33069 = true := by
  decide +kernel
def t33068 : CertTree := (.dual 10004 [(499,p 0x2ebaea92730939441c834618830c2),(277,p 0x2ebae890730839439c834618830c2),(692,p 0x2eaa278e730739418c6),(1385,p 0xba64210)] [])
theorem t33068_ok : checkTreeNode 12 85 9 [1,5,0,8,3,4,0,0,0,0,2] [] [] t33068 = true := by
  decide +kernel
def t33067 : CertTree := (.branch false t62171 [(3,t62172),(6,t62173),(7,t62174),(8,t62175),(9,t62176)])
theorem t33067_ok : checkTreeNode 12 85 9 [1,5,8,0,3,4,0,0,0,0,2] [] [] t33067 = true := by
  dsimp only [t33067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62171_ok,t62172_ok,t62173_ok,t62174_ok,t62175_ok,t62176_ok]
  decide +kernel
def t33066 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t33066_ok : checkTreeNode 12 85 9 [1,5,0,0,3,4,0,0,0,0,2] [8] [] t33066 = true := by
  decide +kernel
def t16580 : CertTree := (.branch false t33066 [(2,t33067),(3,t33068),(6,t33069),(7,t33070),(8,t33071),(9,t33072)])
theorem t16580_ok : checkTreeNode 12 85 8 [1,5,0,0,3,4,0,0,0,0,2] [] [] t16580 = true := by
  dsimp only [t16580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33066_ok,t33067_ok,t33068_ok,t33069_ok,t33070_ok,t33071_ok,t33072_ok]
  decide +kernel
def t7669 : CertTree := (.advance 4 6 t16580)
theorem t7669_ok : checkTreeNode 12 85 7 [1,5,0,0,3,4,0,0,0,0,2] [] [] t7669 = true := by
  dsimp only [t7669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16580_ok]
  decide +kernel
def t2971 : CertTree := (.advance 0 2 t7669)
theorem t2971_ok : checkTreeNode 12 85 6 [1,5,0,0,3,4,0,0,0,0,2] [] [] t2971 = true := by
  dsimp only [t2971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7669_ok]
  decide +kernel
end Pure12L85
