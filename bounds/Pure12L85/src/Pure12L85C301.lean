import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210594 : CertTree := (.conflictDup 2 4 8 11)
theorem t210594_ok : checkTreeNode 12 85 17 [1,5,15,10,3,11,8,4,16,7,2] [] [] t210594 = true := by
  decide +kernel
def t210593 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210593_ok : checkTreeNode 12 85 17 [1,5,15,10,3,11,8,4,0,7,2] [16] [] t210593 = true := by
  decide +kernel
def t210592 : CertTree := (.conflictDup 5 7 7 10)
theorem t210592_ok : checkTreeNode 12 85 17 [1,5,9,0,3,7,16,4,8,11,2] [] [] t210592 = true := by
  decide +kernel
def t210591 : CertTree := (.conflictDup 3 5 8 10)
theorem t210591_ok : checkTreeNode 12 85 17 [1,5,9,16,3,7,0,4,8,11,2] [] [] t210591 = true := by
  decide +kernel
def t210590 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210590_ok : checkTreeNode 12 85 17 [1,5,9,0,3,7,0,4,8,11,2] [16] [] t210590 = true := by
  decide +kernel
def t209338 : CertTree := (.conflictDup 3 6 8 11)
theorem t209338_ok : checkTreeNode 12 85 16 [1,5,0,11,3,10,8,4,15,7,2] [] [] t209338 = true := by
  decide +kernel
def t209337 : CertTree := (.conflictDup 0 3 4 7)
theorem t209337_ok : checkTreeNode 12 85 16 [1,5,15,11,3,10,8,4,0,7,2] [] [] t209337 = true := by
  decide +kernel
def t209336 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209336_ok : checkTreeNode 12 85 16 [1,5,0,11,3,10,8,4,0,7,2] [15] [] t209336 = true := by
  decide +kernel
def t209335 : CertTree := (.conflictDup 3 6 8 11)
theorem t209335_ok : checkTreeNode 12 85 16 [1,5,0,10,3,11,8,4,15,7,2] [] [] t209335 = true := by
  decide +kernel
def t209334 : CertTree := (.branch false t210593 [(8,t210594)])
theorem t209334_ok : checkTreeNode 12 85 16 [1,5,15,10,3,11,8,4,0,7,2] [] [] t209334 = true := by
  dsimp only [t209334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210593_ok,t210594_ok]
  decide +kernel
def t209333 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209333_ok : checkTreeNode 12 85 16 [1,5,0,10,3,11,8,4,0,7,2] [15] [] t209333 = true := by
  decide +kernel
def t209332 : CertTree := (.branch false t210590 [(3,t210591),(6,t210592)])
theorem t209332_ok : checkTreeNode 12 85 16 [1,5,9,0,3,7,0,4,8,11,2] [] [] t209332 = true := by
  dsimp only [t209332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210590_ok,t210591_ok,t210592_ok]
  decide +kernel
def t209331 : CertTree := (.conflictDup 4 7 7 10)
theorem t209331_ok : checkTreeNode 12 85 16 [1,5,8,0,3,7,15,4,12,9,2] [] [] t209331 = true := by
  decide +kernel
def t209330 : CertTree := (.conflictDup 2 4 8 11)
theorem t209330_ok : checkTreeNode 12 85 16 [1,5,8,15,3,7,0,4,12,9,2] [] [] t209330 = true := by
  decide +kernel
def t209329 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209329_ok : checkTreeNode 12 85 16 [1,5,8,0,3,7,0,4,12,9,2] [15] [] t209329 = true := by
  decide +kernel
def t209328 : CertTree := (.conflictDup 4 8 8 11)
theorem t209328_ok : checkTreeNode 12 85 16 [1,5,8,0,3,7,12,4,15,9,2] [] [] t209328 = true := by
  decide +kernel
def t209327 : CertTree := (.conflictDup 2 4 5 8)
theorem t209327_ok : checkTreeNode 12 85 16 [1,5,8,15,3,7,12,4,0,9,2] [] [] t209327 = true := by
  decide +kernel
def t209326 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209326_ok : checkTreeNode 12 85 16 [1,5,8,0,3,7,12,4,0,9,2] [15] [] t209326 = true := by
  decide +kernel
def t205310 : CertTree := (.branch false t209336 [(2,t209337),(8,t209338)])
theorem t205310_ok : checkTreeNode 12 85 15 [1,5,0,11,3,10,8,4,0,7,2] [] [] t205310 = true := by
  dsimp only [t205310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209336_ok,t209337_ok,t209338_ok]
  decide +kernel
def t205309 : CertTree := (.conflictDup 4 7 8 10)
theorem t205309_ok : checkTreeNode 12 85 15 [1,5,11,0,3,10,8,4,14,7,2] [] [] t205309 = true := by
  decide +kernel
def t205308 : CertTree := (.conflictDup 2 4 4 8)
theorem t205308_ok : checkTreeNode 12 85 15 [1,5,11,14,3,10,8,4,0,7,2] [] [] t205308 = true := by
  decide +kernel
def t205307 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205307_ok : checkTreeNode 12 85 15 [1,5,11,0,3,10,8,4,0,7,2] [14] [] t205307 = true := by
  decide +kernel
def t205306 : CertTree := (.conflictDup 5 7 7 10)
theorem t205306_ok : checkTreeNode 12 85 15 [1,5,0,10,3,14,8,4,11,7,2] [] [] t205306 = true := by
  decide +kernel
def t205305 : CertTree := (.conflictDup 0 3 8 11)
theorem t205305_ok : checkTreeNode 12 85 15 [1,5,14,10,3,0,8,4,11,7,2] [] [] t205305 = true := by
  decide +kernel
def t205304 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205304_ok : checkTreeNode 12 85 15 [1,5,0,10,3,0,8,4,11,7,2] [14] [] t205304 = true := by
  decide +kernel
def t205303 : CertTree := (.branch false t209333 [(2,t209334),(8,t209335)])
theorem t205303_ok : checkTreeNode 12 85 15 [1,5,0,10,3,11,8,4,0,7,2] [] [] t205303 = true := by
  dsimp only [t205303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209333_ok,t209334_ok,t209335_ok]
  decide +kernel
def t205302 : CertTree := (.conflictDup 2 4 8 10)
theorem t205302_ok : checkTreeNode 12 85 15 [1,5,11,10,3,0,8,4,14,7,2] [] [] t205302 = true := by
  decide +kernel
def t205301 : CertTree := (.conflictDup 1 4 5 8)
theorem t205301_ok : checkTreeNode 12 85 15 [1,5,11,10,3,14,8,4,0,7,2] [] [] t205301 = true := by
  decide +kernel
def t205300 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205300_ok : checkTreeNode 12 85 15 [1,5,11,10,3,0,8,4,0,7,2] [14] [] t205300 = true := by
  decide +kernel
def t205299 : CertTree := (.conflictDup 4 7 8 11)
theorem t205299_ok : checkTreeNode 12 85 15 [1,5,0,10,3,8,12,4,14,7,2] [] [] t205299 = true := by
  decide +kernel
def t205298 : CertTree := (.conflictDup 2 4 5 8)
theorem t205298_ok : checkTreeNode 12 85 15 [1,5,14,10,3,8,12,4,0,7,2] [] [] t205298 = true := by
  decide +kernel
def t205297 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205297_ok : checkTreeNode 12 85 15 [1,5,0,10,3,8,12,4,0,7,2] [14] [] t205297 = true := by
  decide +kernel
def t205296 : CertTree := (.conflictDup 3 6 8 10)
theorem t205296_ok : checkTreeNode 12 85 15 [1,5,0,8,3,10,12,4,14,7,2] [] [] t205296 = true := by
  decide +kernel
def t205295 : CertTree := (.conflictDup 2 4 5 7)
theorem t205295_ok : checkTreeNode 12 85 15 [1,5,14,8,3,10,12,4,0,7,2] [] [] t205295 = true := by
  decide +kernel
def t205294 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205294_ok : checkTreeNode 12 85 15 [1,5,0,8,3,10,12,4,0,7,2] [14] [] t205294 = true := by
  decide +kernel
def t205293 : CertTree := (.advance 0 3 t209332)
theorem t205293_ok : checkTreeNode 12 85 15 [1,5,9,0,3,7,0,4,8,11,2] [] [] t205293 = true := by
  dsimp only [t205293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209332_ok]
  decide +kernel
def t205292 : CertTree := (.branch false t209329 [(3,t209330),(6,t209331)])
theorem t205292_ok : checkTreeNode 12 85 15 [1,5,8,0,3,7,0,4,12,9,2] [] [] t205292 = true := by
  dsimp only [t205292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209329_ok,t209330_ok,t209331_ok]
  decide +kernel
def t205291 : CertTree := (.branch false t209326 [(3,t209327),(8,t209328)])
theorem t205291_ok : checkTreeNode 12 85 15 [1,5,8,0,3,7,12,4,0,9,2] [] [] t205291 = true := by
  dsimp only [t205291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209326_ok,t209327_ok,t209328_ok]
  decide +kernel
def t194733 : CertTree := (.advance 3 5 t205310)
theorem t194733_ok : checkTreeNode 12 85 14 [1,5,0,11,3,10,8,4,0,7,2] [] [] t194733 = true := by
  dsimp only [t194733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205310_ok]
  decide +kernel
def t194732 : CertTree := (.branch false t205307 [(3,t205308),(8,t205309)])
theorem t194732_ok : checkTreeNode 12 85 14 [1,5,11,0,3,10,8,4,0,7,2] [] [] t194732 = true := by
  dsimp only [t194732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205307_ok,t205308_ok,t205309_ok]
  decide +kernel
def t194731 : CertTree := (.branch false t205304 [(2,t205305),(5,t205306)])
theorem t194731_ok : checkTreeNode 12 85 14 [1,5,0,10,3,0,8,4,11,7,2] [] [] t194731 = true := by
  dsimp only [t194731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205304_ok,t205305_ok,t205306_ok]
  decide +kernel
def t194730 : CertTree := (.advance 4 6 t205303)
theorem t194730_ok : checkTreeNode 12 85 14 [1,5,0,10,3,11,8,4,0,7,2] [] [] t194730 = true := by
  dsimp only [t194730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205303_ok]
  decide +kernel
def t194729 : CertTree := (.branch false t205300 [(5,t205301),(8,t205302)])
theorem t194729_ok : checkTreeNode 12 85 14 [1,5,11,10,3,0,8,4,0,7,2] [] [] t194729 = true := by
  dsimp only [t194729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205300_ok,t205301_ok,t205302_ok]
  decide +kernel
def t194728 : CertTree := (.conflictDup 4 7 8 11)
theorem t194728_ok : checkTreeNode 12 85 14 [1,5,10,0,3,11,8,4,13,7,2] [] [] t194728 = true := by
  decide +kernel
def t194727 : CertTree := (.conflictDup 2 4 5 8)
theorem t194727_ok : checkTreeNode 12 85 14 [1,5,10,13,3,11,8,4,0,7,2] [] [] t194727 = true := by
  decide +kernel
def t194726 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194726_ok : checkTreeNode 12 85 14 [1,5,10,0,3,11,8,4,0,7,2] [13] [] t194726 = true := by
  decide +kernel
def t194725 : CertTree := (.conflictDup 1 4 7 11)
theorem t194725_ok : checkTreeNode 12 85 14 [1,5,10,11,3,0,8,4,13,7,2] [] [] t194725 = true := by
  decide +kernel
def t194724 : CertTree := (.conflictDup 2 4 5 7)
theorem t194724_ok : checkTreeNode 12 85 14 [1,5,10,11,3,13,8,4,0,7,2] [] [] t194724 = true := by
  decide +kernel
def t194723 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194723_ok : checkTreeNode 12 85 14 [1,5,10,11,3,0,8,4,0,7,2] [13] [] t194723 = true := by
  decide +kernel
def t194722 : CertTree := (.conflictDup 5 8 8 11)
theorem t194722_ok : checkTreeNode 12 85 14 [1,5,0,12,3,8,10,4,13,7,2] [] [] t194722 = true := by
  decide +kernel
def t194721 : CertTree := (.conflictDup 1 3 5 7)
theorem t194721_ok : checkTreeNode 12 85 14 [1,5,13,12,3,8,10,4,0,7,2] [] [] t194721 = true := by
  decide +kernel
def t194720 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194720_ok : checkTreeNode 12 85 14 [1,5,0,12,3,8,10,4,0,7,2] [13] [] t194720 = true := by
  decide +kernel
def t194719 : CertTree := (.branch false t205297 [(2,t205298),(8,t205299)])
theorem t194719_ok : checkTreeNode 12 85 14 [1,5,0,10,3,8,12,4,0,7,2] [] [] t194719 = true := by
  dsimp only [t194719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205297_ok,t205298_ok,t205299_ok]
  decide +kernel
def t194718 : CertTree := (.conflictDup 4 6 6 8)
theorem t194718_ok : checkTreeNode 12 85 14 [1,5,0,8,3,13,12,4,10,7,2] [] [] t194718 = true := by
  decide +kernel
def t194717 : CertTree := (.conflictDup 0 3 8 11)
theorem t194717_ok : checkTreeNode 12 85 14 [1,5,13,8,3,0,12,4,10,7,2] [] [] t194717 = true := by
  decide +kernel
def t194716 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194716_ok : checkTreeNode 12 85 14 [1,5,0,8,3,0,12,4,10,7,2] [13] [] t194716 = true := by
  decide +kernel
def t194715 : CertTree := (.conflictDup 5 7 7 10)
theorem t194715_ok : checkTreeNode 12 85 14 [1,5,0,8,3,13,10,4,12,7,2] [] [] t194715 = true := by
  decide +kernel
def t194714 : CertTree := (.conflictDup 2 4 8 11)
theorem t194714_ok : checkTreeNode 12 85 14 [1,5,13,8,3,0,10,4,12,7,2] [] [] t194714 = true := by
  decide +kernel
def t194713 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194713_ok : checkTreeNode 12 85 14 [1,5,0,8,3,0,10,4,12,7,2] [13] [] t194713 = true := by
  decide +kernel
def t194712 : CertTree := (.conflictDup 5 7 8 11)
theorem t194712_ok : checkTreeNode 12 85 14 [1,5,0,8,3,12,10,4,13,7,2] [] [] t194712 = true := by
  decide +kernel
def t194711 : CertTree := (.conflictDup 1 4 5 8)
theorem t194711_ok : checkTreeNode 12 85 14 [1,5,13,8,3,12,10,4,0,7,2] [] [] t194711 = true := by
  decide +kernel
def t194710 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194710_ok : checkTreeNode 12 85 14 [1,5,0,8,3,12,10,4,0,7,2] [13] [] t194710 = true := by
  decide +kernel
def t194709 : CertTree := (.branch false t205294 [(2,t205295),(8,t205296)])
theorem t194709_ok : checkTreeNode 12 85 14 [1,5,0,8,3,10,12,4,0,7,2] [] [] t194709 = true := by
  dsimp only [t194709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205294_ok,t205295_ok,t205296_ok]
  decide +kernel
def t194708 : CertTree := (.conflictDup 4 8 8 11)
theorem t194708_ok : checkTreeNode 12 85 14 [1,5,0,0,3,9,7,4,13,8,2] [] [] t194708 = true := by
  decide +kernel
def t194707 : CertTree := (.conflictDup 3 5 5 7)
theorem t194707_ok : checkTreeNode 12 85 14 [1,5,0,13,3,9,7,4,0,8,2] [] [] t194707 = true := by
  decide +kernel
def t194706 : CertTree := (.conflictDup 0 3 4 7)
theorem t194706_ok : checkTreeNode 12 85 14 [1,5,13,0,3,9,7,4,0,8,2] [] [] t194706 = true := by
  decide +kernel
def t194705 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t194705_ok : checkTreeNode 12 85 14 [1,5,0,0,3,9,7,4,0,8,2] [13] [] t194705 = true := by
  decide +kernel
def t194704 : CertTree := (.conflictDup 5 7 8 10)
theorem t194704_ok : checkTreeNode 12 85 14 [1,5,9,0,3,13,7,4,12,8,2] [] [] t194704 = true := by
  decide +kernel
def t194703 : CertTree := (.conflictDup 2 4 8 11)
theorem t194703_ok : checkTreeNode 12 85 14 [1,5,9,13,3,0,7,4,12,8,2] [] [] t194703 = true := by
  decide +kernel
def t194702 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t194702_ok : checkTreeNode 12 85 14 [1,5,9,0,3,0,7,4,12,8,2] [13] [] t194702 = true := by
  decide +kernel
def t194701 : CertTree := (.conflictDup 6 8 8 10)
theorem t194701_ok : checkTreeNode 12 85 14 [1,5,0,0,3,7,13,4,8,9,2] [] [] t194701 = true := by
  decide +kernel
def t194700 : CertTree := (.conflictDup 3 6 7 11)
theorem t194700_ok : checkTreeNode 12 85 14 [1,5,0,13,3,7,0,4,8,9,2] [] [] t194700 = true := by
  decide +kernel
def t194699 : CertTree := (.conflictDup 0 3 8 11)
theorem t194699_ok : checkTreeNode 12 85 14 [1,5,13,0,3,7,0,4,8,9,2] [] [] t194699 = true := by
  decide +kernel
def t194698 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t194698_ok : checkTreeNode 12 85 14 [1,5,0,0,3,7,0,4,8,9,2] [13] [] t194698 = true := by
  decide +kernel
def t194697 : CertTree := (.advance 1 3 t205293)
theorem t194697_ok : checkTreeNode 12 85 14 [1,5,9,0,3,7,0,4,8,11,2] [] [] t194697 = true := by
  dsimp only [t194697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205293_ok]
  decide +kernel
def t194696 : CertTree := (.advance 0 3 t205292)
theorem t194696_ok : checkTreeNode 12 85 14 [1,5,8,0,3,7,0,4,12,9,2] [] [] t194696 = true := by
  dsimp only [t194696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205292_ok]
  decide +kernel
def t194695 : CertTree := (.advance 0 3 t205291)
theorem t194695_ok : checkTreeNode 12 85 14 [1,5,8,0,3,7,12,4,0,9,2] [] [] t194695 = true := by
  dsimp only [t194695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205291_ok]
  decide +kernel
def t194694 : CertTree := (.conflictDup 6 8 8 10)
theorem t194694_ok : checkTreeNode 12 85 14 [1,5,0,7,3,0,13,4,8,9,2] [] [] t194694 = true := by
  decide +kernel
def t194693 : CertTree := (.conflictDup 3 6 7 11)
theorem t194693_ok : checkTreeNode 12 85 14 [1,5,0,7,3,13,0,4,8,9,2] [] [] t194693 = true := by
  decide +kernel
def t194692 : CertTree := (.conflictDup 0 3 8 11)
theorem t194692_ok : checkTreeNode 12 85 14 [1,5,13,7,3,0,0,4,8,9,2] [] [] t194692 = true := by
  decide +kernel
def t194691 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t194691_ok : checkTreeNode 12 85 14 [1,5,0,7,3,0,0,4,8,9,2] [13] [] t194691 = true := by
  decide +kernel
def t173290 : CertTree := (.advance 4 6 t194733)
theorem t173290_ok : checkTreeNode 12 85 13 [1,5,0,11,3,10,8,4,0,7,2] [] [] t173290 = true := by
  dsimp only [t173290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194733_ok]
  decide +kernel
def t173289 : CertTree := (.advance 4 6 t194732)
theorem t173289_ok : checkTreeNode 12 85 13 [1,5,11,0,3,10,8,4,0,7,2] [] [] t173289 = true := by
  dsimp only [t173289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194732_ok]
  decide +kernel
def t173288 : CertTree := (.advance 3 5 t194731)
theorem t173288_ok : checkTreeNode 12 85 13 [1,5,0,10,3,0,8,4,11,7,2] [] [] t173288 = true := by
  dsimp only [t173288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194731_ok]
  decide +kernel
def t173287 : CertTree := (.advance 3 5 t194730)
theorem t173287_ok : checkTreeNode 12 85 13 [1,5,0,10,3,11,8,4,0,7,2] [] [] t173287 = true := by
  dsimp only [t173287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194730_ok]
  decide +kernel
def t173286 : CertTree := (.advance 3 5 t194729)
theorem t173286_ok : checkTreeNode 12 85 13 [1,5,11,10,3,0,8,4,0,7,2] [] [] t173286 = true := by
  dsimp only [t173286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194729_ok]
  decide +kernel
def t173285 : CertTree := (.branch false t194726 [(3,t194727),(8,t194728)])
theorem t173285_ok : checkTreeNode 12 85 13 [1,5,10,0,3,11,8,4,0,7,2] [] [] t173285 = true := by
  dsimp only [t173285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194726_ok,t194727_ok,t194728_ok]
  decide +kernel
def t173284 : CertTree := (.branch false t194723 [(5,t194724),(8,t194725)])
theorem t173284_ok : checkTreeNode 12 85 13 [1,5,10,11,3,0,8,4,0,7,2] [] [] t173284 = true := by
  dsimp only [t173284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194723_ok,t194724_ok,t194725_ok]
  decide +kernel
def t173283 : CertTree := (.conflictDup 4 7 7 11)
theorem t173283_ok : checkTreeNode 12 85 13 [1,5,0,0,3,8,12,4,10,7,2] [] [] t173283 = true := by
  decide +kernel
def t173282 : CertTree := (.conflictDup 3 6 7 11)
theorem t173282_ok : checkTreeNode 12 85 13 [1,5,0,12,3,8,0,4,10,7,2] [] [] t173282 = true := by
  decide +kernel
def t173281 : CertTree := (.conflictDup 1 3 8 10)
theorem t173281_ok : checkTreeNode 12 85 13 [1,5,12,0,3,8,0,4,10,7,2] [] [] t173281 = true := by
  decide +kernel
def t173280 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173280_ok : checkTreeNode 12 85 13 [1,5,0,0,3,8,0,4,10,7,2] [12] [] t173280 = true := by
  decide +kernel
def t173279 : CertTree := (.conflictDup 4 7 8 11)
theorem t173279_ok : checkTreeNode 12 85 13 [1,5,0,0,3,8,10,4,12,7,2] [] [] t173279 = true := by
  decide +kernel
def t173278 : CertTree := (.branch false t194720 [(2,t194721),(8,t194722)])
theorem t173278_ok : checkTreeNode 12 85 13 [1,5,0,12,3,8,10,4,0,7,2] [] [] t173278 = true := by
  dsimp only [t173278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194720_ok,t194721_ok,t194722_ok]
  decide +kernel
def t173277 : CertTree := (.conflictDup 0 3 5 7)
theorem t173277_ok : checkTreeNode 12 85 13 [1,5,12,0,3,8,10,4,0,7,2] [] [] t173277 = true := by
  decide +kernel
def t173276 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173276_ok : checkTreeNode 12 85 13 [1,5,0,0,3,8,10,4,0,7,2] [12] [] t173276 = true := by
  decide +kernel
def t173275 : CertTree := (.conflictDup 3 6 8 11)
theorem t173275_ok : checkTreeNode 12 85 13 [1,5,0,10,3,8,0,4,12,7,2] [] [] t173275 = true := by
  decide +kernel
def t173274 : CertTree := (.advance 3 5 t194719)
theorem t173274_ok : checkTreeNode 12 85 13 [1,5,0,10,3,8,12,4,0,7,2] [] [] t173274 = true := by
  dsimp only [t173274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194719_ok]
  decide +kernel
def t173273 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t173273_ok : checkTreeNode 12 85 13 [1,5,12,10,3,8,0,4,0,7,2] [] [] t173273 = true := by
  decide +kernel
def t173272 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173272_ok : checkTreeNode 12 85 13 [1,5,0,10,3,8,0,4,0,7,2] [12] [] t173272 = true := by
  decide +kernel
def t173271 : CertTree := (.conflictDup 0 3 7 9)
theorem t173271_ok : checkTreeNode 12 85 13 [1,5,10,0,3,8,0,4,12,7,2] [] [] t173271 = true := by
  decide +kernel
def t173270 : CertTree := (.conflictDup 0 3 6 8)
theorem t173270_ok : checkTreeNode 12 85 13 [1,5,10,0,3,8,12,4,0,7,2] [] [] t173270 = true := by
  decide +kernel
def t173269 : CertTree := (.conflictDup 1 3 3 5)
theorem t173269_ok : checkTreeNode 12 85 13 [1,5,10,12,3,8,0,4,0,7,2] [] [] t173269 = true := by
  decide +kernel
def t173268 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173268_ok : checkTreeNode 12 85 13 [1,5,10,0,3,8,0,4,0,7,2] [12] [] t173268 = true := by
  decide +kernel
def t173267 : CertTree := (.branch false t194716 [(2,t194717),(5,t194718)])
theorem t173267_ok : checkTreeNode 12 85 13 [1,5,0,8,3,0,12,4,10,7,2] [] [] t173267 = true := by
  dsimp only [t173267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194716_ok,t194717_ok,t194718_ok]
  decide +kernel
def t173266 : CertTree := (.conflictDup 3 6 7 11)
theorem t173266_ok : checkTreeNode 12 85 13 [1,5,0,8,3,12,0,4,10,7,2] [] [] t173266 = true := by
  decide +kernel
def t173265 : CertTree := (.conflictDup 1 3 8 10)
theorem t173265_ok : checkTreeNode 12 85 13 [1,5,12,8,3,0,0,4,10,7,2] [] [] t173265 = true := by
  decide +kernel
def t173264 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t173264_ok : checkTreeNode 12 85 13 [1,5,0,8,3,0,0,4,10,7,2] [12] [] t173264 = true := by
  decide +kernel
def t173263 : CertTree := (.branch false t194713 [(2,t194714),(5,t194715)])
theorem t173263_ok : checkTreeNode 12 85 13 [1,5,0,8,3,0,10,4,12,7,2] [] [] t173263 = true := by
  dsimp only [t173263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194713_ok,t194714_ok,t194715_ok]
  decide +kernel
def t173262 : CertTree := (.branch false t194710 [(2,t194711),(8,t194712)])
theorem t173262_ok : checkTreeNode 12 85 13 [1,5,0,8,3,12,10,4,0,7,2] [] [] t173262 = true := by
  dsimp only [t173262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194710_ok,t194711_ok,t194712_ok]
  decide +kernel
def t173261 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t173261_ok : checkTreeNode 12 85 13 [1,5,12,8,3,0,10,4,0,7,2] [] [] t173261 = true := by
  decide +kernel
def t173260 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t173260_ok : checkTreeNode 12 85 13 [1,5,0,8,3,0,10,4,0,7,2] [12] [] t173260 = true := by
  decide +kernel
def t173259 : CertTree := (.conflictDup 3 6 8 11)
theorem t173259_ok : checkTreeNode 12 85 13 [1,5,0,8,3,10,0,4,12,7,2] [] [] t173259 = true := by
  decide +kernel
def t173258 : CertTree := (.advance 4 6 t194709)
theorem t173258_ok : checkTreeNode 12 85 13 [1,5,0,8,3,10,12,4,0,7,2] [] [] t173258 = true := by
  dsimp only [t173258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194709_ok]
  decide +kernel
def t173257 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t173257_ok : checkTreeNode 12 85 13 [1,5,12,8,3,10,0,4,0,7,2] [] [] t173257 = true := by
  decide +kernel
def t173256 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173256_ok : checkTreeNode 12 85 13 [1,5,0,8,3,10,0,4,0,7,2] [12] [] t173256 = true := by
  decide +kernel
def t173255 : CertTree := (.branch false t194705 [(2,t194706),(3,t194707),(8,t194708)])
theorem t173255_ok : checkTreeNode 12 85 13 [1,5,0,0,3,9,7,4,0,8,2] [] [] t173255 = true := by
  dsimp only [t173255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194705_ok,t194706_ok,t194707_ok,t194708_ok]
  decide +kernel
def t173254 : CertTree := (.branch false t194702 [(3,t194703),(5,t194704)])
theorem t173254_ok : checkTreeNode 12 85 13 [1,5,9,0,3,0,7,4,12,8,2] [] [] t173254 = true := by
  dsimp only [t173254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194702_ok,t194703_ok,t194704_ok]
  decide +kernel
def t173253 : CertTree := (.conflictDup 0 3 4 6)
theorem t173253_ok : checkTreeNode 12 85 13 [1,5,9,0,3,12,7,4,0,8,2] [] [] t173253 = true := by
  decide +kernel
def t173252 : CertTree := (.conflictDup 0 3 3 5)
theorem t173252_ok : checkTreeNode 12 85 13 [1,5,9,12,3,0,7,4,0,8,2] [] [] t173252 = true := by
  decide +kernel
def t173251 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173251_ok : checkTreeNode 12 85 13 [1,5,9,0,3,0,7,4,0,8,2] [12] [] t173251 = true := by
  decide +kernel
def t173250 : CertTree := (.branch false t194698 [(2,t194699),(3,t194700),(6,t194701)])
theorem t173250_ok : checkTreeNode 12 85 13 [1,5,0,0,3,7,0,4,8,9,2] [] [] t173250 = true := by
  dsimp only [t173250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194698_ok,t194699_ok,t194700_ok,t194701_ok]
  decide +kernel
def t173249 : CertTree := (.advance 9 11 t194697)
theorem t173249_ok : checkTreeNode 12 85 13 [1,5,9,0,3,7,0,4,8,11,2] [] [] t173249 = true := by
  dsimp only [t173249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194697_ok]
  decide +kernel
def t173248 : CertTree := (.advance 1 3 t194696)
theorem t173248_ok : checkTreeNode 12 85 13 [1,5,8,0,3,7,0,4,12,9,2] [] [] t173248 = true := by
  dsimp only [t173248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194696_ok]
  decide +kernel
def t173247 : CertTree := (.advance 1 3 t194695)
theorem t173247_ok : checkTreeNode 12 85 13 [1,5,8,0,3,7,12,4,0,9,2] [] [] t173247 = true := by
  dsimp only [t173247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194695_ok]
  decide +kernel
def t173246 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t173246_ok : checkTreeNode 12 85 13 [1,5,8,12,3,7,0,4,0,9,2] [] [] t173246 = true := by
  decide +kernel
def t173245 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173245_ok : checkTreeNode 12 85 13 [1,5,8,0,3,7,0,4,0,9,2] [12] [] t173245 = true := by
  decide +kernel
def t173244 : CertTree := (.branch false t194691 [(2,t194692),(5,t194693),(6,t194694)])
theorem t173244_ok : checkTreeNode 12 85 13 [1,5,0,7,3,0,0,4,8,9,2] [] [] t173244 = true := by
  dsimp only [t173244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194691_ok,t194692_ok,t194693_ok,t194694_ok]
  decide +kernel
def t139078 : CertTree := (.conflictDup 5 7 8 11)
theorem t139078_ok : checkTreeNode 12 85 12 [1,5,0,0,3,11,8,4,10,7,2] [] [] t139078 = true := by
  decide +kernel
def t139077 : CertTree := (.conflictDup 3 5 7 9)
theorem t139077_ok : checkTreeNode 12 85 12 [1,5,0,11,3,0,8,4,10,7,2] [] [] t139077 = true := by
  decide +kernel
def t139076 : CertTree := (.conflictDup 0 3 8 10)
theorem t139076_ok : checkTreeNode 12 85 12 [1,5,11,0,3,0,8,4,10,7,2] [] [] t139076 = true := by
  decide +kernel
def t139075 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139075_ok : checkTreeNode 12 85 12 [1,5,0,0,3,0,8,4,10,7,2] [11] [] t139075 = true := by
  decide +kernel
def t139074 : CertTree := (.conflictDup 5 7 8 10)
theorem t139074_ok : checkTreeNode 12 85 12 [1,5,0,0,3,10,8,4,11,7,2] [] [] t139074 = true := by
  decide +kernel
def t139073 : CertTree := (.advance 6 8 t173290)
theorem t139073_ok : checkTreeNode 12 85 12 [1,5,0,11,3,10,8,4,0,7,2] [] [] t139073 = true := by
  dsimp only [t139073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173290_ok]
  decide +kernel
def t139072 : CertTree := (.advance 6 8 t173289)
theorem t139072_ok : checkTreeNode 12 85 12 [1,5,11,0,3,10,8,4,0,7,2] [] [] t139072 = true := by
  dsimp only [t139072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173289_ok]
  decide +kernel
def t139071 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t139071_ok : checkTreeNode 12 85 12 [1,5,0,0,3,10,8,4,0,7,2] [11] [] t139071 = true := by
  decide +kernel
def t139070 : CertTree := (.advance 6 8 t173288)
theorem t139070_ok : checkTreeNode 12 85 12 [1,5,0,10,3,0,8,4,11,7,2] [] [] t139070 = true := by
  dsimp only [t139070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173288_ok]
  decide +kernel
def t139069 : CertTree := (.advance 6 8 t173287)
theorem t139069_ok : checkTreeNode 12 85 12 [1,5,0,10,3,11,8,4,0,7,2] [] [] t139069 = true := by
  dsimp only [t139069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173287_ok]
  decide +kernel
def t139068 : CertTree := (.advance 6 8 t173286)
theorem t139068_ok : checkTreeNode 12 85 12 [1,5,11,10,3,0,8,4,0,7,2] [] [] t139068 = true := by
  dsimp only [t139068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173286_ok]
  decide +kernel
def t139067 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t139067_ok : checkTreeNode 12 85 12 [1,5,0,10,3,0,8,4,0,7,2] [11] [] t139067 = true := by
  decide +kernel
def t139066 : CertTree := (.conflictDup 1 3 7 9)
theorem t139066_ok : checkTreeNode 12 85 12 [1,5,10,0,3,0,8,4,11,7,2] [] [] t139066 = true := by
  decide +kernel
def t139065 : CertTree := (.advance 6 8 t173285)
theorem t139065_ok : checkTreeNode 12 85 12 [1,5,10,0,3,11,8,4,0,7,2] [] [] t139065 = true := by
  dsimp only [t139065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173285_ok]
  decide +kernel
def t139064 : CertTree := (.advance 6 8 t173284)
theorem t139064_ok : checkTreeNode 12 85 12 [1,5,10,11,3,0,8,4,0,7,2] [] [] t139064 = true := by
  dsimp only [t139064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173284_ok]
  decide +kernel
def t139063 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139063_ok : checkTreeNode 12 85 12 [1,5,10,0,3,0,8,4,0,7,2] [11] [] t139063 = true := by
  decide +kernel
def t139062 : CertTree := (.branch false t173280 [(2,t173281),(3,t173282),(6,t173283)])
theorem t139062_ok : checkTreeNode 12 85 12 [1,5,0,0,3,8,0,4,10,7,2] [] [] t139062 = true := by
  dsimp only [t139062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173280_ok,t173281_ok,t173282_ok,t173283_ok]
  decide +kernel
def t139061 : CertTree := (.branch false t173276 [(2,t173277),(3,t173278),(8,t173279)])
theorem t139061_ok : checkTreeNode 12 85 12 [1,5,0,0,3,8,10,4,0,7,2] [] [] t139061 = true := by
  dsimp only [t139061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173276_ok,t173277_ok,t173278_ok,t173279_ok]
  decide +kernel
def t139060 : CertTree := (.branch false t173272 [(2,t173273),(6,t173274),(8,t173275)])
theorem t139060_ok : checkTreeNode 12 85 12 [1,5,0,10,3,8,0,4,0,7,2] [] [] t139060 = true := by
  dsimp only [t139060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173272_ok,t173273_ok,t173274_ok,t173275_ok]
  decide +kernel
def t139059 : CertTree := (.branch false t173268 [(3,t173269),(6,t173270),(8,t173271)])
theorem t139059_ok : checkTreeNode 12 85 12 [1,5,10,0,3,8,0,4,0,7,2] [] [] t139059 = true := by
  dsimp only [t139059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173268_ok,t173269_ok,t173270_ok,t173271_ok]
  decide +kernel
def t139058 : CertTree := (.branch false t173264 [(2,t173265),(5,t173266),(6,t173267)])
theorem t139058_ok : checkTreeNode 12 85 12 [1,5,0,8,3,0,0,4,10,7,2] [] [] t139058 = true := by
  dsimp only [t139058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173264_ok,t173265_ok,t173266_ok,t173267_ok]
  decide +kernel
def t139057 : CertTree := (.branch false t173260 [(2,t173261),(5,t173262),(8,t173263)])
theorem t139057_ok : checkTreeNode 12 85 12 [1,5,0,8,3,0,10,4,0,7,2] [] [] t139057 = true := by
  dsimp only [t139057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173260_ok,t173261_ok,t173262_ok,t173263_ok]
  decide +kernel
def t139056 : CertTree := (.branch false t173256 [(2,t173257),(6,t173258),(8,t173259)])
theorem t139056_ok : checkTreeNode 12 85 12 [1,5,0,8,3,10,0,4,0,7,2] [] [] t139056 = true := by
  dsimp only [t139056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173256_ok,t173257_ok,t173258_ok,t173259_ok]
  decide +kernel
def t139055 : CertTree := (.advance 4 6 t173255)
theorem t139055_ok : checkTreeNode 12 85 12 [1,5,0,0,3,9,7,4,0,8,2] [] [] t139055 = true := by
  dsimp only [t139055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173255_ok]
  decide +kernel
def t139054 : CertTree := (.branch false t173251 [(3,t173252),(5,t173253),(8,t173254)])
theorem t139054_ok : checkTreeNode 12 85 12 [1,5,9,0,3,0,7,4,0,8,2] [] [] t139054 = true := by
  dsimp only [t139054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173251_ok,t173252_ok,t173253_ok,t173254_ok]
  decide +kernel
def t139053 : CertTree := (.advance 7 9 t173250)
theorem t139053_ok : checkTreeNode 12 85 12 [1,5,0,0,3,7,0,4,8,9,2] [] [] t139053 = true := by
  dsimp only [t139053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173250_ok]
  decide +kernel
def t139052 : CertTree := (.advance 7 9 t173249)
theorem t139052_ok : checkTreeNode 12 85 12 [1,5,9,0,3,7,0,4,8,11,2] [] [] t139052 = true := by
  dsimp only [t139052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173249_ok]
  decide +kernel
def t139051 : CertTree := (.conflictDup 0 3 6 8)
theorem t139051_ok : checkTreeNode 12 85 12 [1,5,9,0,3,7,11,4,8,0,2] [] [] t139051 = true := by
  decide +kernel
def t139050 : CertTree := (.conflictDup 1 3 3 5)
theorem t139050_ok : checkTreeNode 12 85 12 [1,5,9,11,3,7,0,4,8,0,2] [] [] t139050 = true := by
  decide +kernel
def t139049 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t139049_ok : checkTreeNode 12 85 12 [1,5,9,0,3,7,0,4,8,0,2] [11] [] t139049 = true := by
  decide +kernel
def t139048 : CertTree := (.branch false t173245 [(3,t173246),(6,t173247),(8,t173248)])
theorem t139048_ok : checkTreeNode 12 85 12 [1,5,8,0,3,7,0,4,0,9,2] [] [] t139048 = true := by
  dsimp only [t139048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173245_ok,t173246_ok,t173247_ok,t173248_ok]
  decide +kernel
def t139047 : CertTree := (.advance 7 9 t173244)
theorem t139047_ok : checkTreeNode 12 85 12 [1,5,0,7,3,0,0,4,8,9,2] [] [] t139047 = true := by
  dsimp only [t139047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173244_ok]
  decide +kernel
def t100325 : CertTree := (.branch false t139075 [(2,t139076),(3,t139077),(5,t139078)])
theorem t100325_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,8,4,10,7,2] [] [] t100325 = true := by
  dsimp only [t100325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139075_ok,t139076_ok,t139077_ok,t139078_ok]
  decide +kernel
def t100324 : CertTree := (.branch false t139071 [(2,t139072),(3,t139073),(8,t139074)])
theorem t100324_ok : checkTreeNode 12 85 11 [1,5,0,0,3,10,8,4,0,7,2] [] [] t100324 = true := by
  dsimp only [t100324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139071_ok,t139072_ok,t139073_ok,t139074_ok]
  decide +kernel
def t100323 : CertTree := (.branch false t139067 [(2,t139068),(5,t139069),(8,t139070)])
theorem t100323_ok : checkTreeNode 12 85 11 [1,5,0,10,3,0,8,4,0,7,2] [] [] t100323 = true := by
  dsimp only [t100323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139067_ok,t139068_ok,t139069_ok,t139070_ok]
  decide +kernel
def t100322 : CertTree := (.branch false t139063 [(3,t139064),(5,t139065),(8,t139066)])
theorem t100322_ok : checkTreeNode 12 85 11 [1,5,10,0,3,0,8,4,0,7,2] [] [] t100322 = true := by
  dsimp only [t100322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139063_ok,t139064_ok,t139065_ok,t139066_ok]
  decide +kernel
def t100321 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100321_ok : checkTreeNode 12 85 11 [1,5,0,0,3,0,8,4,0,7,2] [10] [] t100321 = true := by
  decide +kernel
def t100320 : CertTree := (.advance 4 6 t139062)
theorem t100320_ok : checkTreeNode 12 85 11 [1,5,0,0,3,8,0,4,10,7,2] [] [] t100320 = true := by
  dsimp only [t100320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139062_ok]
  decide +kernel
def t100319 : CertTree := (.advance 4 6 t139061)
theorem t100319_ok : checkTreeNode 12 85 11 [1,5,0,0,3,8,10,4,0,7,2] [] [] t100319 = true := by
  dsimp only [t100319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139061_ok]
  decide +kernel
def t100318 : CertTree := (.advance 4 6 t139060)
theorem t100318_ok : checkTreeNode 12 85 11 [1,5,0,10,3,8,0,4,0,7,2] [] [] t100318 = true := by
  dsimp only [t100318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139060_ok]
  decide +kernel
def t100317 : CertTree := (.advance 4 6 t139059)
theorem t100317_ok : checkTreeNode 12 85 11 [1,5,10,0,3,8,0,4,0,7,2] [] [] t100317 = true := by
  dsimp only [t100317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139059_ok]
  decide +kernel
def t100316 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100316_ok : checkTreeNode 12 85 11 [1,5,0,0,3,8,0,4,0,7,2] [10] [] t100316 = true := by
  decide +kernel
def t100315 : CertTree := (.advance 3 5 t139058)
theorem t100315_ok : checkTreeNode 12 85 11 [1,5,0,8,3,0,0,4,10,7,2] [] [] t100315 = true := by
  dsimp only [t100315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139058_ok]
  decide +kernel
def t100314 : CertTree := (.advance 3 5 t139057)
theorem t100314_ok : checkTreeNode 12 85 11 [1,5,0,8,3,0,10,4,0,7,2] [] [] t100314 = true := by
  dsimp only [t100314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139057_ok]
  decide +kernel
def t100313 : CertTree := (.advance 3 5 t139056)
theorem t100313_ok : checkTreeNode 12 85 11 [1,5,0,8,3,10,0,4,0,7,2] [] [] t100313 = true := by
  dsimp only [t100313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139056_ok]
  decide +kernel
def t100312 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t100312_ok : checkTreeNode 12 85 11 [1,5,10,8,3,0,0,4,0,7,2] [] [] t100312 = true := by
  decide +kernel
def t100311 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100311_ok : checkTreeNode 12 85 11 [1,5,0,8,3,0,0,4,0,7,2] [10] [] t100311 = true := by
  decide +kernel
def t100310 : CertTree := (.conflictDup 0 3 7 9)
theorem t100310_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,0,4,10,7,2] [] [] t100310 = true := by
  decide +kernel
def t100309 : CertTree := (.conflictDup 0 3 6 8)
theorem t100309_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,10,4,0,7,2] [] [] t100309 = true := by
  decide +kernel
def t100308 : CertTree := (.conflictDup 1 3 4 6)
theorem t100308_ok : checkTreeNode 12 85 11 [1,5,8,0,3,10,0,4,0,7,2] [] [] t100308 = true := by
  decide +kernel
def t100307 : CertTree := (.conflictDup 1 3 3 5)
theorem t100307_ok : checkTreeNode 12 85 11 [1,5,8,10,3,0,0,4,0,7,2] [] [] t100307 = true := by
  decide +kernel
def t100306 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t100306_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,0,4,0,7,2] [10] [] t100306 = true := by
  decide +kernel
def t100305 : CertTree := (.conflictDup 4 6 9 11)
theorem t100305_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,0,4,7,10,2] [] [] t100305 = true := by
  decide +kernel
def t100304 : CertTree := (.conflictDup 0 3 6 8)
theorem t100304_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,10,4,7,0,2] [] [] t100304 = true := by
  decide +kernel
def t100303 : CertTree := (.conflictDup 1 3 3 5)
theorem t100303_ok : checkTreeNode 12 85 11 [1,5,8,10,3,9,0,4,7,0,2] [] [] t100303 = true := by
  decide +kernel
def t100302 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t100302_ok : checkTreeNode 12 85 11 [1,5,8,0,3,9,0,4,7,0,2] [10] [] t100302 = true := by
  decide +kernel
def t100301 : CertTree := (.advance 6 8 t139055)
theorem t100301_ok : checkTreeNode 12 85 11 [1,5,0,0,3,9,7,4,0,8,2] [] [] t100301 = true := by
  dsimp only [t100301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139055_ok]
  decide +kernel
def t100300 : CertTree := (.advance 6 8 t139054)
theorem t100300_ok : checkTreeNode 12 85 11 [1,5,9,0,3,0,7,4,0,8,2] [] [] t100300 = true := by
  dsimp only [t100300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139054_ok]
  decide +kernel
def t100299 : CertTree := (.advance 9 11 t139053)
theorem t100299_ok : checkTreeNode 12 85 11 [1,5,0,0,3,7,0,4,8,9,2] [] [] t100299 = true := by
  dsimp only [t100299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139053_ok]
  decide +kernel
def t100298 : CertTree := (.branch false t139049 [(3,t139050),(6,t139051),(9,t139052)])
theorem t100298_ok : checkTreeNode 12 85 11 [1,5,9,0,3,7,0,4,8,0,2] [] [] t100298 = true := by
  dsimp only [t100298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139049_ok,t139050_ok,t139051_ok,t139052_ok]
  decide +kernel
def t100297 : CertTree := (.advance 9 11 t139048)
theorem t100297_ok : checkTreeNode 12 85 11 [1,5,8,0,3,7,0,4,0,9,2] [] [] t100297 = true := by
  dsimp only [t100297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139048_ok]
  decide +kernel
def t100296 : CertTree := (.advance 9 11 t139047)
theorem t100296_ok : checkTreeNode 12 85 11 [1,5,0,7,3,0,0,4,8,9,2] [] [] t100296 = true := by
  dsimp only [t100296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139047_ok]
  decide +kernel
def t62445 : CertTree := (.branch false t100321 [(2,t100322),(3,t100323),(5,t100324),(8,t100325)])
theorem t62445_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,8,4,0,7,2] [] [] t62445 = true := by
  dsimp only [t62445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100321_ok,t100322_ok,t100323_ok,t100324_ok,t100325_ok]
  decide +kernel
def t62444 : CertTree := (.branch false t100316 [(2,t100317),(3,t100318),(6,t100319),(8,t100320)])
theorem t62444_ok : checkTreeNode 12 85 10 [1,5,0,0,3,8,0,4,0,7,2] [] [] t62444 = true := by
  dsimp only [t62444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100316_ok,t100317_ok,t100318_ok,t100319_ok,t100320_ok]
  decide +kernel
def t62443 : CertTree := (.branch false t100311 [(2,t100312),(5,t100313),(6,t100314),(8,t100315)])
theorem t62443_ok : checkTreeNode 12 85 10 [1,5,0,8,3,0,0,4,0,7,2] [] [] t62443 = true := by
  dsimp only [t62443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100311_ok,t100312_ok,t100313_ok,t100314_ok,t100315_ok]
  decide +kernel
def t62442 : CertTree := (.branch false t100306 [(3,t100307),(5,t100308),(6,t100309),(8,t100310)])
theorem t62442_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,0,4,0,7,2] [] [] t62442 = true := by
  dsimp only [t62442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100306_ok,t100307_ok,t100308_ok,t100309_ok,t100310_ok]
  decide +kernel
def t62441 : CertTree := (.conflictDup 7 9 9 11)
theorem t62441_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,0,4,7,9,2] [] [] t62441 = true := by
  decide +kernel
def t62440 : CertTree := (.conflictDup 1 3 6 8)
theorem t62440_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,9,4,7,0,2] [] [] t62440 = true := by
  decide +kernel
def t62439 : CertTree := (.branch false t100302 [(3,t100303),(6,t100304),(9,t100305)])
theorem t62439_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,0,4,7,0,2] [] [] t62439 = true := by
  dsimp only [t62439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100302_ok,t100303_ok,t100304_ok,t100305_ok]
  decide +kernel
def t62438 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t62438_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,0,4,7,0,2] [] [] t62438 = true := by
  decide +kernel
def t62437 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t62437_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,0,4,7,0,2] [9] [] t62437 = true := by
  decide +kernel
def t62436 : CertTree := (.dual 5000 [(484,p 0x990628d2c518828c2),(161,p 0x890628d24318818c2)] [])
theorem t62436_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,7,4,9,8,2] [] [] t62436 = true := by
  decide +kernel
def t62435 : CertTree := (.advance 9 11 t100301)
theorem t62435_ok : checkTreeNode 12 85 10 [1,5,0,0,3,9,7,4,0,8,2] [] [] t62435 = true := by
  dsimp only [t62435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100301_ok]
  decide +kernel
def t62434 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t62434_ok : checkTreeNode 12 85 10 [1,5,0,9,3,0,7,4,0,8,2] [] [] t62434 = true := by
  decide +kernel
def t62433 : CertTree := (.advance 9 11 t100300)
theorem t62433_ok : checkTreeNode 12 85 10 [1,5,9,0,3,0,7,4,0,8,2] [] [] t62433 = true := by
  dsimp only [t62433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100300_ok]
  decide +kernel
def t62432 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t62432_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,7,4,0,8,2] [9] [] t62432 = true := by
  decide +kernel
def t62431 : CertTree := (.conflictDup 6 8 9 11)
theorem t62431_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,7,4,0,9,2] [] [] t62431 = true := by
  decide +kernel
def t62430 : CertTree := (.conflictDup 1 3 7 9)
theorem t62430_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,7,4,9,0,2] [] [] t62430 = true := by
  decide +kernel
def t62429 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t62429_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,7,4,0,0,2] [] [] t62429 = true := by
  decide +kernel
def t62428 : CertTree := (.dual 10001 [(417,p 0x2eb96940b49c99062873103186),(833,p 0x175cb4a04a4e4473143188),(833,p 0xb528318c)] [])
theorem t62428_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,7,4,0,0,2] [] [] t62428 = true := by
  decide +kernel
def t62427 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t62427_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,7,4,0,0,2] [9] [] t62427 = true := by
  decide +kernel
def t62426 : CertTree := (.advance 4 6 t100299)
theorem t62426_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,0,4,8,9,2] [] [] t62426 = true := by
  dsimp only [t62426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100299_ok]
  decide +kernel
def t62425 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t62425_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,9,4,8,0,2] [] [] t62425 = true := by
  decide +kernel
def t62424 : CertTree := (.conflictDup 3 5 7 9)
theorem t62424_ok : checkTreeNode 12 85 10 [1,5,0,9,3,7,0,4,8,0,2] [] [] t62424 = true := by
  decide +kernel
def t62423 : CertTree := (.advance 4 6 t100298)
theorem t62423_ok : checkTreeNode 12 85 10 [1,5,9,0,3,7,0,4,8,0,2] [] [] t62423 = true := by
  dsimp only [t62423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100298_ok]
  decide +kernel
def t62422 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t62422_ok : checkTreeNode 12 85 10 [1,5,0,0,3,7,0,4,8,0,2] [9] [] t62422 = true := by
  decide +kernel
def t62421 : CertTree := (.advance 4 6 t100297)
theorem t62421_ok : checkTreeNode 12 85 10 [1,5,8,0,3,7,0,4,0,9,2] [] [] t62421 = true := by
  dsimp only [t62421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100297_ok]
  decide +kernel
def t62420 : CertTree := (.conflictDup 1 3 7 9)
theorem t62420_ok : checkTreeNode 12 85 10 [1,5,8,0,3,7,0,4,9,0,2] [] [] t62420 = true := by
  decide +kernel
def t62419 : CertTree := (.conflictDup 1 3 6 8)
theorem t62419_ok : checkTreeNode 12 85 10 [1,5,8,0,3,7,9,4,0,0,2] [] [] t62419 = true := by
  decide +kernel
def t62418 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t62418_ok : checkTreeNode 12 85 10 [1,5,8,9,3,7,0,4,0,0,2] [] [] t62418 = true := by
  decide +kernel
def t62417 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t62417_ok : checkTreeNode 12 85 10 [1,5,8,0,3,7,0,4,0,0,2] [9] [] t62417 = true := by
  decide +kernel
def t62416 : CertTree := (.advance 3 5 t100296)
theorem t62416_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,0,4,8,9,2] [] [] t62416 = true := by
  dsimp only [t62416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100296_ok]
  decide +kernel
def t62415 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t62415_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,9,4,8,0,2] [] [] t62415 = true := by
  decide +kernel
def t62414 : CertTree := (.conflictDup 4 6 7 9)
theorem t62414_ok : checkTreeNode 12 85 10 [1,5,0,7,3,9,0,4,8,0,2] [] [] t62414 = true := by
  decide +kernel
def t62413 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t62413_ok : checkTreeNode 12 85 10 [1,5,9,7,3,0,0,4,8,0,2] [] [] t62413 = true := by
  decide +kernel
def t62412 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t62412_ok : checkTreeNode 12 85 10 [1,5,0,7,3,0,0,4,8,0,2] [9] [] t62412 = true := by
  decide +kernel
def t62411 : CertTree := (.conflictDup 0 3 7 9)
theorem t62411_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,0,4,9,8,2] [] [] t62411 = true := by
  decide +kernel
def t62410 : CertTree := (.conflictDup 0 3 6 8)
theorem t62410_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,9,4,0,8,2] [] [] t62410 = true := by
  decide +kernel
def t62409 : CertTree := (.conflictDup 1 3 4 6)
theorem t62409_ok : checkTreeNode 12 85 10 [1,5,7,0,3,9,0,4,0,8,2] [] [] t62409 = true := by
  decide +kernel
def t62408 : CertTree := (.conflictDup 1 3 3 5)
theorem t62408_ok : checkTreeNode 12 85 10 [1,5,7,9,3,0,0,4,0,8,2] [] [] t62408 = true := by
  decide +kernel
def t62407 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t62407_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,0,4,0,8,2] [9] [] t62407 = true := by
  decide +kernel
def t62406 : CertTree := (.conflictDup 4 6 9 11)
theorem t62406_ok : checkTreeNode 12 85 10 [1,5,7,0,3,8,0,4,0,9,2] [] [] t62406 = true := by
  decide +kernel
def t62405 : CertTree := (.conflictDup 0 3 7 9)
theorem t62405_ok : checkTreeNode 12 85 10 [1,5,7,0,3,8,0,4,9,0,2] [] [] t62405 = true := by
  decide +kernel
def t62404 : CertTree := (.conflictDup 0 3 6 8)
theorem t62404_ok : checkTreeNode 12 85 10 [1,5,7,0,3,8,9,4,0,0,2] [] [] t62404 = true := by
  decide +kernel
def t62403 : CertTree := (.conflictDup 1 3 3 5)
theorem t62403_ok : checkTreeNode 12 85 10 [1,5,7,9,3,8,0,4,0,0,2] [] [] t62403 = true := by
  decide +kernel
def t62402 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t62402_ok : checkTreeNode 12 85 10 [1,5,7,0,3,8,0,4,0,0,2] [9] [] t62402 = true := by
  decide +kernel
def t33244 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t33244_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,4,8,7,2] [] [] t33244 = true := by
  decide +kernel
def t33243 : CertTree := (.advance 9 11 t62445)
theorem t33243_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,8,4,0,7,2] [] [] t33243 = true := by
  dsimp only [t33243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62445_ok]
  decide +kernel
def t33242 : CertTree := (.advance 9 11 t62444)
theorem t33242_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,0,4,0,7,2] [] [] t33242 = true := by
  dsimp only [t33242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62444_ok]
  decide +kernel
def t33241 : CertTree := (.advance 9 11 t62443)
theorem t33241_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,0,4,0,7,2] [] [] t33241 = true := by
  dsimp only [t33241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62443_ok]
  decide +kernel
def t33240 : CertTree := (.advance 9 11 t62442)
theorem t33240_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,0,4,0,7,2] [] [] t33240 = true := by
  dsimp only [t33240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62442_ok]
  decide +kernel
def t33239 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t33239_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,4,0,7,2] [8] [] t33239 = true := by
  decide +kernel
def t33238 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t33238_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,4,7,8,2] [] [] t33238 = true := by
  decide +kernel
def t33237 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t33237_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,8,4,7,0,2] [] [] t33237 = true := by
  decide +kernel
def t33236 : CertTree := (.conflictDup 4 6 7 9)
theorem t33236_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,0,4,7,0,2] [] [] t33236 = true := by
  decide +kernel
def t33235 : CertTree := (.conflictDup 3 5 7 9)
theorem t33235_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,0,4,7,0,2] [] [] t33235 = true := by
  decide +kernel
def t33234 : CertTree := (.branch false t62437 [(3,t62438),(5,t62439),(6,t62440),(9,t62441)])
theorem t33234_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,0,4,7,0,2] [] [] t33234 = true := by
  dsimp only [t33234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62437_ok,t62438_ok,t62439_ok,t62440_ok,t62441_ok]
  decide +kernel
def t33233 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t33233_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,0,4,7,0,2] [8] [] t33233 = true := by
  decide +kernel
def t33232 : CertTree := (.branch false t62432 [(2,t62433),(3,t62434),(5,t62435),(8,t62436)])
theorem t33232_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,7,4,0,8,2] [] [] t33232 = true := by
  dsimp only [t33232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62432_ok,t62433_ok,t62434_ok,t62435_ok,t62436_ok]
  decide +kernel
def t33231 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t33231_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,7,4,8,0,2] [] [] t33231 = true := by
  decide +kernel
def t33230 : CertTree := (.conflictDup 4 6 6 8)
theorem t33230_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,7,4,0,0,2] [] [] t33230 = true := by
  decide +kernel
def t33229 : CertTree := (.conflictDup 3 5 6 8)
theorem t33229_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,7,4,0,0,2] [] [] t33229 = true := by
  decide +kernel
def t33228 : CertTree := (.branch false t62427 [(3,t62428),(5,t62429),(8,t62430),(9,t62431)])
theorem t33228_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,7,4,0,0,2] [] [] t33228 = true := by
  dsimp only [t33228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62427_ok,t62428_ok,t62429_ok,t62430_ok,t62431_ok]
  decide +kernel
def t33227 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t33227_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,7,4,0,0,2] [8] [] t33227 = true := by
  decide +kernel
def t33226 : CertTree := (.conflictDup 4 6 9 11)
theorem t33226_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,4,0,8,2] [] [] t33226 = true := by
  decide +kernel
def t33225 : CertTree := (.branch false t62422 [(2,t62423),(3,t62424),(6,t62425),(9,t62426)])
theorem t33225_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,4,8,0,2] [] [] t33225 = true := by
  dsimp only [t33225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62422_ok,t62423_ok,t62424_ok,t62425_ok,t62426_ok]
  decide +kernel
def t33224 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t33224_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,8,4,0,0,2] [] [] t33224 = true := by
  decide +kernel
def t33223 : CertTree := (.dual 9998 [(833,p 0x175cb4a0b92730839441c834618830c2),(1667,p 0x2e4a52)] [])
theorem t33223_ok : checkTreeNode 12 85 9 [1,5,0,8,3,7,0,4,0,0,2] [] [] t33223 = true := by
  decide +kernel
def t33222 : CertTree := (.branch false t62417 [(3,t62418),(6,t62419),(8,t62420),(9,t62421)])
theorem t33222_ok : checkTreeNode 12 85 9 [1,5,8,0,3,7,0,4,0,0,2] [] [] t33222 = true := by
  dsimp only [t33222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62417_ok,t62418_ok,t62419_ok,t62420_ok,t62421_ok]
  decide +kernel
def t33221 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t33221_ok : checkTreeNode 12 85 9 [1,5,0,0,3,7,0,4,0,0,2] [8] [] t33221 = true := by
  decide +kernel
def t33220 : CertTree := (.conflictDup 3 5 9 11)
theorem t33220_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,0,4,0,8,2] [] [] t33220 = true := by
  decide +kernel
def t33219 : CertTree := (.branch false t62412 [(2,t62413),(5,t62414),(6,t62415),(9,t62416)])
theorem t33219_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,0,4,8,0,2] [] [] t33219 = true := by
  dsimp only [t33219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62412_ok,t62413_ok,t62414_ok,t62415_ok,t62416_ok]
  decide +kernel
def t33218 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t33218_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,8,4,0,0,2] [] [] t33218 = true := by
  decide +kernel
def t33217 : CertTree := (.dual 9998 [(833,p 0x175cb4a0b92730839441c834618830c2),(1667,p 0x2e4a52)] [])
theorem t33217_ok : checkTreeNode 12 85 9 [1,5,0,7,3,8,0,4,0,0,2] [] [] t33217 = true := by
  decide +kernel
def t33216 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t33216_ok : checkTreeNode 12 85 9 [1,5,8,7,3,0,0,4,0,0,2] [] [] t33216 = true := by
  decide +kernel
def t33215 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t33215_ok : checkTreeNode 12 85 9 [1,5,0,7,3,0,0,4,0,0,2] [8] [] t33215 = true := by
  decide +kernel
def t33214 : CertTree := (.branch false t62407 [(3,t62408),(5,t62409),(6,t62410),(8,t62411)])
theorem t33214_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,0,4,0,8,2] [] [] t33214 = true := by
  dsimp only [t33214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62407_ok,t62408_ok,t62409_ok,t62410_ok,t62411_ok]
  decide +kernel
def t33213 : CertTree := (.conflictDup 1 3 7 9)
theorem t33213_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,0,4,8,0,2] [] [] t33213 = true := by
  decide +kernel
def t33212 : CertTree := (.conflictDup 1 3 6 8)
theorem t33212_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,8,4,0,0,2] [] [] t33212 = true := by
  decide +kernel
def t33211 : CertTree := (.branch false t62402 [(3,t62403),(6,t62404),(8,t62405),(9,t62406)])
theorem t33211_ok : checkTreeNode 12 85 9 [1,5,7,0,3,8,0,4,0,0,2] [] [] t33211 = true := by
  dsimp only [t33211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62402_ok,t62403_ok,t62404_ok,t62405_ok,t62406_ok]
  decide +kernel
def t33210 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t33210_ok : checkTreeNode 12 85 9 [1,5,7,8,3,0,0,4,0,0,2] [] [] t33210 = true := by
  decide +kernel
def t33209 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t33209_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,0,4,0,0,2] [8] [] t33209 = true := by
  decide +kernel
def t16663 : CertTree := (.branch false t33239 [(2,t33240),(3,t33241),(5,t33242),(6,t33243),(8,t33244)])
theorem t16663_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,4,0,7,2] [] [] t16663 = true := by
  dsimp only [t16663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33239_ok,t33240_ok,t33241_ok,t33242_ok,t33243_ok,t33244_ok]
  decide +kernel
def t16662 : CertTree := (.branch false t33233 [(2,t33234),(3,t33235),(5,t33236),(6,t33237),(9,t33238)])
theorem t16662_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,4,7,0,2] [] [] t16662 = true := by
  dsimp only [t16662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33233_ok,t33234_ok,t33235_ok,t33236_ok,t33237_ok,t33238_ok]
  decide +kernel
def t16661 : CertTree := (.branch false t33227 [(2,t33228),(3,t33229),(5,t33230),(8,t33231),(9,t33232)])
theorem t16661_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,7,4,0,0,2] [] [] t16661 = true := by
  dsimp only [t16661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33227_ok,t33228_ok,t33229_ok,t33230_ok,t33231_ok,t33232_ok]
  decide +kernel
def t16660 : CertTree := (.branch false t33221 [(2,t33222),(3,t33223),(6,t33224),(8,t33225),(9,t33226)])
theorem t16660_ok : checkTreeNode 12 85 8 [1,5,0,0,3,7,0,4,0,0,2] [] [] t16660 = true := by
  dsimp only [t16660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33221_ok,t33222_ok,t33223_ok,t33224_ok,t33225_ok,t33226_ok]
  decide +kernel
def t16659 : CertTree := (.branch false t33215 [(2,t33216),(5,t33217),(6,t33218),(8,t33219),(9,t33220)])
theorem t16659_ok : checkTreeNode 12 85 8 [1,5,0,7,3,0,0,4,0,0,2] [] [] t16659 = true := by
  dsimp only [t16659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33215_ok,t33216_ok,t33217_ok,t33218_ok,t33219_ok,t33220_ok]
  decide +kernel
def t16658 : CertTree := (.branch false t33209 [(3,t33210),(5,t33211),(6,t33212),(8,t33213),(9,t33214)])
theorem t16658_ok : checkTreeNode 12 85 8 [1,5,7,0,3,0,0,4,0,0,2] [] [] t16658 = true := by
  dsimp only [t16658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33209_ok,t33210_ok,t33211_ok,t33212_ok,t33213_ok,t33214_ok]
  decide +kernel
def t16657 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t16657_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,0,4,0,0,2] [7] [] t16657 = true := by
  decide +kernel
def t7727 : CertTree := (.branch false t16657 [(2,t16658),(3,t16659),(5,t16660),(6,t16661),(8,t16662),(9,t16663)])
theorem t7727_ok : checkTreeNode 12 85 7 [1,5,0,0,3,0,0,4,0,0,2] [] [] t7727 = true := by
  dsimp only [t7727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16657_ok,t16658_ok,t16659_ok,t16660_ok,t16661_ok,t16662_ok,t16663_ok]
  decide +kernel
def t2987 : CertTree := (.advance 0 2 t7727)
theorem t2987_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,0,4,0,0,2] [] [] t2987 = true := by
  dsimp only [t2987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7727_ok]
  decide +kernel
end Pure12L85
