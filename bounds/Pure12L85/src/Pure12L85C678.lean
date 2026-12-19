import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209995 : CertTree := (.conflictDup 3 5 8 11)
theorem t209995_ok : checkTreeNode 12 85 16 [3,1,10,13,9,8,12,6,15,2,5] [] [] t209995 = true := by
  decide +kernel
def t209994 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209994_ok : checkTreeNode 12 85 16 [3,1,10,13,9,8,12,6,0,2,5] [15] [] t209994 = true := by
  decide +kernel
def t207192 : CertTree := (.branch false t209994 [(8,t209995)])
theorem t207192_ok : checkTreeNode 12 85 15 [3,1,10,13,9,8,12,6,0,2,5] [] [] t207192 = true := by
  dsimp only [t207192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209994_ok,t209995_ok]
  decide +kernel
def t199322 : CertTree := (.conflictDup 0 3 8 10)
theorem t199322_ok : checkTreeNode 12 85 14 [3,1,11,0,10,9,8,6,13,2,5] [] [] t199322 = true := by
  decide +kernel
def t199321 : CertTree := (.conflictDup 3 5 5 8)
theorem t199321_ok : checkTreeNode 12 85 14 [3,1,11,13,10,9,8,6,0,2,5] [] [] t199321 = true := by
  decide +kernel
def t199320 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199320_ok : checkTreeNode 12 85 14 [3,1,11,0,10,9,8,6,0,2,5] [13] [] t199320 = true := by
  decide +kernel
def t199319 : CertTree := (.conflictDup 0 3 8 10)
theorem t199319_ok : checkTreeNode 12 85 14 [3,1,11,0,9,10,8,6,13,2,5] [] [] t199319 = true := by
  decide +kernel
def t199318 : CertTree := (.conflictDup 2 4 5 8)
theorem t199318_ok : checkTreeNode 12 85 14 [3,1,11,13,9,10,8,6,0,2,5] [] [] t199318 = true := by
  decide +kernel
def t199317 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199317_ok : checkTreeNode 12 85 14 [3,1,11,0,9,10,8,6,0,2,5] [13] [] t199317 = true := by
  decide +kernel
def t199316 : CertTree := (.conflictDup 0 3 8 10)
theorem t199316_ok : checkTreeNode 12 85 14 [3,1,11,0,9,8,10,6,13,2,5] [] [] t199316 = true := by
  decide +kernel
def t199315 : CertTree := (.conflictDup 2 4 5 8)
theorem t199315_ok : checkTreeNode 12 85 14 [3,1,11,13,9,8,10,6,0,2,5] [] [] t199315 = true := by
  decide +kernel
def t199314 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199314_ok : checkTreeNode 12 85 14 [3,1,11,0,9,8,10,6,0,2,5] [13] [] t199314 = true := by
  decide +kernel
def t199313 : CertTree := (.conflictDup 5 7 8 11)
theorem t199313_ok : checkTreeNode 12 85 14 [3,1,10,0,9,8,12,6,13,2,5] [] [] t199313 = true := by
  decide +kernel
def t199312 : CertTree := (.advance 0 3 t207192)
theorem t199312_ok : checkTreeNode 12 85 14 [3,1,10,13,9,8,12,6,0,2,5] [] [] t199312 = true := by
  dsimp only [t199312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207192_ok]
  decide +kernel
def t199311 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199311_ok : checkTreeNode 12 85 14 [3,1,10,0,9,8,12,6,0,2,5] [13] [] t199311 = true := by
  decide +kernel
def t199310 : CertTree := (.conflictDup 0 4 7 11)
theorem t199310_ok : checkTreeNode 12 85 14 [3,1,10,12,9,8,0,6,13,2,5] [] [] t199310 = true := by
  decide +kernel
def t199309 : CertTree := (.conflictDup 3 5 5 7)
theorem t199309_ok : checkTreeNode 12 85 14 [3,1,10,12,9,8,13,6,0,2,5] [] [] t199309 = true := by
  decide +kernel
def t199308 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t199308_ok : checkTreeNode 12 85 14 [3,1,10,12,9,8,0,6,0,2,5] [13] [] t199308 = true := by
  decide +kernel
def t199307 : CertTree := (.conflictDup 0 3 8 10)
theorem t199307_ok : checkTreeNode 12 85 14 [3,1,11,0,8,9,10,6,13,2,5] [] [] t199307 = true := by
  decide +kernel
def t199306 : CertTree := (.conflictDup 1 4 5 8)
theorem t199306_ok : checkTreeNode 12 85 14 [3,1,11,13,8,9,10,6,0,2,5] [] [] t199306 = true := by
  decide +kernel
def t199305 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199305_ok : checkTreeNode 12 85 14 [3,1,11,0,8,9,10,6,0,2,5] [13] [] t199305 = true := by
  decide +kernel
def t199304 : CertTree := (.conflictDup 5 7 7 10)
theorem t199304_ok : checkTreeNode 12 85 14 [3,1,10,0,8,9,12,6,13,2,5] [] [] t199304 = true := by
  decide +kernel
def t199303 : CertTree := (.conflictDup 0 4 5 8)
theorem t199303_ok : checkTreeNode 12 85 14 [3,1,10,13,8,9,12,6,0,2,5] [] [] t199303 = true := by
  decide +kernel
def t199302 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199302_ok : checkTreeNode 12 85 14 [3,1,10,0,8,9,12,6,0,2,5] [13] [] t199302 = true := by
  decide +kernel
def t199301 : CertTree := (.conflictDup 3 5 8 11)
theorem t199301_ok : checkTreeNode 12 85 14 [3,1,10,12,8,9,0,6,13,2,5] [] [] t199301 = true := by
  decide +kernel
def t199300 : CertTree := (.conflictDup 2 4 5 7)
theorem t199300_ok : checkTreeNode 12 85 14 [3,1,10,12,8,9,13,6,0,2,5] [] [] t199300 = true := by
  decide +kernel
def t199299 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t199299_ok : checkTreeNode 12 85 14 [3,1,10,12,8,9,0,6,0,2,5] [13] [] t199299 = true := by
  decide +kernel
def t181732 : CertTree := (.conflictDup 4 6 8 11)
theorem t181732_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,8,6,12,2,5] [] [] t181732 = true := by
  decide +kernel
def t181731 : CertTree := (.conflictDup 2 4 5 8)
theorem t181731_ok : checkTreeNode 12 85 13 [3,1,12,11,10,9,8,6,0,2,5] [] [] t181731 = true := by
  decide +kernel
def t181730 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181730_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,8,6,0,2,5] [12] [] t181730 = true := by
  decide +kernel
def t181729 : CertTree := (.branch false t199320 [(3,t199321),(8,t199322)])
theorem t181729_ok : checkTreeNode 12 85 13 [3,1,11,0,10,9,8,6,0,2,5] [] [] t181729 = true := by
  dsimp only [t181729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199320_ok,t199321_ok,t199322_ok]
  decide +kernel
def t181728 : CertTree := (.conflictDup 6 8 8 10)
theorem t181728_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,8,6,12,2,5] [] [] t181728 = true := by
  decide +kernel
def t181727 : CertTree := (.conflictDup 1 4 5 8)
theorem t181727_ok : checkTreeNode 12 85 13 [3,1,12,10,11,9,8,6,0,2,5] [] [] t181727 = true := by
  decide +kernel
def t181726 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181726_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,8,6,0,2,5] [12] [] t181726 = true := by
  decide +kernel
def t181725 : CertTree := (.conflictDup 4 6 8 11)
theorem t181725_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,8,6,12,2,5] [] [] t181725 = true := by
  decide +kernel
def t181724 : CertTree := (.conflictDup 1 4 5 8)
theorem t181724_ok : checkTreeNode 12 85 13 [3,1,12,11,9,10,8,6,0,2,5] [] [] t181724 = true := by
  decide +kernel
def t181723 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181723_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,8,6,0,2,5] [12] [] t181723 = true := by
  decide +kernel
def t181722 : CertTree := (.branch false t199317 [(3,t199318),(8,t199319)])
theorem t181722_ok : checkTreeNode 12 85 13 [3,1,11,0,9,10,8,6,0,2,5] [] [] t181722 = true := by
  dsimp only [t181722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199317_ok,t199318_ok,t199319_ok]
  decide +kernel
def t181721 : CertTree := (.conflictDup 6 8 8 10)
theorem t181721_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,8,6,12,2,5] [] [] t181721 = true := by
  decide +kernel
def t181720 : CertTree := (.conflictDup 2 4 4 6)
theorem t181720_ok : checkTreeNode 12 85 13 [3,1,12,9,11,10,8,6,0,2,5] [] [] t181720 = true := by
  decide +kernel
def t181719 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181719_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,8,6,0,2,5] [12] [] t181719 = true := by
  decide +kernel
def t181718 : CertTree := (.conflictDup 4 6 7 9)
theorem t181718_ok : checkTreeNode 12 85 13 [3,1,0,11,10,8,9,6,12,2,5] [] [] t181718 = true := by
  decide +kernel
def t181717 : CertTree := (.conflictDup 2 4 5 8)
theorem t181717_ok : checkTreeNode 12 85 13 [3,1,12,11,10,8,9,6,0,2,5] [] [] t181717 = true := by
  decide +kernel
def t181716 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181716_ok : checkTreeNode 12 85 13 [3,1,0,11,10,8,9,6,0,2,5] [12] [] t181716 = true := by
  decide +kernel
def t181715 : CertTree := (.conflictDup 4 6 8 11)
theorem t181715_ok : checkTreeNode 12 85 13 [3,1,0,10,11,8,9,6,12,2,5] [] [] t181715 = true := by
  decide +kernel
def t181714 : CertTree := (.conflictDup 1 4 5 8)
theorem t181714_ok : checkTreeNode 12 85 13 [3,1,12,10,11,8,9,6,0,2,5] [] [] t181714 = true := by
  decide +kernel
def t181713 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181713_ok : checkTreeNode 12 85 13 [3,1,0,10,11,8,9,6,0,2,5] [12] [] t181713 = true := by
  decide +kernel
def t181712 : CertTree := (.conflictDup 3 5 7 10)
theorem t181712_ok : checkTreeNode 12 85 13 [3,1,0,11,9,8,10,6,12,2,5] [] [] t181712 = true := by
  decide +kernel
def t181711 : CertTree := (.conflictDup 0 3 6 8)
theorem t181711_ok : checkTreeNode 12 85 13 [3,1,12,11,9,8,10,6,0,2,5] [] [] t181711 = true := by
  decide +kernel
def t181710 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181710_ok : checkTreeNode 12 85 13 [3,1,0,11,9,8,10,6,0,2,5] [12] [] t181710 = true := by
  decide +kernel
def t181709 : CertTree := (.branch false t199314 [(3,t199315),(8,t199316)])
theorem t181709_ok : checkTreeNode 12 85 13 [3,1,11,0,9,8,10,6,0,2,5] [] [] t181709 = true := by
  dsimp only [t181709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199314_ok,t199315_ok,t199316_ok]
  decide +kernel
def t181708 : CertTree := (.conflictDup 0 3 8 10)
theorem t181708_ok : checkTreeNode 12 85 13 [3,1,10,0,9,8,0,6,12,2,5] [] [] t181708 = true := by
  decide +kernel
def t181707 : CertTree := (.branch false t199311 [(3,t199312),(8,t199313)])
theorem t181707_ok : checkTreeNode 12 85 13 [3,1,10,0,9,8,12,6,0,2,5] [] [] t181707 = true := by
  dsimp only [t181707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199311_ok,t199312_ok,t199313_ok]
  decide +kernel
def t181706 : CertTree := (.branch false t199308 [(6,t199309),(8,t199310)])
theorem t181706_ok : checkTreeNode 12 85 13 [3,1,10,12,9,8,0,6,0,2,5] [] [] t181706 = true := by
  dsimp only [t181706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199308_ok,t199309_ok,t199310_ok]
  decide +kernel
def t181705 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t181705_ok : checkTreeNode 12 85 13 [3,1,10,0,9,8,0,6,0,2,5] [12] [] t181705 = true := by
  decide +kernel
def t181704 : CertTree := (.conflictDup 4 6 8 11)
theorem t181704_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,10,6,12,2,5] [] [] t181704 = true := by
  decide +kernel
def t181703 : CertTree := (.conflictDup 0 3 6 8)
theorem t181703_ok : checkTreeNode 12 85 13 [3,1,12,9,11,8,10,6,0,2,5] [] [] t181703 = true := by
  decide +kernel
def t181702 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181702_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,10,6,0,2,5] [12] [] t181702 = true := by
  decide +kernel
def t181701 : CertTree := (.conflictDup 4 6 8 11)
theorem t181701_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,9,6,12,2,5] [] [] t181701 = true := by
  decide +kernel
def t181700 : CertTree := (.conflictDup 0 4 5 8)
theorem t181700_ok : checkTreeNode 12 85 13 [3,1,12,10,8,11,9,6,0,2,5] [] [] t181700 = true := by
  decide +kernel
def t181699 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181699_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,9,6,0,2,5] [12] [] t181699 = true := by
  decide +kernel
def t181698 : CertTree := (.branch false t199305 [(3,t199306),(8,t199307)])
theorem t181698_ok : checkTreeNode 12 85 13 [3,1,11,0,8,9,10,6,0,2,5] [] [] t181698 = true := by
  dsimp only [t181698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199305_ok,t199306_ok,t199307_ok]
  decide +kernel
def t181697 : CertTree := (.conflictDup 0 3 8 10)
theorem t181697_ok : checkTreeNode 12 85 13 [3,1,10,0,8,9,0,6,12,2,5] [] [] t181697 = true := by
  decide +kernel
def t181696 : CertTree := (.branch false t199302 [(3,t199303),(8,t199304)])
theorem t181696_ok : checkTreeNode 12 85 13 [3,1,10,0,8,9,12,6,0,2,5] [] [] t181696 = true := by
  dsimp only [t181696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199302_ok,t199303_ok,t199304_ok]
  decide +kernel
def t181695 : CertTree := (.branch false t199299 [(6,t199300),(8,t199301)])
theorem t181695_ok : checkTreeNode 12 85 13 [3,1,10,12,8,9,0,6,0,2,5] [] [] t181695 = true := by
  dsimp only [t181695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199299_ok,t199300_ok,t199301_ok]
  decide +kernel
def t181694 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t181694_ok : checkTreeNode 12 85 13 [3,1,10,0,8,9,0,6,0,2,5] [12] [] t181694 = true := by
  decide +kernel
def t181693 : CertTree := (.conflictDup 4 6 8 11)
theorem t181693_ok : checkTreeNode 12 85 13 [3,1,0,9,8,11,10,6,12,2,5] [] [] t181693 = true := by
  decide +kernel
def t181692 : CertTree := (.conflictDup 0 3 6 8)
theorem t181692_ok : checkTreeNode 12 85 13 [3,1,12,9,8,11,10,6,0,2,5] [] [] t181692 = true := by
  decide +kernel
def t181691 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181691_ok : checkTreeNode 12 85 13 [3,1,0,9,8,11,10,6,0,2,5] [12] [] t181691 = true := by
  decide +kernel
def t181690 : CertTree := (.conflictDup 5 7 7 10)
theorem t181690_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,9,6,12,2,5] [] [] t181690 = true := by
  decide +kernel
def t181689 : CertTree := (.conflictDup 2 4 5 7)
theorem t181689_ok : checkTreeNode 12 85 13 [3,1,12,8,10,11,9,6,0,2,5] [] [] t181689 = true := by
  decide +kernel
def t181688 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181688_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,9,6,0,2,5] [12] [] t181688 = true := by
  decide +kernel
def t181687 : CertTree := (.conflictDup 4 6 8 11)
theorem t181687_ok : checkTreeNode 12 85 13 [3,1,0,8,10,9,11,6,12,2,5] [] [] t181687 = true := by
  decide +kernel
def t181686 : CertTree := (.conflictDup 2 4 5 7)
theorem t181686_ok : checkTreeNode 12 85 13 [3,1,12,8,10,9,11,6,0,2,5] [] [] t181686 = true := by
  decide +kernel
def t181685 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181685_ok : checkTreeNode 12 85 13 [3,1,0,8,10,9,11,6,0,2,5] [12] [] t181685 = true := by
  decide +kernel
def t181684 : CertTree := (.conflictDup 4 6 7 10)
theorem t181684_ok : checkTreeNode 12 85 13 [3,1,0,8,9,11,10,6,12,2,5] [] [] t181684 = true := by
  decide +kernel
def t181683 : CertTree := (.conflictDup 0 3 6 8)
theorem t181683_ok : checkTreeNode 12 85 13 [3,1,12,8,9,11,10,6,0,2,5] [] [] t181683 = true := by
  decide +kernel
def t181682 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181682_ok : checkTreeNode 12 85 13 [3,1,0,8,9,11,10,6,0,2,5] [12] [] t181682 = true := by
  decide +kernel
def t151128 : CertTree := (.conflictDup 4 6 7 10)
theorem t151128_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,8,6,11,2,5] [] [] t151128 = true := by
  decide +kernel
def t151127 : CertTree := (.branch false t181730 [(2,t181731),(8,t181732)])
theorem t151127_ok : checkTreeNode 12 85 12 [3,1,0,11,10,9,8,6,0,2,5] [] [] t151127 = true := by
  dsimp only [t151127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181730_ok,t181731_ok,t181732_ok]
  decide +kernel
def t151126 : CertTree := (.advance 1 3 t181729)
theorem t151126_ok : checkTreeNode 12 85 12 [3,1,11,0,10,9,8,6,0,2,5] [] [] t151126 = true := by
  dsimp only [t151126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181729_ok]
  decide +kernel
def t151125 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151125_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,8,6,0,2,5] [11] [] t151125 = true := by
  decide +kernel
def t151124 : CertTree := (.conflictDup 5 7 7 9)
theorem t151124_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,8,6,11,2,5] [] [] t151124 = true := by
  decide +kernel
def t151123 : CertTree := (.branch false t181726 [(2,t181727),(8,t181728)])
theorem t151123_ok : checkTreeNode 12 85 12 [3,1,0,10,11,9,8,6,0,2,5] [] [] t151123 = true := by
  dsimp only [t151123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181726_ok,t181727_ok,t181728_ok]
  decide +kernel
def t151122 : CertTree := (.dual 5 [(1,p 0x1729281a2948),(2,p 0x294a)] [])
theorem t151122_ok : checkTreeNode 12 85 12 [3,1,11,10,0,9,8,6,0,2,5] [] [] t151122 = true := by
  decide +kernel
def t151121 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151121_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,8,6,0,2,5] [11] [] t151121 = true := by
  decide +kernel
def t151120 : CertTree := (.conflictDup 5 7 8 11)
theorem t151120_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,8,6,11,2,5] [] [] t151120 = true := by
  decide +kernel
def t151119 : CertTree := (.branch false t181723 [(2,t181724),(8,t181725)])
theorem t151119_ok : checkTreeNode 12 85 12 [3,1,0,11,9,10,8,6,0,2,5] [] [] t151119 = true := by
  dsimp only [t151119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181723_ok,t181724_ok,t181725_ok]
  decide +kernel
def t151118 : CertTree := (.advance 1 3 t181722)
theorem t151118_ok : checkTreeNode 12 85 12 [3,1,11,0,9,10,8,6,0,2,5] [] [] t151118 = true := by
  dsimp only [t151118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181722_ok]
  decide +kernel
def t151117 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151117_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,8,6,0,2,5] [11] [] t151117 = true := by
  decide +kernel
def t151116 : CertTree := (.conflictDup 3 5 7 10)
theorem t151116_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,8,6,11,2,5] [] [] t151116 = true := by
  decide +kernel
def t151115 : CertTree := (.conflictDup 3 5 5 7)
theorem t151115_ok : checkTreeNode 12 85 12 [3,1,0,10,9,11,8,6,0,2,5] [] [] t151115 = true := by
  decide +kernel
def t151114 : CertTree := (.dual 10000 [(1250,p 0x5cb4a0524e4483143188),(1250,p 0x318c)] [])
theorem t151114_ok : checkTreeNode 12 85 12 [3,1,11,10,9,0,8,6,0,2,5] [] [] t151114 = true := by
  decide +kernel
def t151113 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151113_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,8,6,0,2,5] [11] [] t151113 = true := by
  decide +kernel
def t151112 : CertTree := (.conflictDup 5 7 8 11)
theorem t151112_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,8,6,11,2,5] [] [] t151112 = true := by
  decide +kernel
def t151111 : CertTree := (.branch false t181719 [(2,t181720),(8,t181721)])
theorem t151111_ok : checkTreeNode 12 85 12 [3,1,0,9,11,10,8,6,0,2,5] [] [] t151111 = true := by
  dsimp only [t151111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181719_ok,t181720_ok,t181721_ok]
  decide +kernel
def t151110 : CertTree := (.conflictDup 0 4 5 8)
theorem t151110_ok : checkTreeNode 12 85 12 [3,1,11,9,0,10,8,6,0,2,5] [] [] t151110 = true := by
  decide +kernel
def t151109 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151109_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,8,6,0,2,5] [11] [] t151109 = true := by
  decide +kernel
def t151108 : CertTree := (.conflictDup 3 5 7 10)
theorem t151108_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,8,6,11,2,5] [] [] t151108 = true := by
  decide +kernel
def t151107 : CertTree := (.conflictDup 3 5 5 7)
theorem t151107_ok : checkTreeNode 12 85 12 [3,1,0,9,10,11,8,6,0,2,5] [] [] t151107 = true := by
  decide +kernel
def t151106 : CertTree := (.dual 10000 [(1250,p 0x5cb4a0524e4483143188),(1250,p 0x318c)] [])
theorem t151106_ok : checkTreeNode 12 85 12 [3,1,11,9,10,0,8,6,0,2,5] [] [] t151106 = true := by
  decide +kernel
def t151105 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151105_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,8,6,0,2,5] [11] [] t151105 = true := by
  decide +kernel
def t151104 : CertTree := (.conflictDup 4 6 8 11)
theorem t151104_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,9,6,11,2,5] [] [] t151104 = true := by
  decide +kernel
def t151103 : CertTree := (.branch false t181716 [(2,t181717),(8,t181718)])
theorem t151103_ok : checkTreeNode 12 85 12 [3,1,0,11,10,8,9,6,0,2,5] [] [] t151103 = true := by
  dsimp only [t151103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181716_ok,t181717_ok,t181718_ok]
  decide +kernel
def t151102 : CertTree := (.conflictDup 0 3 6 8)
theorem t151102_ok : checkTreeNode 12 85 12 [3,1,11,0,10,8,9,6,0,2,5] [] [] t151102 = true := by
  decide +kernel
def t151101 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151101_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,9,6,0,2,5] [11] [] t151101 = true := by
  decide +kernel
def t151100 : CertTree := (.conflictDup 5 7 7 9)
theorem t151100_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,9,6,11,2,5] [] [] t151100 = true := by
  decide +kernel
def t151099 : CertTree := (.branch false t181713 [(2,t181714),(8,t181715)])
theorem t151099_ok : checkTreeNode 12 85 12 [3,1,0,10,11,8,9,6,0,2,5] [] [] t151099 = true := by
  dsimp only [t151099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181713_ok,t181714_ok,t181715_ok]
  decide +kernel
def t151098 : CertTree := (.conflictDup 0 3 6 8)
theorem t151098_ok : checkTreeNode 12 85 12 [3,1,11,10,0,8,9,6,0,2,5] [] [] t151098 = true := by
  decide +kernel
def t151097 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151097_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,9,6,0,2,5] [11] [] t151097 = true := by
  decide +kernel
def t151096 : CertTree := (.conflictDup 5 7 8 11)
theorem t151096_ok : checkTreeNode 12 85 12 [3,1,0,0,9,8,10,6,11,2,5] [] [] t151096 = true := by
  decide +kernel
def t151095 : CertTree := (.branch false t181710 [(2,t181711),(8,t181712)])
theorem t151095_ok : checkTreeNode 12 85 12 [3,1,0,11,9,8,10,6,0,2,5] [] [] t151095 = true := by
  dsimp only [t151095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181710_ok,t181711_ok,t181712_ok]
  decide +kernel
def t151094 : CertTree := (.advance 1 3 t181709)
theorem t151094_ok : checkTreeNode 12 85 12 [3,1,11,0,9,8,10,6,0,2,5] [] [] t151094 = true := by
  dsimp only [t151094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181709_ok]
  decide +kernel
def t151093 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151093_ok : checkTreeNode 12 85 12 [3,1,0,0,9,8,10,6,0,2,5] [11] [] t151093 = true := by
  decide +kernel
def t151092 : CertTree := (.conflictDup 3 5 7 10)
theorem t151092_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,0,6,11,2,5] [] [] t151092 = true := by
  decide +kernel
def t151091 : CertTree := (.conflictDup 4 6 6 8)
theorem t151091_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,11,6,0,2,5] [] [] t151091 = true := by
  decide +kernel
def t151090 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t151090_ok : checkTreeNode 12 85 12 [3,1,11,10,9,8,0,6,0,2,5] [] [] t151090 = true := by
  decide +kernel
def t151089 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151089_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,0,6,0,2,5] [11] [] t151089 = true := by
  decide +kernel
def t151088 : CertTree := (.branch false t181705 [(3,t181706),(6,t181707),(8,t181708)])
theorem t151088_ok : checkTreeNode 12 85 12 [3,1,10,0,9,8,0,6,0,2,5] [] [] t151088 = true := by
  dsimp only [t151088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181705_ok,t181706_ok,t181707_ok,t181708_ok]
  decide +kernel
def t151087 : CertTree := (.conflictDup 5 7 8 11)
theorem t151087_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,10,6,11,2,5] [] [] t151087 = true := by
  decide +kernel
def t151086 : CertTree := (.branch false t181702 [(2,t181703),(8,t181704)])
theorem t151086_ok : checkTreeNode 12 85 12 [3,1,0,9,11,8,10,6,0,2,5] [] [] t151086 = true := by
  dsimp only [t151086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181702_ok,t181703_ok,t181704_ok]
  decide +kernel
def t151085 : CertTree := (.conflictDup 0 4 5 8)
theorem t151085_ok : checkTreeNode 12 85 12 [3,1,11,9,0,8,10,6,0,2,5] [] [] t151085 = true := by
  decide +kernel
def t151084 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151084_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,10,6,0,2,5] [11] [] t151084 = true := by
  decide +kernel
def t151083 : CertTree := (.conflictDup 4 6 8 11)
theorem t151083_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,0,6,11,2,5] [] [] t151083 = true := by
  decide +kernel
def t151082 : CertTree := (.conflictDup 3 5 5 7)
theorem t151082_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,11,6,0,2,5] [] [] t151082 = true := by
  decide +kernel
def t151081 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t151081_ok : checkTreeNode 12 85 12 [3,1,11,9,10,8,0,6,0,2,5] [] [] t151081 = true := by
  decide +kernel
def t151080 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151080_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,0,6,0,2,5] [11] [] t151080 = true := by
  decide +kernel
def t151079 : CertTree := (.conflictDup 4 6 8 11)
theorem t151079_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,9,6,11,2,5] [] [] t151079 = true := by
  decide +kernel
def t151078 : CertTree := (.conflictDup 3 5 5 7)
theorem t151078_ok : checkTreeNode 12 85 12 [3,1,0,11,8,10,9,6,0,2,5] [] [] t151078 = true := by
  decide +kernel
def t151077 : CertTree := (.conflictDup 0 3 6 8)
theorem t151077_ok : checkTreeNode 12 85 12 [3,1,11,0,8,10,9,6,0,2,5] [] [] t151077 = true := by
  decide +kernel
def t151076 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151076_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,9,6,0,2,5] [11] [] t151076 = true := by
  decide +kernel
def t151075 : CertTree := (.conflictDup 3 5 8 11)
theorem t151075_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,9,6,11,2,5] [] [] t151075 = true := by
  decide +kernel
def t151074 : CertTree := (.branch false t181699 [(2,t181700),(8,t181701)])
theorem t151074_ok : checkTreeNode 12 85 12 [3,1,0,10,8,11,9,6,0,2,5] [] [] t151074 = true := by
  dsimp only [t151074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181699_ok,t181700_ok,t181701_ok]
  decide +kernel
def t151073 : CertTree := (.conflictDup 0 3 6 8)
theorem t151073_ok : checkTreeNode 12 85 12 [3,1,11,10,8,0,9,6,0,2,5] [] [] t151073 = true := by
  decide +kernel
def t151072 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151072_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,9,6,0,2,5] [11] [] t151072 = true := by
  decide +kernel
def t151071 : CertTree := (.conflictDup 5 7 7 10)
theorem t151071_ok : checkTreeNode 12 85 12 [3,1,0,0,8,9,10,6,11,2,5] [] [] t151071 = true := by
  decide +kernel
def t151070 : CertTree := (.conflictDup 3 5 5 7)
theorem t151070_ok : checkTreeNode 12 85 12 [3,1,0,11,8,9,10,6,0,2,5] [] [] t151070 = true := by
  decide +kernel
def t151069 : CertTree := (.advance 1 3 t181698)
theorem t151069_ok : checkTreeNode 12 85 12 [3,1,11,0,8,9,10,6,0,2,5] [] [] t151069 = true := by
  dsimp only [t151069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181698_ok]
  decide +kernel
def t151068 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151068_ok : checkTreeNode 12 85 12 [3,1,0,0,8,9,10,6,0,2,5] [11] [] t151068 = true := by
  decide +kernel
def t151067 : CertTree := (.conflictDup 3 5 8 11)
theorem t151067_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,0,6,11,2,5] [] [] t151067 = true := by
  decide +kernel
def t151066 : CertTree := (.conflictDup 4 6 6 8)
theorem t151066_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,11,6,0,2,5] [] [] t151066 = true := by
  decide +kernel
def t151065 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t151065_ok : checkTreeNode 12 85 12 [3,1,11,10,8,9,0,6,0,2,5] [] [] t151065 = true := by
  decide +kernel
def t151064 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151064_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,0,6,0,2,5] [11] [] t151064 = true := by
  decide +kernel
def t151063 : CertTree := (.branch false t181694 [(3,t181695),(6,t181696),(8,t181697)])
theorem t151063_ok : checkTreeNode 12 85 12 [3,1,10,0,8,9,0,6,0,2,5] [] [] t151063 = true := by
  dsimp only [t151063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181694_ok,t181695_ok,t181696_ok,t181697_ok]
  decide +kernel
def t151062 : CertTree := (.conflictDup 3 5 7 9)
theorem t151062_ok : checkTreeNode 12 85 12 [3,1,0,9,8,0,10,6,11,2,5] [] [] t151062 = true := by
  decide +kernel
def t151061 : CertTree := (.branch false t181691 [(2,t181692),(8,t181693)])
theorem t151061_ok : checkTreeNode 12 85 12 [3,1,0,9,8,11,10,6,0,2,5] [] [] t151061 = true := by
  dsimp only [t151061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181691_ok,t181692_ok,t181693_ok]
  decide +kernel
def t151060 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t151060_ok : checkTreeNode 12 85 12 [3,1,11,9,8,0,10,6,0,2,5] [] [] t151060 = true := by
  decide +kernel
def t151059 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151059_ok : checkTreeNode 12 85 12 [3,1,0,9,8,0,10,6,0,2,5] [11] [] t151059 = true := by
  decide +kernel
def t151058 : CertTree := (.conflictDup 4 6 8 11)
theorem t151058_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,0,6,11,2,5] [] [] t151058 = true := by
  decide +kernel
def t151057 : CertTree := (.conflictDup 3 5 6 8)
theorem t151057_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,11,6,0,2,5] [] [] t151057 = true := by
  decide +kernel
def t151056 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t151056_ok : checkTreeNode 12 85 12 [3,1,11,9,8,10,0,6,0,2,5] [] [] t151056 = true := by
  decide +kernel
def t151055 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151055_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,0,6,0,2,5] [11] [] t151055 = true := by
  decide +kernel
def t151054 : CertTree := (.conflictDup 5 7 7 10)
theorem t151054_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,9,6,11,2,5] [] [] t151054 = true := by
  decide +kernel
def t151053 : CertTree := (.conflictDup 3 5 5 7)
theorem t151053_ok : checkTreeNode 12 85 12 [3,1,0,8,11,10,9,6,0,2,5] [] [] t151053 = true := by
  decide +kernel
def t151052 : CertTree := (.conflictDup 0 3 6 8)
theorem t151052_ok : checkTreeNode 12 85 12 [3,1,11,8,0,10,9,6,0,2,5] [] [] t151052 = true := by
  decide +kernel
def t151051 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151051_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,9,6,0,2,5] [11] [] t151051 = true := by
  decide +kernel
def t151050 : CertTree := (.conflictDup 3 5 8 11)
theorem t151050_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,9,6,11,2,5] [] [] t151050 = true := by
  decide +kernel
def t151049 : CertTree := (.branch false t181688 [(2,t181689),(8,t181690)])
theorem t151049_ok : checkTreeNode 12 85 12 [3,1,0,8,10,11,9,6,0,2,5] [] [] t151049 = true := by
  dsimp only [t151049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181688_ok,t181689_ok,t181690_ok]
  decide +kernel
def t151048 : CertTree := (.conflictDup 0 3 6 8)
theorem t151048_ok : checkTreeNode 12 85 12 [3,1,11,8,10,0,9,6,0,2,5] [] [] t151048 = true := by
  decide +kernel
def t151047 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151047_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,9,6,0,2,5] [11] [] t151047 = true := by
  decide +kernel
def t151046 : CertTree := (.conflictDup 5 7 7 10)
theorem t151046_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,10,6,11,2,5] [] [] t151046 = true := by
  decide +kernel
def t151045 : CertTree := (.conflictDup 3 5 5 7)
theorem t151045_ok : checkTreeNode 12 85 12 [3,1,0,8,11,9,10,6,0,2,5] [] [] t151045 = true := by
  decide +kernel
def t151044 : CertTree := (.conflictDup 2 4 5 7)
theorem t151044_ok : checkTreeNode 12 85 12 [3,1,11,8,0,9,10,6,0,2,5] [] [] t151044 = true := by
  decide +kernel
def t151043 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151043_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,10,6,0,2,5] [11] [] t151043 = true := by
  decide +kernel
def t151042 : CertTree := (.conflictDup 3 5 8 11)
theorem t151042_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,0,6,11,2,5] [] [] t151042 = true := by
  decide +kernel
def t151041 : CertTree := (.branch false t181685 [(2,t181686),(8,t181687)])
theorem t151041_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,11,6,0,2,5] [] [] t151041 = true := by
  dsimp only [t151041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181685_ok,t181686_ok,t181687_ok]
  decide +kernel
def t151040 : CertTree := (.conflictDup 2 4 4 6)
theorem t151040_ok : checkTreeNode 12 85 12 [3,1,11,8,10,9,0,6,0,2,5] [] [] t151040 = true := by
  decide +kernel
def t151039 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151039_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,0,6,0,2,5] [11] [] t151039 = true := by
  decide +kernel
def t151038 : CertTree := (.conflictDup 3 5 7 9)
theorem t151038_ok : checkTreeNode 12 85 12 [3,1,0,8,9,0,10,6,11,2,5] [] [] t151038 = true := by
  decide +kernel
def t151037 : CertTree := (.branch false t181682 [(2,t181683),(8,t181684)])
theorem t151037_ok : checkTreeNode 12 85 12 [3,1,0,8,9,11,10,6,0,2,5] [] [] t151037 = true := by
  dsimp only [t151037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181682_ok,t181683_ok,t181684_ok]
  decide +kernel
def t151036 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t151036_ok : checkTreeNode 12 85 12 [3,1,11,8,9,0,10,6,0,2,5] [] [] t151036 = true := by
  decide +kernel
def t151035 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151035_ok : checkTreeNode 12 85 12 [3,1,0,8,9,0,10,6,0,2,5] [11] [] t151035 = true := by
  decide +kernel
def t151034 : CertTree := (.conflictDup 4 6 7 10)
theorem t151034_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,0,6,11,2,5] [] [] t151034 = true := by
  decide +kernel
def t151033 : CertTree := (.conflictDup 3 5 6 8)
theorem t151033_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,11,6,0,2,5] [] [] t151033 = true := by
  decide +kernel
def t151032 : CertTree := (.conflictDup 2 4 4 6)
theorem t151032_ok : checkTreeNode 12 85 12 [3,1,11,8,9,10,0,6,0,2,5] [] [] t151032 = true := by
  decide +kernel
def t151031 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151031_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,0,6,0,2,5] [11] [] t151031 = true := by
  decide +kernel
def t111433 : CertTree := (.conflictDup 5 7 8 11)
theorem t111433_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,8,6,10,2,5] [] [] t111433 = true := by
  decide +kernel
def t111432 : CertTree := (.branch false t151125 [(2,t151126),(3,t151127),(8,t151128)])
theorem t111432_ok : checkTreeNode 12 85 11 [3,1,0,0,10,9,8,6,0,2,5] [] [] t111432 = true := by
  dsimp only [t111432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151125_ok,t151126_ok,t151127_ok,t151128_ok]
  decide +kernel
def t111431 : CertTree := (.branch false t151121 [(2,t151122),(4,t151123),(8,t151124)])
theorem t111431_ok : checkTreeNode 12 85 11 [3,1,0,10,0,9,8,6,0,2,5] [] [] t111431 = true := by
  dsimp only [t111431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151121_ok,t151122_ok,t151123_ok,t151124_ok]
  decide +kernel
def t111430 : CertTree := (.conflictDup 0 3 6 8)
theorem t111430_ok : checkTreeNode 12 85 11 [3,1,10,0,0,9,8,6,0,2,5] [] [] t111430 = true := by
  decide +kernel
def t111429 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111429_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,8,6,0,2,5] [10] [] t111429 = true := by
  decide +kernel
def t111428 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111428_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,8,6,10,2,5] [] [] t111428 = true := by
  decide +kernel
def t111427 : CertTree := (.branch false t151117 [(2,t151118),(3,t151119),(8,t151120)])
theorem t111427_ok : checkTreeNode 12 85 11 [3,1,0,0,9,10,8,6,0,2,5] [] [] t111427 = true := by
  dsimp only [t111427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151117_ok,t151118_ok,t151119_ok,t151120_ok]
  decide +kernel
def t111426 : CertTree := (.branch false t151113 [(2,t151114),(5,t151115),(8,t151116)])
theorem t111426_ok : checkTreeNode 12 85 11 [3,1,0,10,9,0,8,6,0,2,5] [] [] t111426 = true := by
  dsimp only [t111426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151113_ok,t151114_ok,t151115_ok,t151116_ok]
  decide +kernel
def t111425 : CertTree := (.conflictDup 0 3 6 8)
theorem t111425_ok : checkTreeNode 12 85 11 [3,1,10,0,9,0,8,6,0,2,5] [] [] t111425 = true := by
  decide +kernel
def t111424 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111424_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,8,6,0,2,5] [10] [] t111424 = true := by
  decide +kernel
def t111423 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111423_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,8,6,10,2,5] [] [] t111423 = true := by
  decide +kernel
def t111422 : CertTree := (.branch false t151109 [(2,t151110),(4,t151111),(8,t151112)])
theorem t111422_ok : checkTreeNode 12 85 11 [3,1,0,9,0,10,8,6,0,2,5] [] [] t111422 = true := by
  dsimp only [t111422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151109_ok,t151110_ok,t151111_ok,t151112_ok]
  decide +kernel
def t111421 : CertTree := (.branch false t151105 [(2,t151106),(5,t151107),(8,t151108)])
theorem t111421_ok : checkTreeNode 12 85 11 [3,1,0,9,10,0,8,6,0,2,5] [] [] t111421 = true := by
  dsimp only [t111421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151105_ok,t151106_ok,t151107_ok,t151108_ok]
  decide +kernel
def t111420 : CertTree := (.conflictDup 0 3 6 8)
theorem t111420_ok : checkTreeNode 12 85 11 [3,1,10,9,0,0,8,6,0,2,5] [] [] t111420 = true := by
  decide +kernel
def t111419 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111419_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,8,6,0,2,5] [10] [] t111419 = true := by
  decide +kernel
def t111418 : CertTree := (.conflictDup 5 7 8 11)
theorem t111418_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,9,6,10,2,5] [] [] t111418 = true := by
  decide +kernel
def t111417 : CertTree := (.branch false t151101 [(2,t151102),(3,t151103),(8,t151104)])
theorem t111417_ok : checkTreeNode 12 85 11 [3,1,0,0,10,8,9,6,0,2,5] [] [] t111417 = true := by
  dsimp only [t111417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151101_ok,t151102_ok,t151103_ok,t151104_ok]
  decide +kernel
def t111416 : CertTree := (.branch false t151097 [(2,t151098),(4,t151099),(8,t151100)])
theorem t111416_ok : checkTreeNode 12 85 11 [3,1,0,10,0,8,9,6,0,2,5] [] [] t111416 = true := by
  dsimp only [t111416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151097_ok,t151098_ok,t151099_ok,t151100_ok]
  decide +kernel
def t111415 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t111415_ok : checkTreeNode 12 85 11 [3,1,10,0,0,8,9,6,0,2,5] [] [] t111415 = true := by
  decide +kernel
def t111414 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111414_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,9,6,0,2,5] [10] [] t111414 = true := by
  decide +kernel
def t111413 : CertTree := (.conflictDup 4 6 8 11)
theorem t111413_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,0,6,10,2,5] [] [] t111413 = true := by
  decide +kernel
def t111412 : CertTree := (.branch false t151093 [(2,t151094),(3,t151095),(8,t151096)])
theorem t111412_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,10,6,0,2,5] [] [] t111412 = true := by
  dsimp only [t111412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151093_ok,t151094_ok,t151095_ok,t151096_ok]
  decide +kernel
def t111411 : CertTree := (.branch false t151089 [(2,t151090),(6,t151091),(8,t151092)])
theorem t111411_ok : checkTreeNode 12 85 11 [3,1,0,10,9,8,0,6,0,2,5] [] [] t111411 = true := by
  dsimp only [t111411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151089_ok,t151090_ok,t151091_ok,t151092_ok]
  decide +kernel
def t111410 : CertTree := (.advance 1 3 t151088)
theorem t111410_ok : checkTreeNode 12 85 11 [3,1,10,0,9,8,0,6,0,2,5] [] [] t111410 = true := by
  dsimp only [t111410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151088_ok]
  decide +kernel
def t111409 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111409_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,0,6,0,2,5] [10] [] t111409 = true := by
  decide +kernel
def t111408 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t111408_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,0,6,10,2,5] [] [] t111408 = true := by
  decide +kernel
def t111407 : CertTree := (.branch false t151084 [(2,t151085),(4,t151086),(8,t151087)])
theorem t111407_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,10,6,0,2,5] [] [] t111407 = true := by
  dsimp only [t111407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151084_ok,t151085_ok,t151086_ok,t151087_ok]
  decide +kernel
def t111406 : CertTree := (.branch false t151080 [(2,t151081),(6,t151082),(8,t151083)])
theorem t111406_ok : checkTreeNode 12 85 11 [3,1,0,9,10,8,0,6,0,2,5] [] [] t111406 = true := by
  dsimp only [t111406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151080_ok,t151081_ok,t151082_ok,t151083_ok]
  decide +kernel
def t111405 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a3148),(1,p 0x739c294a)] [])
theorem t111405_ok : checkTreeNode 12 85 11 [3,1,10,9,0,8,0,6,0,2,5] [] [] t111405 = true := by
  decide +kernel
def t111404 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111404_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,0,6,0,2,5] [10] [] t111404 = true := by
  decide +kernel
def t111403 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111403_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,9,6,10,2,5] [] [] t111403 = true := by
  decide +kernel
def t111402 : CertTree := (.branch false t151076 [(2,t151077),(3,t151078),(8,t151079)])
theorem t111402_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,9,6,0,2,5] [] [] t111402 = true := by
  dsimp only [t111402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151076_ok,t151077_ok,t151078_ok,t151079_ok]
  decide +kernel
def t111401 : CertTree := (.branch false t151072 [(2,t151073),(5,t151074),(8,t151075)])
theorem t111401_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,9,6,0,2,5] [] [] t111401 = true := by
  dsimp only [t111401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151072_ok,t151073_ok,t151074_ok,t151075_ok]
  decide +kernel
def t111400 : CertTree := (.dual 2 [(1,p 0x1494863182108),(1,p 0x63182108)] [])
theorem t111400_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,9,6,0,2,5] [] [] t111400 = true := by
  decide +kernel
def t111399 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111399_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,9,6,0,2,5] [10] [] t111399 = true := by
  decide +kernel
def t111398 : CertTree := (.conflictDup 4 6 8 11)
theorem t111398_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,0,6,10,2,5] [] [] t111398 = true := by
  decide +kernel
def t111397 : CertTree := (.branch false t151068 [(2,t151069),(3,t151070),(8,t151071)])
theorem t111397_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,10,6,0,2,5] [] [] t111397 = true := by
  dsimp only [t111397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151068_ok,t151069_ok,t151070_ok,t151071_ok]
  decide +kernel
def t111396 : CertTree := (.branch false t151064 [(2,t151065),(6,t151066),(8,t151067)])
theorem t111396_ok : checkTreeNode 12 85 11 [3,1,0,10,8,9,0,6,0,2,5] [] [] t111396 = true := by
  dsimp only [t111396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151064_ok,t151065_ok,t151066_ok,t151067_ok]
  decide +kernel
def t111395 : CertTree := (.advance 1 3 t151063)
theorem t111395_ok : checkTreeNode 12 85 11 [3,1,10,0,8,9,0,6,0,2,5] [] [] t111395 = true := by
  dsimp only [t111395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151063_ok]
  decide +kernel
def t111394 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111394_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,0,6,0,2,5] [10] [] t111394 = true := by
  decide +kernel
def t111393 : CertTree := (.conflictDup 3 5 8 11)
theorem t111393_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,0,6,10,2,5] [] [] t111393 = true := by
  decide +kernel
def t111392 : CertTree := (.branch false t151059 [(2,t151060),(5,t151061),(8,t151062)])
theorem t111392_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,10,6,0,2,5] [] [] t111392 = true := by
  dsimp only [t111392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151059_ok,t151060_ok,t151061_ok,t151062_ok]
  decide +kernel
def t111391 : CertTree := (.branch false t151055 [(2,t151056),(6,t151057),(8,t151058)])
theorem t111391_ok : checkTreeNode 12 85 11 [3,1,0,9,8,10,0,6,0,2,5] [] [] t111391 = true := by
  dsimp only [t111391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151055_ok,t151056_ok,t151057_ok,t151058_ok]
  decide +kernel
def t111390 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t111390_ok : checkTreeNode 12 85 11 [3,1,10,9,8,0,0,6,0,2,5] [] [] t111390 = true := by
  decide +kernel
def t111389 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111389_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,0,6,0,2,5] [10] [] t111389 = true := by
  decide +kernel
def t111388 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111388_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,9,6,10,2,5] [] [] t111388 = true := by
  decide +kernel
def t111387 : CertTree := (.branch false t151051 [(2,t151052),(4,t151053),(8,t151054)])
theorem t111387_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,9,6,0,2,5] [] [] t111387 = true := by
  dsimp only [t111387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151051_ok,t151052_ok,t151053_ok,t151054_ok]
  decide +kernel
def t111386 : CertTree := (.branch false t151047 [(2,t151048),(5,t151049),(8,t151050)])
theorem t111386_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,9,6,0,2,5] [] [] t111386 = true := by
  dsimp only [t111386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151047_ok,t151048_ok,t151049_ok,t151050_ok]
  decide +kernel
def t111385 : CertTree := (.dual 5 [(1,p 0x5ca4a07962948),(3,p 0x1a294a)] [])
theorem t111385_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,9,6,0,2,5] [] [] t111385 = true := by
  decide +kernel
def t111384 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111384_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,9,6,0,2,5] [10] [] t111384 = true := by
  decide +kernel
def t111383 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t111383_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,0,6,10,2,5] [] [] t111383 = true := by
  decide +kernel
def t111382 : CertTree := (.branch false t151043 [(2,t151044),(4,t151045),(8,t151046)])
theorem t111382_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,10,6,0,2,5] [] [] t111382 = true := by
  dsimp only [t111382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151043_ok,t151044_ok,t151045_ok,t151046_ok]
  decide +kernel
def t111381 : CertTree := (.branch false t151039 [(2,t151040),(6,t151041),(8,t151042)])
theorem t111381_ok : checkTreeNode 12 85 11 [3,1,0,8,10,9,0,6,0,2,5] [] [] t111381 = true := by
  dsimp only [t111381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151039_ok,t151040_ok,t151041_ok,t151042_ok]
  decide +kernel
def t111380 : CertTree := (.dual 10003 [(1429,p 0x172d282641cc3c62902946),(1428,p 0x739c294a)] [])
theorem t111380_ok : checkTreeNode 12 85 11 [3,1,10,8,0,9,0,6,0,2,5] [] [] t111380 = true := by
  decide +kernel
def t111379 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111379_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,0,6,0,2,5] [10] [] t111379 = true := by
  decide +kernel
def t111378 : CertTree := (.conflictDup 3 5 8 11)
theorem t111378_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,0,6,10,2,5] [] [] t111378 = true := by
  decide +kernel
def t111377 : CertTree := (.branch false t151035 [(2,t151036),(5,t151037),(8,t151038)])
theorem t111377_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,10,6,0,2,5] [] [] t111377 = true := by
  dsimp only [t111377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151035_ok,t151036_ok,t151037_ok,t151038_ok]
  decide +kernel
def t111376 : CertTree := (.branch false t151031 [(2,t151032),(6,t151033),(8,t151034)])
theorem t111376_ok : checkTreeNode 12 85 11 [3,1,0,8,9,10,0,6,0,2,5] [] [] t111376 = true := by
  dsimp only [t111376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151031_ok,t151032_ok,t151033_ok,t151034_ok]
  decide +kernel
def t111375 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t111375_ok : checkTreeNode 12 85 11 [3,1,10,8,9,0,0,6,0,2,5] [] [] t111375 = true := by
  decide +kernel
def t111374 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111374_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,0,6,0,2,5] [10] [] t111374 = true := by
  decide +kernel
def t73100 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t73100_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,8,6,9,2,5] [] [] t73100 = true := by
  decide +kernel
def t73099 : CertTree := (.branch false t111429 [(2,t111430),(3,t111431),(4,t111432),(8,t111433)])
theorem t73099_ok : checkTreeNode 12 85 10 [3,1,0,0,0,9,8,6,0,2,5] [] [] t73099 = true := by
  dsimp only [t73099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111429_ok,t111430_ok,t111431_ok,t111432_ok,t111433_ok]
  decide +kernel
def t73098 : CertTree := (.branch false t111424 [(2,t111425),(3,t111426),(5,t111427),(8,t111428)])
theorem t73098_ok : checkTreeNode 12 85 10 [3,1,0,0,9,0,8,6,0,2,5] [] [] t73098 = true := by
  dsimp only [t73098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111424_ok,t111425_ok,t111426_ok,t111427_ok,t111428_ok]
  decide +kernel
def t73097 : CertTree := (.branch false t111419 [(2,t111420),(4,t111421),(5,t111422),(8,t111423)])
theorem t73097_ok : checkTreeNode 12 85 10 [3,1,0,9,0,0,8,6,0,2,5] [] [] t73097 = true := by
  dsimp only [t73097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111419_ok,t111420_ok,t111421_ok,t111422_ok,t111423_ok]
  decide +kernel
def t73096 : CertTree := (.dual 2 [(1,p 0xa4a46962108),(1,p 0x6962108)] [])
theorem t73096_ok : checkTreeNode 12 85 10 [3,1,9,0,0,0,8,6,0,2,5] [] [] t73096 = true := by
  decide +kernel
def t73095 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t73095_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,8,6,0,2,5] [9] [] t73095 = true := by
  decide +kernel
def t73094 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t73094_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,0,6,9,2,5] [] [] t73094 = true := by
  decide +kernel
def t73093 : CertTree := (.branch false t111414 [(2,t111415),(3,t111416),(4,t111417),(8,t111418)])
theorem t73093_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,9,6,0,2,5] [] [] t73093 = true := by
  dsimp only [t73093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111414_ok,t111415_ok,t111416_ok,t111417_ok,t111418_ok]
  decide +kernel
def t73092 : CertTree := (.branch false t111409 [(2,t111410),(3,t111411),(6,t111412),(8,t111413)])
theorem t73092_ok : checkTreeNode 12 85 10 [3,1,0,0,9,8,0,6,0,2,5] [] [] t73092 = true := by
  dsimp only [t73092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111409_ok,t111410_ok,t111411_ok,t111412_ok,t111413_ok]
  decide +kernel
def t73091 : CertTree := (.branch false t111404 [(2,t111405),(4,t111406),(6,t111407),(8,t111408)])
theorem t73091_ok : checkTreeNode 12 85 10 [3,1,0,9,0,8,0,6,0,2,5] [] [] t73091 = true := by
  dsimp only [t73091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111404_ok,t111405_ok,t111406_ok,t111407_ok,t111408_ok]
  decide +kernel
def t73090 : CertTree := (.dual 10002 [(1667,p 0x5cb4a0890730d2c420c2104),(3333,p 0x1ce7162108)] [])
theorem t73090_ok : checkTreeNode 12 85 10 [3,1,9,0,0,8,0,6,0,2,5] [] [] t73090 = true := by
  decide +kernel
def t73089 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t73089_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,0,6,0,2,5] [9] [] t73089 = true := by
  decide +kernel
def t73088 : CertTree := (.dual 33 [(2,p 0x2e890628f2c518828c2),(1,p 0x2278e628d1c318818c2),(2,p 0x2278c628b1c318818c2),(3,p 0xf34631458e18c4)] [])
theorem t73088_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,0,6,9,2,5] [] [] t73088 = true := by
  decide +kernel
def t73087 : CertTree := (.branch false t111399 [(2,t111400),(3,t111401),(5,t111402),(8,t111403)])
theorem t73087_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,9,6,0,2,5] [] [] t73087 = true := by
  dsimp only [t73087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111399_ok,t111400_ok,t111401_ok,t111402_ok,t111403_ok]
  decide +kernel
def t73086 : CertTree := (.branch false t111394 [(2,t111395),(3,t111396),(6,t111397),(8,t111398)])
theorem t73086_ok : checkTreeNode 12 85 10 [3,1,0,0,8,9,0,6,0,2,5] [] [] t73086 = true := by
  dsimp only [t73086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111394_ok,t111395_ok,t111396_ok,t111397_ok,t111398_ok]
  decide +kernel
def t73085 : CertTree := (.branch false t111389 [(2,t111390),(5,t111391),(6,t111392),(8,t111393)])
theorem t73085_ok : checkTreeNode 12 85 10 [3,1,0,9,8,0,0,6,0,2,5] [] [] t73085 = true := by
  dsimp only [t73085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111389_ok,t111390_ok,t111391_ok,t111392_ok,t111393_ok]
  decide +kernel
def t73084 : CertTree := (.dual 2 [(1,p 0x52523c63182108),(1,p 0x3c63182108)] [])
theorem t73084_ok : checkTreeNode 12 85 10 [3,1,9,0,8,0,0,6,0,2,5] [] [] t73084 = true := by
  decide +kernel
def t73083 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t73083_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,0,6,0,2,5] [9] [] t73083 = true := by
  decide +kernel
def t73082 : CertTree := (.dual 3 [(1,p 0x2279a29481c318818c2)] [])
theorem t73082_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,0,6,9,2,5] [] [] t73082 = true := by
  decide +kernel
def t73081 : CertTree := (.branch false t111384 [(2,t111385),(4,t111386),(5,t111387),(8,t111388)])
theorem t73081_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,9,6,0,2,5] [] [] t73081 = true := by
  dsimp only [t73081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111384_ok,t111385_ok,t111386_ok,t111387_ok,t111388_ok]
  decide +kernel
def t73080 : CertTree := (.branch false t111379 [(2,t111380),(4,t111381),(6,t111382),(8,t111383)])
theorem t73080_ok : checkTreeNode 12 85 10 [3,1,0,8,0,9,0,6,0,2,5] [] [] t73080 = true := by
  dsimp only [t73080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111379_ok,t111380_ok,t111381_ok,t111382_ok,t111383_ok]
  decide +kernel
def t73079 : CertTree := (.branch false t111374 [(2,t111375),(5,t111376),(6,t111377),(8,t111378)])
theorem t73079_ok : checkTreeNode 12 85 10 [3,1,0,8,9,0,0,6,0,2,5] [] [] t73079 = true := by
  dsimp only [t73079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111374_ok,t111375_ok,t111376_ok,t111377_ok,t111378_ok]
  decide +kernel
def t73078 : CertTree := (.dual 3 [(1,p 0x2d292279a2948)] [])
theorem t73078_ok : checkTreeNode 12 85 10 [3,1,9,8,0,0,0,6,0,2,5] [] [] t73078 = true := by
  decide +kernel
def t73077 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t73077_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,0,6,0,2,5] [9] [] t73077 = true := by
  decide +kernel
def t39473 : CertTree := (.dual 48 [(2,p 0x5d344f34518828c2),(1,p 0x4d13cd2c418820c2),(2,p 0x4513cd24418820c2),(3,p 0x44f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t39473_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,0,6,8,2,5] [] [] t39473 = true := by
  decide +kernel
def t39472 : CertTree := (.branch false t73095 [(2,t73096),(3,t73097),(4,t73098),(5,t73099),(8,t73100)])
theorem t39472_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,8,6,0,2,5] [] [] t39472 = true := by
  dsimp only [t39472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73095_ok,t73096_ok,t73097_ok,t73098_ok,t73099_ok,t73100_ok]
  decide +kernel
def t39471 : CertTree := (.branch false t73089 [(2,t73090),(3,t73091),(4,t73092),(6,t73093),(8,t73094)])
theorem t39471_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,0,6,0,2,5] [] [] t39471 = true := by
  dsimp only [t39471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73089_ok,t73090_ok,t73091_ok,t73092_ok,t73093_ok,t73094_ok]
  decide +kernel
def t39470 : CertTree := (.branch false t73083 [(2,t73084),(3,t73085),(5,t73086),(6,t73087),(8,t73088)])
theorem t39470_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,0,6,0,2,5] [] [] t39470 = true := by
  dsimp only [t39470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73083_ok,t73084_ok,t73085_ok,t73086_ok,t73087_ok,t73088_ok]
  decide +kernel
def t39469 : CertTree := (.branch false t73077 [(2,t73078),(4,t73079),(5,t73080),(6,t73081),(8,t73082)])
theorem t39469_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,0,6,0,2,5] [] [] t39469 = true := by
  dsimp only [t39469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73077_ok,t73078_ok,t73079_ok,t73080_ok,t73081_ok,t73082_ok]
  decide +kernel
def t39468 : CertTree := (.dual 10000 [(909,p 0x172d282289e68841842082102),(909,p 0x172928226962108),(3637,p 0x1e6962108)] [])
theorem t39468_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,0,6,0,2,5] [] [] t39468 = true := by
  decide +kernel
def t39467 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t39467_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,0,6,0,2,5] [8] [] t39467 = true := by
  decide +kernel
def t19605 : CertTree := (.branch false t39467 [(2,t39468),(3,t39469),(4,t39470),(5,t39471),(6,t39472),(8,t39473)])
theorem t19605_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,6,0,2,5] [] [] t19605 = true := by
  dsimp only [t19605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39467_ok,t39468_ok,t39469_ok,t39470_ok,t39471_ok,t39472_ok,t39473_ok]
  decide +kernel
def t9050 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t9050_ok : checkTreeNode 12 85 7 [3,1,6,5,0,0,0,0,0,0,2] [] [] t9050 = true := by
  decide +kernel
def t9049 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t9049_ok : checkTreeNode 12 85 7 [3,1,0,5,0,0,0,0,0,0,2] [6] [] t9049 = true := by
  decide +kernel
def t9024 : CertTree := (.dual 1 [(1,p 0x2279a59218c6)] [])
theorem t9024_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,0,6,2,5] [] [] t9024 = true := by
  decide +kernel
def t9023 : CertTree := (.advance 9 11 t19605)
theorem t9023_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,6,0,2,5] [] [] t9023 = true := by
  dsimp only [t9023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19605_ok]
  decide +kernel
end Pure12L85
