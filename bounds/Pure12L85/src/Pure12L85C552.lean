import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203700 : CertTree := (.conflictDup 1 3 8 11)
theorem t203700_ok : checkTreeNode 12 85 15 [1,11,8,0,4,6,7,9,14,2,3] [] [] t203700 = true := by
  decide +kernel
def t203699 : CertTree := (.conflictDup 2 4 5 8)
theorem t203699_ok : checkTreeNode 12 85 15 [1,11,8,14,4,6,7,9,0,2,3] [] [] t203699 = true := by
  decide +kernel
def t203698 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203698_ok : checkTreeNode 12 85 15 [1,11,8,0,4,6,7,9,0,2,3] [14] [] t203698 = true := by
  decide +kernel
def t203697 : CertTree := (.conflictDup 3 5 8 10)
theorem t203697_ok : checkTreeNode 12 85 15 [1,8,0,12,4,6,7,11,14,2,3] [] [] t203697 = true := by
  decide +kernel
def t203696 : CertTree := (.conflictDup 1 3 3 6)
theorem t203696_ok : checkTreeNode 12 85 15 [1,8,14,12,4,6,7,11,0,2,3] [] [] t203696 = true := by
  decide +kernel
def t203695 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203695_ok : checkTreeNode 12 85 15 [1,8,0,12,4,6,7,11,0,2,3] [14] [] t203695 = true := by
  decide +kernel
def t203694 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t203694_ok : checkTreeNode 12 85 15 [1,8,12,0,4,6,7,11,14,2,3] [] [] t203694 = true := by
  decide +kernel
def t203693 : CertTree := (.conflictDup 3 5 6 8)
theorem t203693_ok : checkTreeNode 12 85 15 [1,8,12,14,4,6,7,11,0,2,3] [] [] t203693 = true := by
  decide +kernel
def t203692 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203692_ok : checkTreeNode 12 85 15 [1,8,12,0,4,6,7,11,0,2,3] [14] [] t203692 = true := by
  decide +kernel
def t203691 : CertTree := (.conflictDup 6 8 8 11)
theorem t203691_ok : checkTreeNode 12 85 15 [1,8,0,11,4,6,7,12,14,2,3] [] [] t203691 = true := by
  decide +kernel
def t203690 : CertTree := (.conflictDup 2 4 5 8)
theorem t203690_ok : checkTreeNode 12 85 15 [1,8,14,11,4,6,7,12,0,2,3] [] [] t203690 = true := by
  decide +kernel
def t203689 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203689_ok : checkTreeNode 12 85 15 [1,8,0,11,4,6,7,12,0,2,3] [14] [] t203689 = true := by
  decide +kernel
def t203688 : CertTree := (.conflictDup 3 6 8 11)
theorem t203688_ok : checkTreeNode 12 85 15 [1,7,0,9,4,6,12,11,14,2,3] [] [] t203688 = true := by
  decide +kernel
def t203687 : CertTree := (.conflictDup 2 4 6 8)
theorem t203687_ok : checkTreeNode 12 85 15 [1,7,14,9,4,6,12,11,0,2,3] [] [] t203687 = true := by
  decide +kernel
def t203686 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203686_ok : checkTreeNode 12 85 15 [1,7,0,9,4,6,12,11,0,2,3] [14] [] t203686 = true := by
  decide +kernel
def t203685 : CertTree := (.conflictDup 3 6 8 11)
theorem t203685_ok : checkTreeNode 12 85 15 [1,7,0,9,4,6,11,12,14,2,3] [] [] t203685 = true := by
  decide +kernel
def t203684 : CertTree := (.conflictDup 2 4 6 8)
theorem t203684_ok : checkTreeNode 12 85 15 [1,7,14,9,4,6,11,12,0,2,3] [] [] t203684 = true := by
  decide +kernel
def t203683 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203683_ok : checkTreeNode 12 85 15 [1,7,0,9,4,6,11,12,0,2,3] [14] [] t203683 = true := by
  decide +kernel
def t191369 : CertTree := (.conflictDup 6 8 8 11)
theorem t191369_ok : checkTreeNode 12 85 14 [1,8,0,12,4,6,11,7,13,2,3] [] [] t191369 = true := by
  decide +kernel
def t191368 : CertTree := (.conflictDup 1 3 4 7)
theorem t191368_ok : checkTreeNode 12 85 14 [1,8,13,12,4,6,11,7,0,2,3] [] [] t191368 = true := by
  decide +kernel
def t191367 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191367_ok : checkTreeNode 12 85 14 [1,8,0,12,4,6,11,7,0,2,3] [13] [] t191367 = true := by
  decide +kernel
def t191366 : CertTree := (.conflictDup 5 7 8 11)
theorem t191366_ok : checkTreeNode 12 85 14 [1,8,0,11,4,6,12,7,13,2,3] [] [] t191366 = true := by
  decide +kernel
def t191365 : CertTree := (.conflictDup 0 3 4 7)
theorem t191365_ok : checkTreeNode 12 85 14 [1,8,13,11,4,6,12,7,0,2,3] [] [] t191365 = true := by
  decide +kernel
def t191364 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191364_ok : checkTreeNode 12 85 14 [1,8,0,11,4,6,12,7,0,2,3] [13] [] t191364 = true := by
  decide +kernel
def t191363 : CertTree := (.conflictDup 3 6 7 10)
theorem t191363_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,0,7,13,2,3] [] [] t191363 = true := by
  decide +kernel
def t191362 : CertTree := (.conflictDup 0 3 6 8)
theorem t191362_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,13,7,0,2,3] [] [] t191362 = true := by
  decide +kernel
def t191361 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191361_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,0,7,0,2,3] [13] [] t191361 = true := by
  decide +kernel
def t191360 : CertTree := (.branch false t203698 [(3,t203699),(8,t203700)])
theorem t191360_ok : checkTreeNode 12 85 14 [1,11,8,0,4,6,7,9,0,2,3] [] [] t191360 = true := by
  dsimp only [t191360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203698_ok,t203699_ok,t203700_ok]
  decide +kernel
def t191359 : CertTree := (.branch false t203695 [(2,t203696),(8,t203697)])
theorem t191359_ok : checkTreeNode 12 85 14 [1,8,0,12,4,6,7,11,0,2,3] [] [] t191359 = true := by
  dsimp only [t191359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203695_ok,t203696_ok,t203697_ok]
  decide +kernel
def t191358 : CertTree := (.branch false t203692 [(3,t203693),(8,t203694)])
theorem t191358_ok : checkTreeNode 12 85 14 [1,8,12,0,4,6,7,11,0,2,3] [] [] t191358 = true := by
  dsimp only [t191358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203692_ok,t203693_ok,t203694_ok]
  decide +kernel
def t191357 : CertTree := (.branch false t203689 [(2,t203690),(8,t203691)])
theorem t191357_ok : checkTreeNode 12 85 14 [1,8,0,11,4,6,7,12,0,2,3] [] [] t191357 = true := by
  dsimp only [t191357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203689_ok,t203690_ok,t203691_ok]
  decide +kernel
def t191356 : CertTree := (.conflictDup 5 7 8 11)
theorem t191356_ok : checkTreeNode 12 85 14 [1,8,7,0,4,6,12,11,13,2,3] [] [] t191356 = true := by
  decide +kernel
def t191355 : CertTree := (.conflictDup 3 6 6 8)
theorem t191355_ok : checkTreeNode 12 85 14 [1,8,7,13,4,6,12,11,0,2,3] [] [] t191355 = true := by
  decide +kernel
def t191354 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191354_ok : checkTreeNode 12 85 14 [1,8,7,0,4,6,12,11,0,2,3] [13] [] t191354 = true := by
  decide +kernel
def t191353 : CertTree := (.conflictDup 1 3 8 10)
theorem t191353_ok : checkTreeNode 12 85 14 [1,8,7,0,4,6,11,12,13,2,3] [] [] t191353 = true := by
  decide +kernel
def t191352 : CertTree := (.conflictDup 3 6 6 8)
theorem t191352_ok : checkTreeNode 12 85 14 [1,8,7,13,4,6,11,12,0,2,3] [] [] t191352 = true := by
  decide +kernel
def t191351 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191351_ok : checkTreeNode 12 85 14 [1,8,7,0,4,6,11,12,0,2,3] [13] [] t191351 = true := by
  decide +kernel
def t191350 : CertTree := (.conflictDup 3 6 7 9)
theorem t191350_ok : checkTreeNode 12 85 14 [1,7,0,12,4,6,11,9,13,2,3] [] [] t191350 = true := by
  decide +kernel
def t191349 : CertTree := (.conflictDup 1 3 6 8)
theorem t191349_ok : checkTreeNode 12 85 14 [1,7,13,12,4,6,11,9,0,2,3] [] [] t191349 = true := by
  decide +kernel
def t191348 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191348_ok : checkTreeNode 12 85 14 [1,7,0,12,4,6,11,9,0,2,3] [13] [] t191348 = true := by
  decide +kernel
def t191347 : CertTree := (.conflictDup 3 5 8 10)
theorem t191347_ok : checkTreeNode 12 85 14 [1,7,12,11,4,6,0,9,13,2,3] [] [] t191347 = true := by
  decide +kernel
def t191346 : CertTree := (.conflictDup 1 3 5 7)
theorem t191346_ok : checkTreeNode 12 85 14 [1,7,12,11,4,6,13,9,0,2,3] [] [] t191346 = true := by
  decide +kernel
def t191345 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191345_ok : checkTreeNode 12 85 14 [1,7,12,11,4,6,0,9,0,2,3] [13] [] t191345 = true := by
  decide +kernel
def t191344 : CertTree := (.conflictDup 4 7 7 10)
theorem t191344_ok : checkTreeNode 12 85 14 [1,7,11,0,4,6,13,9,12,2,3] [] [] t191344 = true := by
  decide +kernel
def t191343 : CertTree := (.conflictDup 3 5 8 11)
theorem t191343_ok : checkTreeNode 12 85 14 [1,7,11,13,4,6,0,9,12,2,3] [] [] t191343 = true := by
  decide +kernel
def t191342 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t191342_ok : checkTreeNode 12 85 14 [1,7,11,0,4,6,0,9,12,2,3] [13] [] t191342 = true := by
  decide +kernel
def t191341 : CertTree := (.conflictDup 1 3 8 11)
theorem t191341_ok : checkTreeNode 12 85 14 [1,7,11,12,4,6,0,9,13,2,3] [] [] t191341 = true := by
  decide +kernel
def t191340 : CertTree := (.conflictDup 3 6 6 8)
theorem t191340_ok : checkTreeNode 12 85 14 [1,7,11,12,4,6,13,9,0,2,3] [] [] t191340 = true := by
  decide +kernel
def t191339 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191339_ok : checkTreeNode 12 85 14 [1,7,11,12,4,6,0,9,0,2,3] [13] [] t191339 = true := by
  decide +kernel
def t191338 : CertTree := (.conflictDup 3 5 8 11)
theorem t191338_ok : checkTreeNode 12 85 14 [1,7,0,13,4,6,9,11,12,2,3] [] [] t191338 = true := by
  decide +kernel
def t191337 : CertTree := (.conflictDup 1 3 6 8)
theorem t191337_ok : checkTreeNode 12 85 14 [1,7,13,0,4,6,9,11,12,2,3] [] [] t191337 = true := by
  decide +kernel
def t191336 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t191336_ok : checkTreeNode 12 85 14 [1,7,0,0,4,6,9,11,12,2,3] [13] [] t191336 = true := by
  decide +kernel
def t191335 : CertTree := (.conflictDup 5 7 8 10)
theorem t191335_ok : checkTreeNode 12 85 14 [1,7,0,12,4,6,9,11,13,2,3] [] [] t191335 = true := by
  decide +kernel
def t191334 : CertTree := (.conflictDup 1 3 6 8)
theorem t191334_ok : checkTreeNode 12 85 14 [1,7,13,12,4,6,9,11,0,2,3] [] [] t191334 = true := by
  decide +kernel
def t191333 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191333_ok : checkTreeNode 12 85 14 [1,7,0,12,4,6,9,11,0,2,3] [13] [] t191333 = true := by
  decide +kernel
def t191332 : CertTree := (.branch false t203686 [(2,t203687),(8,t203688)])
theorem t191332_ok : checkTreeNode 12 85 14 [1,7,0,9,4,6,12,11,0,2,3] [] [] t191332 = true := by
  dsimp only [t191332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203686_ok,t203687_ok,t203688_ok]
  decide +kernel
def t191331 : CertTree := (.branch false t203683 [(2,t203684),(8,t203685)])
theorem t191331_ok : checkTreeNode 12 85 14 [1,7,0,9,4,6,11,12,0,2,3] [] [] t191331 = true := by
  dsimp only [t191331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203683_ok,t203684_ok,t203685_ok]
  decide +kernel
def t191330 : CertTree := (.conflictDup 5 7 8 11)
theorem t191330_ok : checkTreeNode 12 85 14 [1,7,9,0,4,6,12,11,13,2,3] [] [] t191330 = true := by
  decide +kernel
def t191329 : CertTree := (.conflictDup 3 6 6 8)
theorem t191329_ok : checkTreeNode 12 85 14 [1,7,9,13,4,6,12,11,0,2,3] [] [] t191329 = true := by
  decide +kernel
def t191328 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191328_ok : checkTreeNode 12 85 14 [1,7,9,0,4,6,12,11,0,2,3] [13] [] t191328 = true := by
  decide +kernel
def t191327 : CertTree := (.conflictDup 3 5 8 10)
theorem t191327_ok : checkTreeNode 12 85 14 [1,7,9,11,4,6,0,12,13,2,3] [] [] t191327 = true := by
  decide +kernel
def t191326 : CertTree := (.conflictDup 1 5 5 8)
theorem t191326_ok : checkTreeNode 12 85 14 [1,7,9,11,4,6,13,12,0,2,3] [] [] t191326 = true := by
  decide +kernel
def t191325 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191325_ok : checkTreeNode 12 85 14 [1,7,9,11,4,6,0,12,0,2,3] [13] [] t191325 = true := by
  decide +kernel
def t166767 : CertTree := (.conflictDup 5 7 7 9)
theorem t166767_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,12,7,11,2,3] [] [] t166767 = true := by
  decide +kernel
def t166766 : CertTree := (.conflictDup 3 5 8 11)
theorem t166766_ok : checkTreeNode 12 85 13 [1,8,0,12,4,6,0,7,11,2,3] [] [] t166766 = true := by
  decide +kernel
def t166765 : CertTree := (.conflictDup 1 3 7 10)
theorem t166765_ok : checkTreeNode 12 85 13 [1,8,12,0,4,6,0,7,11,2,3] [] [] t166765 = true := by
  decide +kernel
def t166764 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t166764_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,0,7,11,2,3] [12] [] t166764 = true := by
  decide +kernel
def t166763 : CertTree := (.conflictDup 5 7 8 11)
theorem t166763_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,11,7,12,2,3] [] [] t166763 = true := by
  decide +kernel
def t166762 : CertTree := (.branch false t191367 [(2,t191368),(8,t191369)])
theorem t166762_ok : checkTreeNode 12 85 13 [1,8,0,12,4,6,11,7,0,2,3] [] [] t166762 = true := by
  dsimp only [t166762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191367_ok,t191368_ok,t191369_ok]
  decide +kernel
def t166761 : CertTree := (.conflictDup 0 3 4 7)
theorem t166761_ok : checkTreeNode 12 85 13 [1,8,12,0,4,6,11,7,0,2,3] [] [] t166761 = true := by
  decide +kernel
def t166760 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t166760_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,11,7,0,2,3] [12] [] t166760 = true := by
  decide +kernel
def t166759 : CertTree := (.conflictDup 3 6 7 10)
theorem t166759_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,0,7,12,2,3] [] [] t166759 = true := by
  decide +kernel
def t166758 : CertTree := (.branch false t191364 [(2,t191365),(8,t191366)])
theorem t166758_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,12,7,0,2,3] [] [] t166758 = true := by
  dsimp only [t166758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191364_ok,t191365_ok,t191366_ok]
  decide +kernel
def t166757 : CertTree := (.conflictDup 0 3 3 6)
theorem t166757_ok : checkTreeNode 12 85 13 [1,8,12,11,4,6,0,7,0,2,3] [] [] t166757 = true := by
  decide +kernel
def t166756 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166756_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,0,7,0,2,3] [12] [] t166756 = true := by
  decide +kernel
def t166755 : CertTree := (.conflictDup 1 3 7 9)
theorem t166755_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,0,7,12,2,3] [] [] t166755 = true := by
  decide +kernel
def t166754 : CertTree := (.conflictDup 1 3 6 8)
theorem t166754_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,12,7,0,2,3] [] [] t166754 = true := by
  decide +kernel
def t166753 : CertTree := (.branch false t191361 [(6,t191362),(8,t191363)])
theorem t166753_ok : checkTreeNode 12 85 13 [1,8,11,12,4,6,0,7,0,2,3] [] [] t166753 = true := by
  dsimp only [t166753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191361_ok,t191362_ok,t191363_ok]
  decide +kernel
def t166752 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t166752_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,0,7,0,2,3] [12] [] t166752 = true := by
  decide +kernel
def t166751 : CertTree := (.advance 5 7 t191360)
theorem t166751_ok : checkTreeNode 12 85 13 [1,11,8,0,4,6,7,9,0,2,3] [] [] t166751 = true := by
  dsimp only [t166751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191360_ok]
  decide +kernel
def t166750 : CertTree := (.conflictDup 4 7 8 11)
theorem t166750_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,7,11,12,2,3] [] [] t166750 = true := by
  decide +kernel
def t166749 : CertTree := (.advance 5 7 t191359)
theorem t166749_ok : checkTreeNode 12 85 13 [1,8,0,12,4,6,7,11,0,2,3] [] [] t166749 = true := by
  dsimp only [t166749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191359_ok]
  decide +kernel
def t166748 : CertTree := (.advance 5 7 t191358)
theorem t166748_ok : checkTreeNode 12 85 13 [1,8,12,0,4,6,7,11,0,2,3] [] [] t166748 = true := by
  dsimp only [t166748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191358_ok]
  decide +kernel
def t166747 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t166747_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,7,11,0,2,3] [12] [] t166747 = true := by
  decide +kernel
def t166746 : CertTree := (.conflictDup 4 7 8 11)
theorem t166746_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,7,0,12,2,3] [] [] t166746 = true := by
  decide +kernel
def t166745 : CertTree := (.advance 5 7 t191357)
theorem t166745_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,7,12,0,2,3] [] [] t166745 = true := by
  dsimp only [t166745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191357_ok]
  decide +kernel
def t166744 : CertTree := (.conflictDup 0 3 3 6)
theorem t166744_ok : checkTreeNode 12 85 13 [1,8,12,11,4,6,7,0,0,2,3] [] [] t166744 = true := by
  decide +kernel
def t166743 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166743_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,7,0,0,2,3] [12] [] t166743 = true := by
  decide +kernel
def t166742 : CertTree := (.conflictDup 4 7 8 11)
theorem t166742_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,7,0,12,2,3] [] [] t166742 = true := by
  decide +kernel
def t166741 : CertTree := (.conflictDup 1 3 6 8)
theorem t166741_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,7,12,0,2,3] [] [] t166741 = true := by
  decide +kernel
def t166740 : CertTree := (.dual 9999 [(3333,p 0xba2420e)] [])
theorem t166740_ok : checkTreeNode 12 85 13 [1,8,11,12,4,6,7,0,0,2,3] [] [] t166740 = true := by
  decide +kernel
def t166739 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t166739_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,7,0,0,2,3] [12] [] t166739 = true := by
  decide +kernel
def t166738 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t166738_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,0,11,12,2,3] [] [] t166738 = true := by
  decide +kernel
def t166737 : CertTree := (.branch false t191354 [(3,t191355),(8,t191356)])
theorem t166737_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,12,11,0,2,3] [] [] t166737 = true := by
  dsimp only [t166737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191354_ok,t191355_ok,t191356_ok]
  decide +kernel
def t166736 : CertTree := (.conflictDup 0 3 3 5)
theorem t166736_ok : checkTreeNode 12 85 13 [1,8,7,12,4,6,0,11,0,2,3] [] [] t166736 = true := by
  decide +kernel
def t166735 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t166735_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,0,11,0,2,3] [12] [] t166735 = true := by
  decide +kernel
def t166734 : CertTree := (.conflictDup 5 7 8 11)
theorem t166734_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,11,0,12,2,3] [] [] t166734 = true := by
  decide +kernel
def t166733 : CertTree := (.branch false t191351 [(3,t191352),(8,t191353)])
theorem t166733_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,11,12,0,2,3] [] [] t166733 = true := by
  dsimp only [t166733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191351_ok,t191352_ok,t191353_ok]
  decide +kernel
def t166732 : CertTree := (.conflictDup 0 3 3 5)
theorem t166732_ok : checkTreeNode 12 85 13 [1,8,7,12,4,6,11,0,0,2,3] [] [] t166732 = true := by
  decide +kernel
def t166731 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t166731_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,11,0,0,2,3] [12] [] t166731 = true := by
  decide +kernel
def t166730 : CertTree := (.conflictDup 4 7 7 10)
theorem t166730_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,12,9,11,2,3] [] [] t166730 = true := by
  decide +kernel
def t166729 : CertTree := (.conflictDup 3 5 8 11)
theorem t166729_ok : checkTreeNode 12 85 13 [1,7,0,12,4,6,0,9,11,2,3] [] [] t166729 = true := by
  decide +kernel
def t166728 : CertTree := (.conflictDup 0 3 7 9)
theorem t166728_ok : checkTreeNode 12 85 13 [1,7,12,0,4,6,0,9,11,2,3] [] [] t166728 = true := by
  decide +kernel
def t166727 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t166727_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,0,9,11,2,3] [12] [] t166727 = true := by
  decide +kernel
def t166726 : CertTree := (.conflictDup 5 7 8 11)
theorem t166726_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,11,9,12,2,3] [] [] t166726 = true := by
  decide +kernel
def t166725 : CertTree := (.branch false t191348 [(2,t191349),(8,t191350)])
theorem t166725_ok : checkTreeNode 12 85 13 [1,7,0,12,4,6,11,9,0,2,3] [] [] t166725 = true := by
  dsimp only [t166725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191348_ok,t191349_ok,t191350_ok]
  decide +kernel
def t166724 : CertTree := (.conflictDup 0 3 6 8)
theorem t166724_ok : checkTreeNode 12 85 13 [1,7,12,0,4,6,11,9,0,2,3] [] [] t166724 = true := by
  decide +kernel
def t166723 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t166723_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,11,9,0,2,3] [12] [] t166723 = true := by
  decide +kernel
def t166722 : CertTree := (.conflictDup 3 6 7 9)
theorem t166722_ok : checkTreeNode 12 85 13 [1,7,0,11,4,6,0,9,12,2,3] [] [] t166722 = true := by
  decide +kernel
def t166721 : CertTree := (.conflictDup 3 6 6 8)
theorem t166721_ok : checkTreeNode 12 85 13 [1,7,0,11,4,6,12,9,0,2,3] [] [] t166721 = true := by
  decide +kernel
def t166720 : CertTree := (.branch false t191345 [(6,t191346),(8,t191347)])
theorem t166720_ok : checkTreeNode 12 85 13 [1,7,12,11,4,6,0,9,0,2,3] [] [] t166720 = true := by
  dsimp only [t166720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191345_ok,t191346_ok,t191347_ok]
  decide +kernel
def t166719 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166719_ok : checkTreeNode 12 85 13 [1,7,0,11,4,6,0,9,0,2,3] [12] [] t166719 = true := by
  decide +kernel
def t166718 : CertTree := (.branch false t191342 [(3,t191343),(6,t191344)])
theorem t166718_ok : checkTreeNode 12 85 13 [1,7,11,0,4,6,0,9,12,2,3] [] [] t166718 = true := by
  dsimp only [t166718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191342_ok,t191343_ok,t191344_ok]
  decide +kernel
def t166717 : CertTree := (.conflictDup 1 3 5 7)
theorem t166717_ok : checkTreeNode 12 85 13 [1,7,11,0,4,6,12,9,0,2,3] [] [] t166717 = true := by
  decide +kernel
def t166716 : CertTree := (.branch false t191339 [(6,t191340),(8,t191341)])
theorem t166716_ok : checkTreeNode 12 85 13 [1,7,11,12,4,6,0,9,0,2,3] [] [] t166716 = true := by
  dsimp only [t166716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191339_ok,t191340_ok,t191341_ok]
  decide +kernel
def t166715 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t166715_ok : checkTreeNode 12 85 13 [1,7,11,0,4,6,0,9,0,2,3] [12] [] t166715 = true := by
  decide +kernel
def t166714 : CertTree := (.branch false t191336 [(2,t191337),(3,t191338)])
theorem t166714_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,9,11,12,2,3] [] [] t166714 = true := by
  dsimp only [t166714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191336_ok,t191337_ok,t191338_ok]
  decide +kernel
def t166713 : CertTree := (.branch false t191333 [(2,t191334),(8,t191335)])
theorem t166713_ok : checkTreeNode 12 85 13 [1,7,0,12,4,6,9,11,0,2,3] [] [] t166713 = true := by
  dsimp only [t166713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191333_ok,t191334_ok,t191335_ok]
  decide +kernel
def t166712 : CertTree := (.conflictDup 0 3 6 8)
theorem t166712_ok : checkTreeNode 12 85 13 [1,7,12,0,4,6,9,11,0,2,3] [] [] t166712 = true := by
  decide +kernel
def t166711 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t166711_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,9,11,0,2,3] [12] [] t166711 = true := by
  decide +kernel
def t166710 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t166710_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,0,11,12,2,3] [] [] t166710 = true := by
  decide +kernel
def t166709 : CertTree := (.advance 3 5 t191332)
theorem t166709_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,12,11,0,2,3] [] [] t166709 = true := by
  dsimp only [t166709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191332_ok]
  decide +kernel
def t166708 : CertTree := (.conflictDup 1 3 3 6)
theorem t166708_ok : checkTreeNode 12 85 13 [1,7,12,9,4,6,0,11,0,2,3] [] [] t166708 = true := by
  decide +kernel
def t166707 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166707_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,0,11,0,2,3] [12] [] t166707 = true := by
  decide +kernel
def t166706 : CertTree := (.conflictDup 5 7 8 11)
theorem t166706_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,11,0,12,2,3] [] [] t166706 = true := by
  decide +kernel
def t166705 : CertTree := (.advance 3 5 t191331)
theorem t166705_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,11,12,0,2,3] [] [] t166705 = true := by
  dsimp only [t166705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191331_ok]
  decide +kernel
def t166704 : CertTree := (.conflictDup 2 4 4 7)
theorem t166704_ok : checkTreeNode 12 85 13 [1,7,12,9,4,6,11,0,0,2,3] [] [] t166704 = true := by
  decide +kernel
def t166703 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166703_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,11,0,0,2,3] [12] [] t166703 = true := by
  decide +kernel
def t166702 : CertTree := (.conflictDup 0 3 8 11)
theorem t166702_ok : checkTreeNode 12 85 13 [1,7,9,0,4,6,0,11,12,2,3] [] [] t166702 = true := by
  decide +kernel
def t166701 : CertTree := (.branch false t191328 [(3,t191329),(8,t191330)])
theorem t166701_ok : checkTreeNode 12 85 13 [1,7,9,0,4,6,12,11,0,2,3] [] [] t166701 = true := by
  dsimp only [t166701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191328_ok,t191329_ok,t191330_ok]
  decide +kernel
def t166700 : CertTree := (.conflictDup 1 3 3 5)
theorem t166700_ok : checkTreeNode 12 85 13 [1,7,9,12,4,6,0,11,0,2,3] [] [] t166700 = true := by
  decide +kernel
def t166699 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t166699_ok : checkTreeNode 12 85 13 [1,7,9,0,4,6,0,11,0,2,3] [12] [] t166699 = true := by
  decide +kernel
def t166698 : CertTree := (.conflictDup 0 3 8 11)
theorem t166698_ok : checkTreeNode 12 85 13 [1,7,9,11,4,6,0,0,12,2,3] [] [] t166698 = true := by
  decide +kernel
def t166697 : CertTree := (.branch false t191325 [(6,t191326),(8,t191327)])
theorem t166697_ok : checkTreeNode 12 85 13 [1,7,9,11,4,6,0,12,0,2,3] [] [] t166697 = true := by
  dsimp only [t166697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191325_ok,t191326_ok,t191327_ok]
  decide +kernel
def t166696 : CertTree := (.dual 9999 [(3333,p 0xba2420e)] [])
theorem t166696_ok : checkTreeNode 12 85 13 [1,7,9,11,4,6,12,0,0,2,3] [] [] t166696 = true := by
  decide +kernel
def t166695 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t166695_ok : checkTreeNode 12 85 13 [1,7,9,11,4,6,0,0,0,2,3] [12] [] t166695 = true := by
  decide +kernel
def t130857 : CertTree := (.conflictDup 6 8 8 11)
theorem t130857_ok : checkTreeNode 12 85 12 [1,0,8,0,4,6,9,7,11,2,3] [] [] t130857 = true := by
  decide +kernel
def t130856 : CertTree := (.conflictDup 3 5 5 7)
theorem t130856_ok : checkTreeNode 12 85 12 [1,0,8,11,4,6,9,7,0,2,3] [] [] t130856 = true := by
  decide +kernel
def t130855 : CertTree := (.conflictDup 1 3 4 7)
theorem t130855_ok : checkTreeNode 12 85 12 [1,11,8,0,4,6,9,7,0,2,3] [] [] t130855 = true := by
  decide +kernel
def t130854 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t130854_ok : checkTreeNode 12 85 12 [1,0,8,0,4,6,9,7,0,2,3] [11] [] t130854 = true := by
  decide +kernel
def t130853 : CertTree := (.branch false t166764 [(2,t166765),(3,t166766),(6,t166767)])
theorem t130853_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,0,7,11,2,3] [] [] t130853 = true := by
  dsimp only [t130853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166764_ok,t166765_ok,t166766_ok,t166767_ok]
  decide +kernel
def t130852 : CertTree := (.branch false t166760 [(2,t166761),(3,t166762),(8,t166763)])
theorem t130852_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,11,7,0,2,3] [] [] t130852 = true := by
  dsimp only [t130852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166760_ok,t166761_ok,t166762_ok,t166763_ok]
  decide +kernel
def t130851 : CertTree := (.branch false t166756 [(2,t166757),(6,t166758),(8,t166759)])
theorem t130851_ok : checkTreeNode 12 85 12 [1,8,0,11,4,6,0,7,0,2,3] [] [] t130851 = true := by
  dsimp only [t130851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166756_ok,t166757_ok,t166758_ok,t166759_ok]
  decide +kernel
def t130850 : CertTree := (.branch false t166752 [(3,t166753),(6,t166754),(8,t166755)])
theorem t130850_ok : checkTreeNode 12 85 12 [1,8,11,0,4,6,0,7,0,2,3] [] [] t130850 = true := by
  dsimp only [t130850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166752_ok,t166753_ok,t166754_ok,t166755_ok]
  decide +kernel
def t130849 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t130849_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,0,7,0,2,3] [11] [] t130849 = true := by
  decide +kernel
def t130848 : CertTree := (.conflictDup 6 8 8 11)
theorem t130848_ok : checkTreeNode 12 85 12 [1,0,8,0,4,6,7,9,11,2,3] [] [] t130848 = true := by
  decide +kernel
def t130847 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t130847_ok : checkTreeNode 12 85 12 [1,0,8,11,4,6,7,9,0,2,3] [] [] t130847 = true := by
  decide +kernel
def t130846 : CertTree := (.advance 0 2 t166751)
theorem t130846_ok : checkTreeNode 12 85 12 [1,11,8,0,4,6,7,9,0,2,3] [] [] t130846 = true := by
  dsimp only [t130846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166751_ok]
  decide +kernel
def t130845 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t130845_ok : checkTreeNode 12 85 12 [1,0,8,0,4,6,7,9,0,2,3] [11] [] t130845 = true := by
  decide +kernel
def t130844 : CertTree := (.conflictDup 5 7 8 10)
theorem t130844_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,7,0,11,2,3] [] [] t130844 = true := by
  decide +kernel
def t130843 : CertTree := (.branch false t166747 [(2,t166748),(3,t166749),(8,t166750)])
theorem t130843_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,7,11,0,2,3] [] [] t130843 = true := by
  dsimp only [t130843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166747_ok,t166748_ok,t166749_ok,t166750_ok]
  decide +kernel
def t130842 : CertTree := (.branch false t166743 [(2,t166744),(7,t166745),(8,t166746)])
theorem t130842_ok : checkTreeNode 12 85 12 [1,8,0,11,4,6,7,0,0,2,3] [] [] t130842 = true := by
  dsimp only [t130842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166743_ok,t166744_ok,t166745_ok,t166746_ok]
  decide +kernel
def t130841 : CertTree := (.branch false t166739 [(3,t166740),(7,t166741),(8,t166742)])
theorem t130841_ok : checkTreeNode 12 85 12 [1,8,11,0,4,6,7,0,0,2,3] [] [] t130841 = true := by
  dsimp only [t130841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166739_ok,t166740_ok,t166741_ok,t166742_ok]
  decide +kernel
def t130840 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t130840_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,7,0,0,2,3] [11] [] t130840 = true := by
  decide +kernel
def t130839 : CertTree := (.conflictDup 4 7 7 9)
theorem t130839_ok : checkTreeNode 12 85 12 [1,0,7,0,4,6,9,8,11,2,3] [] [] t130839 = true := by
  decide +kernel
def t130838 : CertTree := (.conflictDup 3 5 5 7)
theorem t130838_ok : checkTreeNode 12 85 12 [1,0,7,11,4,6,9,8,0,2,3] [] [] t130838 = true := by
  decide +kernel
def t130837 : CertTree := (.conflictDup 0 3 4 7)
theorem t130837_ok : checkTreeNode 12 85 12 [1,11,7,0,4,6,9,8,0,2,3] [] [] t130837 = true := by
  decide +kernel
def t130836 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t130836_ok : checkTreeNode 12 85 12 [1,0,7,0,4,6,9,8,0,2,3] [11] [] t130836 = true := by
  decide +kernel
def t130835 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t130835_ok : checkTreeNode 12 85 12 [1,0,7,0,4,6,8,9,11,2,3] [] [] t130835 = true := by
  decide +kernel
def t130834 : CertTree := (.conflictDup 2 4 4 7)
theorem t130834_ok : checkTreeNode 12 85 12 [1,0,7,11,4,6,8,9,0,2,3] [] [] t130834 = true := by
  decide +kernel
def t130833 : CertTree := (.conflictDup 1 3 4 7)
theorem t130833_ok : checkTreeNode 12 85 12 [1,11,7,0,4,6,8,9,0,2,3] [] [] t130833 = true := by
  decide +kernel
def t130832 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t130832_ok : checkTreeNode 12 85 12 [1,0,7,0,4,6,8,9,0,2,3] [11] [] t130832 = true := by
  decide +kernel
def t130831 : CertTree := (.conflictDup 0 3 8 11)
theorem t130831_ok : checkTreeNode 12 85 12 [1,8,7,0,4,6,0,0,11,2,3] [] [] t130831 = true := by
  decide +kernel
def t130830 : CertTree := (.branch false t166735 [(3,t166736),(6,t166737),(8,t166738)])
theorem t130830_ok : checkTreeNode 12 85 12 [1,8,7,0,4,6,0,11,0,2,3] [] [] t130830 = true := by
  dsimp only [t130830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166735_ok,t166736_ok,t166737_ok,t166738_ok]
  decide +kernel
def t130829 : CertTree := (.branch false t166731 [(3,t166732),(7,t166733),(8,t166734)])
theorem t130829_ok : checkTreeNode 12 85 12 [1,8,7,0,4,6,11,0,0,2,3] [] [] t130829 = true := by
  dsimp only [t130829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166731_ok,t166732_ok,t166733_ok,t166734_ok]
  decide +kernel
def t130828 : CertTree := (.conflictDup 1 3 3 5)
theorem t130828_ok : checkTreeNode 12 85 12 [1,8,7,11,4,6,0,0,0,2,3] [] [] t130828 = true := by
  decide +kernel
def t130827 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t130827_ok : checkTreeNode 12 85 12 [1,8,7,0,4,6,0,0,0,2,3] [11] [] t130827 = true := by
  decide +kernel
def t130826 : CertTree := (.branch false t166727 [(2,t166728),(3,t166729),(6,t166730)])
theorem t130826_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,0,9,11,2,3] [] [] t130826 = true := by
  dsimp only [t130826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166727_ok,t166728_ok,t166729_ok,t166730_ok]
  decide +kernel
def t130825 : CertTree := (.branch false t166723 [(2,t166724),(3,t166725),(8,t166726)])
theorem t130825_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,11,9,0,2,3] [] [] t130825 = true := by
  dsimp only [t130825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166723_ok,t166724_ok,t166725_ok,t166726_ok]
  decide +kernel
def t130824 : CertTree := (.branch false t166719 [(2,t166720),(6,t166721),(8,t166722)])
theorem t130824_ok : checkTreeNode 12 85 12 [1,7,0,11,4,6,0,9,0,2,3] [] [] t130824 = true := by
  dsimp only [t130824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166719_ok,t166720_ok,t166721_ok,t166722_ok]
  decide +kernel
def t130823 : CertTree := (.branch false t166715 [(3,t166716),(6,t166717),(8,t166718)])
theorem t130823_ok : checkTreeNode 12 85 12 [1,7,11,0,4,6,0,9,0,2,3] [] [] t130823 = true := by
  dsimp only [t130823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166715_ok,t166716_ok,t166717_ok,t166718_ok]
  decide +kernel
def t130822 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t130822_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,0,9,0,2,3] [11] [] t130822 = true := by
  decide +kernel
def t130821 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t130821_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,9,0,11,2,3] [] [] t130821 = true := by
  decide +kernel
def t130820 : CertTree := (.branch false t166711 [(2,t166712),(3,t166713),(8,t166714)])
theorem t130820_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,9,11,0,2,3] [] [] t130820 = true := by
  dsimp only [t130820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166711_ok,t166712_ok,t166713_ok,t166714_ok]
  decide +kernel
def t130819 : CertTree := (.conflictDup 3 5 5 7)
theorem t130819_ok : checkTreeNode 12 85 12 [1,7,0,11,4,6,9,0,0,2,3] [] [] t130819 = true := by
  decide +kernel
def t130818 : CertTree := (.conflictDup 0 3 4 7)
theorem t130818_ok : checkTreeNode 12 85 12 [1,7,11,0,4,6,9,0,0,2,3] [] [] t130818 = true := by
  decide +kernel
def t130817 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t130817_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,9,0,0,2,3] [11] [] t130817 = true := by
  decide +kernel
def t130816 : CertTree := (.conflictDup 3 5 8 10)
theorem t130816_ok : checkTreeNode 12 85 12 [1,7,0,9,4,6,0,0,11,2,3] [] [] t130816 = true := by
  decide +kernel
def t130815 : CertTree := (.branch false t166707 [(2,t166708),(6,t166709),(8,t166710)])
theorem t130815_ok : checkTreeNode 12 85 12 [1,7,0,9,4,6,0,11,0,2,3] [] [] t130815 = true := by
  dsimp only [t130815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166707_ok,t166708_ok,t166709_ok,t166710_ok]
  decide +kernel
def t130814 : CertTree := (.branch false t166703 [(2,t166704),(7,t166705),(8,t166706)])
theorem t130814_ok : checkTreeNode 12 85 12 [1,7,0,9,4,6,11,0,0,2,3] [] [] t130814 = true := by
  dsimp only [t130814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166703_ok,t166704_ok,t166705_ok,t166706_ok]
  decide +kernel
def t130813 : CertTree := (.conflictDup 0 3 3 6)
theorem t130813_ok : checkTreeNode 12 85 12 [1,7,11,9,4,6,0,0,0,2,3] [] [] t130813 = true := by
  decide +kernel
def t130812 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t130812_ok : checkTreeNode 12 85 12 [1,7,0,9,4,6,0,0,0,2,3] [11] [] t130812 = true := by
  decide +kernel
def t130811 : CertTree := (.conflictDup 1 3 8 11)
theorem t130811_ok : checkTreeNode 12 85 12 [1,7,9,0,4,6,0,0,11,2,3] [] [] t130811 = true := by
  decide +kernel
def t130810 : CertTree := (.branch false t166699 [(3,t166700),(6,t166701),(8,t166702)])
theorem t130810_ok : checkTreeNode 12 85 12 [1,7,9,0,4,6,0,11,0,2,3] [] [] t130810 = true := by
  dsimp only [t130810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166699_ok,t166700_ok,t166701_ok,t166702_ok]
  decide +kernel
def t130809 : CertTree := (.conflictDup 0 3 5 7)
theorem t130809_ok : checkTreeNode 12 85 12 [1,7,9,0,4,6,11,0,0,2,3] [] [] t130809 = true := by
  decide +kernel
def t130808 : CertTree := (.branch false t166695 [(6,t166696),(7,t166697),(8,t166698)])
theorem t130808_ok : checkTreeNode 12 85 12 [1,7,9,11,4,6,0,0,0,2,3] [] [] t130808 = true := by
  dsimp only [t130808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166695_ok,t166696_ok,t166697_ok,t166698_ok]
  decide +kernel
def t130807 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t130807_ok : checkTreeNode 12 85 12 [1,7,9,0,4,6,0,0,0,2,3] [11] [] t130807 = true := by
  decide +kernel
def t92956 : CertTree := (.branch false t130854 [(1,t130855),(3,t130856),(8,t130857)])
theorem t92956_ok : checkTreeNode 12 85 11 [1,0,8,0,4,6,9,7,0,2,3] [] [] t92956 = true := by
  dsimp only [t92956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130854_ok,t130855_ok,t130856_ok,t130857_ok]
  decide +kernel
def t92955 : CertTree := (.branch false t130849 [(2,t130850),(3,t130851),(6,t130852),(8,t130853)])
theorem t92955_ok : checkTreeNode 12 85 11 [1,8,0,0,4,6,0,7,0,2,3] [] [] t92955 = true := by
  dsimp only [t92955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130849_ok,t130850_ok,t130851_ok,t130852_ok,t130853_ok]
  decide +kernel
def t92954 : CertTree := (.branch false t130845 [(1,t130846),(3,t130847),(8,t130848)])
theorem t92954_ok : checkTreeNode 12 85 11 [1,0,8,0,4,6,7,9,0,2,3] [] [] t92954 = true := by
  dsimp only [t92954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130845_ok,t130846_ok,t130847_ok,t130848_ok]
  decide +kernel
def t92953 : CertTree := (.branch false t130840 [(2,t130841),(3,t130842),(7,t130843),(8,t130844)])
theorem t92953_ok : checkTreeNode 12 85 11 [1,8,0,0,4,6,7,0,0,2,3] [] [] t92953 = true := by
  dsimp only [t92953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130840_ok,t130841_ok,t130842_ok,t130843_ok,t130844_ok]
  decide +kernel
def t92952 : CertTree := (.branch false t130836 [(1,t130837),(3,t130838),(8,t130839)])
theorem t92952_ok : checkTreeNode 12 85 11 [1,0,7,0,4,6,9,8,0,2,3] [] [] t92952 = true := by
  dsimp only [t92952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130836_ok,t130837_ok,t130838_ok,t130839_ok]
  decide +kernel
def t92951 : CertTree := (.branch false t130832 [(1,t130833),(3,t130834),(8,t130835)])
theorem t92951_ok : checkTreeNode 12 85 11 [1,0,7,0,4,6,8,9,0,2,3] [] [] t92951 = true := by
  dsimp only [t92951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130832_ok,t130833_ok,t130834_ok,t130835_ok]
  decide +kernel
def t92950 : CertTree := (.branch false t130827 [(3,t130828),(6,t130829),(7,t130830),(8,t130831)])
theorem t92950_ok : checkTreeNode 12 85 11 [1,8,7,0,4,6,0,0,0,2,3] [] [] t92950 = true := by
  dsimp only [t92950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130827_ok,t130828_ok,t130829_ok,t130830_ok,t130831_ok]
  decide +kernel
def t92949 : CertTree := (.branch false t130822 [(2,t130823),(3,t130824),(6,t130825),(8,t130826)])
theorem t92949_ok : checkTreeNode 12 85 11 [1,7,0,0,4,6,0,9,0,2,3] [] [] t92949 = true := by
  dsimp only [t92949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130822_ok,t130823_ok,t130824_ok,t130825_ok,t130826_ok]
  decide +kernel
def t92948 : CertTree := (.branch false t130817 [(2,t130818),(3,t130819),(7,t130820),(8,t130821)])
theorem t92948_ok : checkTreeNode 12 85 11 [1,7,0,0,4,6,9,0,0,2,3] [] [] t92948 = true := by
  dsimp only [t92948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130817_ok,t130818_ok,t130819_ok,t130820_ok,t130821_ok]
  decide +kernel
def t92947 : CertTree := (.branch false t130812 [(2,t130813),(6,t130814),(7,t130815),(8,t130816)])
theorem t92947_ok : checkTreeNode 12 85 11 [1,7,0,9,4,6,0,0,0,2,3] [] [] t92947 = true := by
  dsimp only [t92947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130812_ok,t130813_ok,t130814_ok,t130815_ok,t130816_ok]
  decide +kernel
def t92946 : CertTree := (.branch false t130807 [(3,t130808),(6,t130809),(7,t130810),(8,t130811)])
theorem t92946_ok : checkTreeNode 12 85 11 [1,7,9,0,4,6,0,0,0,2,3] [] [] t92946 = true := by
  dsimp only [t92946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130807_ok,t130808_ok,t130809_ok,t130810_ok,t130811_ok]
  decide +kernel
def t56382 : CertTree := (.conflictDup 3 6 7 10)
theorem t56382_ok : checkTreeNode 12 85 10 [1,0,0,8,4,6,0,7,9,2,3] [] [] t56382 = true := by
  decide +kernel
def t56381 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56381_ok : checkTreeNode 12 85 10 [1,0,0,8,4,6,9,7,0,2,3] [] [] t56381 = true := by
  decide +kernel
def t56380 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56380_ok : checkTreeNode 12 85 10 [1,0,9,8,4,6,0,7,0,2,3] [] [] t56380 = true := by
  decide +kernel
def t56379 : CertTree := (.conflictDup 0 2 4 6)
theorem t56379_ok : checkTreeNode 12 85 10 [1,9,0,8,4,6,0,7,0,2,3] [] [] t56379 = true := by
  decide +kernel
def t56378 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56378_ok : checkTreeNode 12 85 10 [1,0,0,8,4,6,0,7,0,2,3] [9] [] t56378 = true := by
  decide +kernel
def t56377 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56377_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,0,7,9,2,3] [] [] t56377 = true := by
  decide +kernel
def t56376 : CertTree := (.advance 4 6 t92956)
theorem t56376_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,9,7,0,2,3] [] [] t56376 = true := by
  dsimp only [t56376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92956_ok]
  decide +kernel
def t56375 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56375_ok : checkTreeNode 12 85 10 [1,0,8,9,4,6,0,7,0,2,3] [] [] t56375 = true := by
  decide +kernel
def t56374 : CertTree := (.conflictDup 0 2 4 6)
theorem t56374_ok : checkTreeNode 12 85 10 [1,9,8,0,4,6,0,7,0,2,3] [] [] t56374 = true := by
  decide +kernel
def t56373 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56373_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,0,7,0,2,3] [9] [] t56373 = true := by
  decide +kernel
def t56372 : CertTree := (.advance 4 6 t92955)
theorem t56372_ok : checkTreeNode 12 85 10 [1,8,0,0,4,6,0,7,0,2,3] [] [] t56372 = true := by
  dsimp only [t56372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92955_ok]
  decide +kernel
def t56371 : CertTree := (.dual 10005 [(417,p 0x2e5a0e2d061682911c831a3082),(277,p 0x10840d10830a1082),(2639,p 0x421010840a1082)] [])
theorem t56371_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,7,0,9,2,3] [] [] t56371 = true := by
  decide +kernel
def t56370 : CertTree := (.advance 4 6 t92954)
theorem t56370_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,7,9,0,2,3] [] [] t56370 = true := by
  dsimp only [t56370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92954_ok]
  decide +kernel
def t56369 : CertTree := (.conflictDup 3 5 5 7)
theorem t56369_ok : checkTreeNode 12 85 10 [1,0,8,9,4,6,7,0,0,2,3] [] [] t56369 = true := by
  decide +kernel
def t56368 : CertTree := (.conflictDup 1 3 4 7)
theorem t56368_ok : checkTreeNode 12 85 10 [1,9,8,0,4,6,7,0,0,2,3] [] [] t56368 = true := by
  decide +kernel
def t56367 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56367_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,7,0,0,2,3] [9] [] t56367 = true := by
  decide +kernel
def t56366 : CertTree := (.advance 4 6 t92953)
theorem t56366_ok : checkTreeNode 12 85 10 [1,8,0,0,4,6,7,0,0,2,3] [] [] t56366 = true := by
  dsimp only [t56366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92953_ok]
  decide +kernel
def t56365 : CertTree := (.conflictDup 3 5 8 10)
theorem t56365_ok : checkTreeNode 12 85 10 [1,0,0,7,4,6,0,8,9,2,3] [] [] t56365 = true := by
  decide +kernel
def t56364 : CertTree := (.conflictDup 3 6 6 8)
theorem t56364_ok : checkTreeNode 12 85 10 [1,0,0,7,4,6,9,8,0,2,3] [] [] t56364 = true := by
  decide +kernel
def t56363 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56363_ok : checkTreeNode 12 85 10 [1,0,9,7,4,6,0,8,0,2,3] [] [] t56363 = true := by
  decide +kernel
def t56362 : CertTree := (.conflictDup 0 2 4 6)
theorem t56362_ok : checkTreeNode 12 85 10 [1,9,0,7,4,6,0,8,0,2,3] [] [] t56362 = true := by
  decide +kernel
def t56361 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56361_ok : checkTreeNode 12 85 10 [1,0,0,7,4,6,0,8,0,2,3] [9] [] t56361 = true := by
  decide +kernel
def t56360 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56360_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,0,8,9,2,3] [] [] t56360 = true := by
  decide +kernel
def t56359 : CertTree := (.advance 4 6 t92952)
theorem t56359_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,9,8,0,2,3] [] [] t56359 = true := by
  dsimp only [t56359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92952_ok]
  decide +kernel
def t56358 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56358_ok : checkTreeNode 12 85 10 [1,0,7,9,4,6,0,8,0,2,3] [] [] t56358 = true := by
  decide +kernel
def t56357 : CertTree := (.conflictDup 0 2 4 6)
theorem t56357_ok : checkTreeNode 12 85 10 [1,9,7,0,4,6,0,8,0,2,3] [] [] t56357 = true := by
  decide +kernel
def t56356 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56356_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,0,8,0,2,3] [9] [] t56356 = true := by
  decide +kernel
def t56355 : CertTree := (.conflictDup 5 7 8 11)
theorem t56355_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,8,0,9,2,3] [] [] t56355 = true := by
  decide +kernel
def t56354 : CertTree := (.advance 4 6 t92951)
theorem t56354_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,8,9,0,2,3] [] [] t56354 = true := by
  dsimp only [t56354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92951_ok]
  decide +kernel
def t56353 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56353_ok : checkTreeNode 12 85 10 [1,0,7,9,4,6,8,0,0,2,3] [] [] t56353 = true := by
  decide +kernel
def t56352 : CertTree := (.conflictDup 0 2 4 6)
theorem t56352_ok : checkTreeNode 12 85 10 [1,9,7,0,4,6,8,0,0,2,3] [] [] t56352 = true := by
  decide +kernel
def t56351 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56351_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,8,0,0,2,3] [9] [] t56351 = true := by
  decide +kernel
def t56350 : CertTree := (.advance 4 6 t92950)
theorem t56350_ok : checkTreeNode 12 85 10 [1,8,7,0,4,6,0,0,0,2,3] [] [] t56350 = true := by
  dsimp only [t56350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92950_ok]
  decide +kernel
def t56349 : CertTree := (.dual 4 [(1,p 0x88e738b1c318818c2),(1,p 0x111ce71218c6),(1,p 0x44739c2108),(1,p 0x2239ce)] [])
theorem t56349_ok : checkTreeNode 12 85 10 [1,7,0,0,4,6,0,0,9,2,3] [] [] t56349 = true := by
  decide +kernel
def t56348 : CertTree := (.advance 4 6 t92949)
theorem t56348_ok : checkTreeNode 12 85 10 [1,7,0,0,4,6,0,9,0,2,3] [] [] t56348 = true := by
  dsimp only [t56348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92949_ok]
  decide +kernel
def t56347 : CertTree := (.advance 4 6 t92948)
theorem t56347_ok : checkTreeNode 12 85 10 [1,7,0,0,4,6,9,0,0,2,3] [] [] t56347 = true := by
  dsimp only [t56347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92948_ok]
  decide +kernel
def t56346 : CertTree := (.advance 4 6 t92947)
theorem t56346_ok : checkTreeNode 12 85 10 [1,7,0,9,4,6,0,0,0,2,3] [] [] t56346 = true := by
  dsimp only [t56346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92947_ok]
  decide +kernel
def t56345 : CertTree := (.advance 4 6 t92946)
theorem t56345_ok : checkTreeNode 12 85 10 [1,7,9,0,4,6,0,0,0,2,3] [] [] t56345 = true := by
  dsimp only [t56345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92946_ok]
  decide +kernel
def t56344 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t56344_ok : checkTreeNode 12 85 10 [1,7,0,0,4,6,0,0,0,2,3] [9] [] t56344 = true := by
  decide +kernel
def t30167 : CertTree := (.conflictDup 4 6 8 10)
theorem t30167_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,0,7,8,2,3] [] [] t30167 = true := by
  decide +kernel
def t30166 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t30166_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,8,7,0,2,3] [] [] t30166 = true := by
  decide +kernel
def t30165 : CertTree := (.branch false t56378 [(1,t56379),(2,t56380),(6,t56381),(8,t56382)])
theorem t30165_ok : checkTreeNode 12 85 9 [1,0,0,8,4,6,0,7,0,2,3] [] [] t30165 = true := by
  dsimp only [t30165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56378_ok,t56379_ok,t56380_ok,t56381_ok,t56382_ok]
  decide +kernel
def t30164 : CertTree := (.branch false t56373 [(1,t56374),(3,t56375),(6,t56376),(8,t56377)])
theorem t30164_ok : checkTreeNode 12 85 9 [1,0,8,0,4,6,0,7,0,2,3] [] [] t30164 = true := by
  dsimp only [t30164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56373_ok,t56374_ok,t56375_ok,t56376_ok,t56377_ok]
  decide +kernel
def t30163 : CertTree := (.advance 0 2 t56372)
theorem t30163_ok : checkTreeNode 12 85 9 [1,8,0,0,4,6,0,7,0,2,3] [] [] t30163 = true := by
  dsimp only [t30163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56372_ok]
  decide +kernel
def t30162 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t30162_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,0,7,0,2,3] [8] [] t30162 = true := by
  decide +kernel
def t30161 : CertTree := (.conflictDup 5 7 8 11)
theorem t30161_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,7,0,8,2,3] [] [] t30161 = true := by
  decide +kernel
def t30160 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t30160_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,7,8,0,2,3] [] [] t30160 = true := by
  decide +kernel
def t30159 : CertTree := (.dual 10003 [(385,p 0xbae5a0e210610828841079a3082),(128,p 0xbae5a0e21061082884107962882),(1795,p 0x1744841c48a1082),(769,p 0x21080a1082)] [])
theorem t30159_ok : checkTreeNode 12 85 9 [1,0,0,8,4,6,7,0,0,2,3] [] [] t30159 = true := by
  decide +kernel
def t30158 : CertTree := (.branch false t56367 [(1,t56368),(3,t56369),(7,t56370),(8,t56371)])
theorem t30158_ok : checkTreeNode 12 85 9 [1,0,8,0,4,6,7,0,0,2,3] [] [] t30158 = true := by
  dsimp only [t30158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56367_ok,t56368_ok,t56369_ok,t56370_ok,t56371_ok]
  decide +kernel
def t30157 : CertTree := (.advance 0 2 t56366)
theorem t30157_ok : checkTreeNode 12 85 9 [1,8,0,0,4,6,7,0,0,2,3] [] [] t30157 = true := by
  dsimp only [t30157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56366_ok]
  decide +kernel
def t30156 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t30156_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,7,0,0,2,3] [8] [] t30156 = true := by
  decide +kernel
def t30155 : CertTree := (.conflictDup 4 6 8 10)
theorem t30155_ok : checkTreeNode 12 85 9 [1,0,0,7,4,6,0,0,8,2,3] [] [] t30155 = true := by
  decide +kernel
def t30154 : CertTree := (.branch false t56361 [(1,t56362),(2,t56363),(6,t56364),(8,t56365)])
theorem t30154_ok : checkTreeNode 12 85 9 [1,0,0,7,4,6,0,8,0,2,3] [] [] t30154 = true := by
  dsimp only [t30154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56361_ok,t56362_ok,t56363_ok,t56364_ok,t56365_ok]
  decide +kernel
def t30153 : CertTree := (.dual 10003 [(385,p 0xbae5a0e210610828841079a3082),(128,p 0xbae5a0e21061082884107962882),(1795,p 0x1744841c48a1082),(769,p 0x21080a1082)] [])
theorem t30153_ok : checkTreeNode 12 85 9 [1,0,0,7,4,6,8,0,0,2,3] [] [] t30153 = true := by
  decide +kernel
def t30152 : CertTree := (.dual 9999 [(306,p 0xbaeb96730839441c81ce31a3082),(102,p 0x5d74c839839ca1ce4162082),(816,p 0x2eba241cc1ce5122082),(103,p 0x1744f1ce60a1082),(408,p 0x4a521ce70a1082),(153,p 0xa1082)] [])
theorem t30152_ok : checkTreeNode 12 85 9 [1,0,8,7,4,6,0,0,0,2,3] [] [] t30152 = true := by
  decide +kernel
def t30151 : CertTree := (.dual 1 [(1,p 0x1344739c18c6)] [])
theorem t30151_ok : checkTreeNode 12 85 9 [1,8,0,7,4,6,0,0,0,2,3] [] [] t30151 = true := by
  decide +kernel
def t30150 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t30150_ok : checkTreeNode 12 85 9 [1,0,0,7,4,6,0,0,0,2,3] [8] [] t30150 = true := by
  decide +kernel
def t30149 : CertTree := (.conflictDup 4 6 8 10)
theorem t30149_ok : checkTreeNode 12 85 9 [1,0,7,0,4,6,0,0,8,2,3] [] [] t30149 = true := by
  decide +kernel
def t30148 : CertTree := (.branch false t56356 [(1,t56357),(3,t56358),(6,t56359),(8,t56360)])
theorem t30148_ok : checkTreeNode 12 85 9 [1,0,7,0,4,6,0,8,0,2,3] [] [] t30148 = true := by
  dsimp only [t30148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56356_ok,t56357_ok,t56358_ok,t56359_ok,t56360_ok]
  decide +kernel
def t30147 : CertTree := (.branch false t56351 [(1,t56352),(3,t56353),(7,t56354),(8,t56355)])
theorem t30147_ok : checkTreeNode 12 85 9 [1,0,7,0,4,6,8,0,0,2,3] [] [] t30147 = true := by
  dsimp only [t30147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56351_ok,t56352_ok,t56353_ok,t56354_ok,t56355_ok]
  decide +kernel
def t30146 : CertTree := (.dual 10000 [(769,p 0x2eba641cc20e5122082),(385,p 0x2eba241cc1ce5122082),(384,p 0x2e8a241cc1ce50e1882),(385,p 0x1744f1ce60e1882)] [])
theorem t30146_ok : checkTreeNode 12 85 9 [1,0,7,8,4,6,0,0,0,2,3] [] [] t30146 = true := by
  decide +kernel
def t30145 : CertTree := (.advance 0 2 t56350)
theorem t30145_ok : checkTreeNode 12 85 9 [1,8,7,0,4,6,0,0,0,2,3] [] [] t30145 = true := by
  dsimp only [t30145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56350_ok]
  decide +kernel
def t30144 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t30144_ok : checkTreeNode 12 85 9 [1,0,7,0,4,6,0,0,0,2,3] [8] [] t30144 = true := by
  decide +kernel
def t30143 : CertTree := (.branch false t56344 [(2,t56345),(3,t56346),(6,t56347),(7,t56348),(8,t56349)])
theorem t30143_ok : checkTreeNode 12 85 9 [1,7,0,0,4,6,0,0,0,2,3] [] [] t30143 = true := by
  dsimp only [t30143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56344_ok,t56345_ok,t56346_ok,t56347_ok,t56348_ok,t56349_ok]
  decide +kernel
def t15270 : CertTree := (.dual 10001 [(303,p 0xbae59cc2ce51e79a3082),(606,p 0xba239cc1ce51a58e1882),(152,p 0x89e39cc1ce51a58e1882),(1969,p 0x111ce71238a1082)] [])
theorem t15270_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,0,7,2,3] [] [] t15270 = true := by
  decide +kernel
def t15269 : CertTree := (.branch false t30162 [(1,t30163),(2,t30164),(3,t30165),(6,t30166),(8,t30167)])
theorem t15269_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,7,0,2,3] [] [] t15269 = true := by
  dsimp only [t15269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30162_ok,t30163_ok,t30164_ok,t30165_ok,t30166_ok,t30167_ok]
  decide +kernel
def t15268 : CertTree := (.branch false t30156 [(1,t30157),(2,t30158),(3,t30159),(7,t30160),(8,t30161)])
theorem t15268_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,7,0,0,2,3] [] [] t15268 = true := by
  dsimp only [t15268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30156_ok,t30157_ok,t30158_ok,t30159_ok,t30160_ok,t30161_ok]
  decide +kernel
def t15267 : CertTree := (.branch false t30150 [(1,t30151),(2,t30152),(6,t30153),(7,t30154),(8,t30155)])
theorem t15267_ok : checkTreeNode 12 85 8 [1,0,0,7,4,6,0,0,0,2,3] [] [] t15267 = true := by
  dsimp only [t15267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30150_ok,t30151_ok,t30152_ok,t30153_ok,t30154_ok,t30155_ok]
  decide +kernel
def t15266 : CertTree := (.branch false t30144 [(1,t30145),(3,t30146),(6,t30147),(7,t30148),(8,t30149)])
theorem t15266_ok : checkTreeNode 12 85 8 [1,0,7,0,4,6,0,0,0,2,3] [] [] t15266 = true := by
  dsimp only [t15266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30144_ok,t30145_ok,t30146_ok,t30147_ok,t30148_ok,t30149_ok]
  decide +kernel
def t15265 : CertTree := (.advance 0 2 t30143)
theorem t15265_ok : checkTreeNode 12 85 8 [1,7,0,0,4,6,0,0,0,2,3] [] [] t15265 = true := by
  dsimp only [t15265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30143_ok]
  decide +kernel
def t15264 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t15264_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,0,0,2,3] [7] [] t15264 = true := by
  decide +kernel
def t7165 : CertTree := (.branch false t15264 [(1,t15265),(2,t15266),(3,t15267),(6,t15268),(7,t15269),(8,t15270)])
theorem t7165_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,0,0,0,2,3] [] [] t7165 = true := by
  dsimp only [t7165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15264_ok,t15265_ok,t15266_ok,t15267_ok,t15268_ok,t15269_ok,t15270_ok]
  decide +kernel
end Pure12L85
