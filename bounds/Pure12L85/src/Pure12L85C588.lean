import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205127 : CertTree := (.conflictDup 5 7 9 11)
theorem t205127_ok : checkTreeNode 12 85 15 [1,4,8,0,3,6,10,11,7,14,2] [] [] t205127 = true := by
  decide +kernel
def t205126 : CertTree := (.conflictDup 0 4 5 8)
theorem t205126_ok : checkTreeNode 12 85 15 [1,4,8,14,3,6,10,11,7,0,2] [] [] t205126 = true := by
  decide +kernel
def t205125 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t205125_ok : checkTreeNode 12 85 15 [1,4,8,0,3,6,10,11,7,0,2] [14] [] t205125 = true := by
  decide +kernel
def t205124 : CertTree := (.conflictDup 3 6 7 9)
theorem t205124_ok : checkTreeNode 12 85 15 [1,4,0,14,3,6,7,11,12,8,2] [] [] t205124 = true := by
  decide +kernel
def t205123 : CertTree := (.conflictDup 1 3 6 8)
theorem t205123_ok : checkTreeNode 12 85 15 [1,4,14,0,3,6,7,11,12,8,2] [] [] t205123 = true := by
  decide +kernel
def t205122 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t205122_ok : checkTreeNode 12 85 15 [1,4,0,0,3,6,7,11,12,8,2] [14] [] t205122 = true := by
  decide +kernel
def t194330 : CertTree := (.conflictDup 5 7 7 9)
theorem t194330_ok : checkTreeNode 12 85 14 [1,4,0,11,3,6,13,12,7,8,2] [] [] t194330 = true := by
  decide +kernel
def t194329 : CertTree := (.conflictDup 1 3 8 11)
theorem t194329_ok : checkTreeNode 12 85 14 [1,4,13,11,3,6,0,12,7,8,2] [] [] t194329 = true := by
  decide +kernel
def t194328 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194328_ok : checkTreeNode 12 85 14 [1,4,0,11,3,6,0,12,7,8,2] [13] [] t194328 = true := by
  decide +kernel
def t194327 : CertTree := (.conflictDup 3 6 7 9)
theorem t194327_ok : checkTreeNode 12 85 14 [1,4,0,11,3,6,12,13,7,8,2] [] [] t194327 = true := by
  decide +kernel
def t194326 : CertTree := (.conflictDup 1 3 8 11)
theorem t194326_ok : checkTreeNode 12 85 14 [1,4,13,11,3,6,12,0,7,8,2] [] [] t194326 = true := by
  decide +kernel
def t194325 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t194325_ok : checkTreeNode 12 85 14 [1,4,0,11,3,6,12,0,7,8,2] [13] [] t194325 = true := by
  decide +kernel
def t194324 : CertTree := (.conflictDup 5 7 8 11)
theorem t194324_ok : checkTreeNode 12 85 14 [1,4,0,11,3,6,13,8,7,10,2] [] [] t194324 = true := by
  decide +kernel
def t194323 : CertTree := (.conflictDup 1 3 8 10)
theorem t194323_ok : checkTreeNode 12 85 14 [1,4,13,11,3,6,0,8,7,10,2] [] [] t194323 = true := by
  decide +kernel
def t194322 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194322_ok : checkTreeNode 12 85 14 [1,4,0,11,3,6,0,8,7,10,2] [13] [] t194322 = true := by
  decide +kernel
def t194321 : CertTree := (.branch false t205125 [(3,t205126),(9,t205127)])
theorem t194321_ok : checkTreeNode 12 85 14 [1,4,8,0,3,6,10,11,7,0,2] [] [] t194321 = true := by
  dsimp only [t194321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205125_ok,t205126_ok,t205127_ok]
  decide +kernel
def t194320 : CertTree := (.conflictDup 5 7 8 10)
theorem t194320_ok : checkTreeNode 12 85 14 [1,4,12,0,3,6,13,7,11,8,2] [] [] t194320 = true := by
  decide +kernel
def t194319 : CertTree := (.conflictDup 2 5 7 11)
theorem t194319_ok : checkTreeNode 12 85 14 [1,4,12,13,3,6,0,7,11,8,2] [] [] t194319 = true := by
  decide +kernel
def t194318 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194318_ok : checkTreeNode 12 85 14 [1,4,12,0,3,6,0,7,11,8,2] [13] [] t194318 = true := by
  decide +kernel
def t194317 : CertTree := (.conflictDup 3 6 8 10)
theorem t194317_ok : checkTreeNode 12 85 14 [1,4,0,12,3,6,11,7,13,8,2] [] [] t194317 = true := by
  decide +kernel
def t194316 : CertTree := (.conflictDup 0 3 6 8)
theorem t194316_ok : checkTreeNode 12 85 14 [1,4,13,12,3,6,11,7,0,8,2] [] [] t194316 = true := by
  decide +kernel
def t194315 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194315_ok : checkTreeNode 12 85 14 [1,4,0,12,3,6,11,7,0,8,2] [13] [] t194315 = true := by
  decide +kernel
def t194314 : CertTree := (.conflictDup 4 7 8 10)
theorem t194314_ok : checkTreeNode 12 85 14 [1,4,0,11,3,6,12,7,13,8,2] [] [] t194314 = true := by
  decide +kernel
def t194313 : CertTree := (.conflictDup 0 3 5 7)
theorem t194313_ok : checkTreeNode 12 85 14 [1,4,13,11,3,6,12,7,0,8,2] [] [] t194313 = true := by
  decide +kernel
def t194312 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194312_ok : checkTreeNode 12 85 14 [1,4,0,11,3,6,12,7,0,8,2] [13] [] t194312 = true := by
  decide +kernel
def t194311 : CertTree := (.conflictDup 4 7 8 11)
theorem t194311_ok : checkTreeNode 12 85 14 [1,4,11,0,3,6,13,7,12,8,2] [] [] t194311 = true := by
  decide +kernel
def t194310 : CertTree := (.conflictDup 3 6 8 11)
theorem t194310_ok : checkTreeNode 12 85 14 [1,4,11,13,3,6,0,7,12,8,2] [] [] t194310 = true := by
  decide +kernel
def t194309 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194309_ok : checkTreeNode 12 85 14 [1,4,11,0,3,6,0,7,12,8,2] [13] [] t194309 = true := by
  decide +kernel
def t194308 : CertTree := (.conflictDup 4 7 8 10)
theorem t194308_ok : checkTreeNode 12 85 14 [1,4,11,0,3,6,12,7,13,8,2] [] [] t194308 = true := by
  decide +kernel
def t194307 : CertTree := (.conflictDup 1 4 4 8)
theorem t194307_ok : checkTreeNode 12 85 14 [1,4,11,13,3,6,12,7,0,8,2] [] [] t194307 = true := by
  decide +kernel
def t194306 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194306_ok : checkTreeNode 12 85 14 [1,4,11,0,3,6,12,7,0,8,2] [13] [] t194306 = true := by
  decide +kernel
def t194305 : CertTree := (.branch false t205122 [(2,t205123),(3,t205124)])
theorem t194305_ok : checkTreeNode 12 85 14 [1,4,0,0,3,6,7,11,12,8,2] [] [] t194305 = true := by
  dsimp only [t194305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205122_ok,t205123_ok,t205124_ok]
  decide +kernel
def t172697 : CertTree := (.conflictDup 5 7 7 9)
theorem t172697_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,12,11,7,8,2] [] [] t172697 = true := by
  decide +kernel
def t172696 : CertTree := (.conflictDup 3 5 8 10)
theorem t172696_ok : checkTreeNode 12 85 13 [1,4,0,12,3,6,0,11,7,8,2] [] [] t172696 = true := by
  decide +kernel
def t172695 : CertTree := (.conflictDup 0 3 8 11)
theorem t172695_ok : checkTreeNode 12 85 13 [1,4,12,0,3,6,0,11,7,8,2] [] [] t172695 = true := by
  decide +kernel
def t172694 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172694_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,0,11,7,8,2] [12] [] t172694 = true := by
  decide +kernel
def t172693 : CertTree := (.branch false t194328 [(2,t194329),(6,t194330)])
theorem t172693_ok : checkTreeNode 12 85 13 [1,4,0,11,3,6,0,12,7,8,2] [] [] t172693 = true := by
  dsimp only [t172693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194328_ok,t194329_ok,t194330_ok]
  decide +kernel
def t172692 : CertTree := (.branch false t194325 [(2,t194326),(7,t194327)])
theorem t172692_ok : checkTreeNode 12 85 13 [1,4,0,11,3,6,12,0,7,8,2] [] [] t172692 = true := by
  dsimp only [t172692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194325_ok,t194326_ok,t194327_ok]
  decide +kernel
def t172691 : CertTree := (.conflictDup 0 3 8 11)
theorem t172691_ok : checkTreeNode 12 85 13 [1,4,12,11,3,6,0,0,7,8,2] [] [] t172691 = true := by
  decide +kernel
def t172690 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t172690_ok : checkTreeNode 12 85 13 [1,4,0,11,3,6,0,0,7,8,2] [12] [] t172690 = true := by
  decide +kernel
def t172689 : CertTree := (.branch false t194322 [(2,t194323),(6,t194324)])
theorem t172689_ok : checkTreeNode 12 85 13 [1,4,0,11,3,6,0,8,7,10,2] [] [] t172689 = true := by
  dsimp only [t172689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194322_ok,t194323_ok,t194324_ok]
  decide +kernel
def t172688 : CertTree := (.advance 0 3 t194321)
theorem t172688_ok : checkTreeNode 12 85 13 [1,4,8,0,3,6,10,11,7,0,2] [] [] t172688 = true := by
  dsimp only [t172688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194321_ok]
  decide +kernel
def t172687 : CertTree := (.conflictDup 4 7 8 11)
theorem t172687_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,12,7,11,8,2] [] [] t172687 = true := by
  decide +kernel
def t172686 : CertTree := (.conflictDup 3 6 8 11)
theorem t172686_ok : checkTreeNode 12 85 13 [1,4,0,12,3,6,0,7,11,8,2] [] [] t172686 = true := by
  decide +kernel
def t172685 : CertTree := (.branch false t194318 [(3,t194319),(6,t194320)])
theorem t172685_ok : checkTreeNode 12 85 13 [1,4,12,0,3,6,0,7,11,8,2] [] [] t172685 = true := by
  dsimp only [t172685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194318_ok,t194319_ok,t194320_ok]
  decide +kernel
def t172684 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172684_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,0,7,11,8,2] [12] [] t172684 = true := by
  decide +kernel
def t172683 : CertTree := (.conflictDup 4 7 8 10)
theorem t172683_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,11,7,12,8,2] [] [] t172683 = true := by
  decide +kernel
def t172682 : CertTree := (.branch false t194315 [(2,t194316),(8,t194317)])
theorem t172682_ok : checkTreeNode 12 85 13 [1,4,0,12,3,6,11,7,0,8,2] [] [] t172682 = true := by
  dsimp only [t172682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194315_ok,t194316_ok,t194317_ok]
  decide +kernel
def t172681 : CertTree := (.conflictDup 0 3 5 7)
theorem t172681_ok : checkTreeNode 12 85 13 [1,4,12,0,3,6,11,7,0,8,2] [] [] t172681 = true := by
  decide +kernel
def t172680 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t172680_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,11,7,0,8,2] [12] [] t172680 = true := by
  decide +kernel
def t172679 : CertTree := (.conflictDup 3 6 8 10)
theorem t172679_ok : checkTreeNode 12 85 13 [1,4,0,11,3,6,0,7,12,8,2] [] [] t172679 = true := by
  decide +kernel
def t172678 : CertTree := (.branch false t194312 [(2,t194313),(8,t194314)])
theorem t172678_ok : checkTreeNode 12 85 13 [1,4,0,11,3,6,12,7,0,8,2] [] [] t172678 = true := by
  dsimp only [t172678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194312_ok,t194313_ok,t194314_ok]
  decide +kernel
def t172677 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t172677_ok : checkTreeNode 12 85 13 [1,4,12,11,3,6,0,7,0,8,2] [] [] t172677 = true := by
  decide +kernel
def t172676 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172676_ok : checkTreeNode 12 85 13 [1,4,0,11,3,6,0,7,0,8,2] [12] [] t172676 = true := by
  decide +kernel
def t172675 : CertTree := (.branch false t194309 [(3,t194310),(6,t194311)])
theorem t172675_ok : checkTreeNode 12 85 13 [1,4,11,0,3,6,0,7,12,8,2] [] [] t172675 = true := by
  dsimp only [t172675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194309_ok,t194310_ok,t194311_ok]
  decide +kernel
def t172674 : CertTree := (.branch false t194306 [(3,t194307),(8,t194308)])
theorem t172674_ok : checkTreeNode 12 85 13 [1,4,11,0,3,6,12,7,0,8,2] [] [] t172674 = true := by
  dsimp only [t172674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194306_ok,t194307_ok,t194308_ok]
  decide +kernel
def t172673 : CertTree := (.conflictDup 1 3 3 5)
theorem t172673_ok : checkTreeNode 12 85 13 [1,4,11,12,3,6,0,7,0,8,2] [] [] t172673 = true := by
  decide +kernel
def t172672 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t172672_ok : checkTreeNode 12 85 13 [1,4,11,0,3,6,0,7,0,8,2] [12] [] t172672 = true := by
  decide +kernel
def t172671 : CertTree := (.conflictDup 6 8 8 10)
theorem t172671_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,7,12,11,8,2] [] [] t172671 = true := by
  decide +kernel
def t172670 : CertTree := (.conflictDup 3 6 8 11)
theorem t172670_ok : checkTreeNode 12 85 13 [1,4,0,12,3,6,7,0,11,8,2] [] [] t172670 = true := by
  decide +kernel
def t172669 : CertTree := (.conflictDup 1 3 4 7)
theorem t172669_ok : checkTreeNode 12 85 13 [1,4,12,0,3,6,7,0,11,8,2] [] [] t172669 = true := by
  decide +kernel
def t172668 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t172668_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,7,0,11,8,2] [12] [] t172668 = true := by
  decide +kernel
def t172667 : CertTree := (.advance 5 7 t194305)
theorem t172667_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,7,11,12,8,2] [] [] t172667 = true := by
  dsimp only [t172667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194305_ok]
  decide +kernel
def t172666 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t172666_ok : checkTreeNode 12 85 13 [1,4,0,12,3,6,7,11,0,8,2] [] [] t172666 = true := by
  decide +kernel
def t172665 : CertTree := (.conflictDup 1 3 4 7)
theorem t172665_ok : checkTreeNode 12 85 13 [1,4,12,0,3,6,7,11,0,8,2] [] [] t172665 = true := by
  decide +kernel
def t172664 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t172664_ok : checkTreeNode 12 85 13 [1,4,0,0,3,6,7,11,0,8,2] [12] [] t172664 = true := by
  decide +kernel
def t138401 : CertTree := (.branch false t172694 [(2,t172695),(3,t172696),(6,t172697)])
theorem t138401_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,0,11,7,8,2] [] [] t138401 = true := by
  dsimp only [t138401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172694_ok,t172695_ok,t172696_ok,t172697_ok]
  decide +kernel
def t138400 : CertTree := (.conflictDup 5 7 8 11)
theorem t138400_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,11,0,7,8,2] [] [] t138400 = true := by
  decide +kernel
def t138399 : CertTree := (.branch false t172690 [(2,t172691),(6,t172692),(7,t172693)])
theorem t138399_ok : checkTreeNode 12 85 12 [1,4,0,11,3,6,0,0,7,8,2] [] [] t138399 = true := by
  dsimp only [t138399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172690_ok,t172691_ok,t172692_ok,t172693_ok]
  decide +kernel
def t138398 : CertTree := (.conflictDup 1 3 8 10)
theorem t138398_ok : checkTreeNode 12 85 12 [1,4,11,0,3,6,0,0,7,8,2] [] [] t138398 = true := by
  decide +kernel
def t138397 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t138397_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,0,0,7,8,2] [11] [] t138397 = true := by
  decide +kernel
def t138396 : CertTree := (.conflictDup 6 8 8 11)
theorem t138396_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,11,8,7,10,2] [] [] t138396 = true := by
  decide +kernel
def t138395 : CertTree := (.advance 9 11 t172689)
theorem t138395_ok : checkTreeNode 12 85 12 [1,4,0,11,3,6,0,8,7,10,2] [] [] t138395 = true := by
  dsimp only [t138395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172689_ok]
  decide +kernel
def t138394 : CertTree := (.conflictDup 1 3 7 9)
theorem t138394_ok : checkTreeNode 12 85 12 [1,4,11,0,3,6,0,8,7,10,2] [] [] t138394 = true := by
  decide +kernel
def t138393 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138393_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,0,8,7,10,2] [11] [] t138393 = true := by
  decide +kernel
def t138392 : CertTree := (.conflictDup 6 8 8 10)
theorem t138392_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,10,8,7,11,2] [] [] t138392 = true := by
  decide +kernel
def t138391 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t138391_ok : checkTreeNode 12 85 12 [1,4,0,11,3,6,10,8,7,0,2] [] [] t138391 = true := by
  decide +kernel
def t138390 : CertTree := (.conflictDup 1 3 7 9)
theorem t138390_ok : checkTreeNode 12 85 12 [1,4,11,0,3,6,10,8,7,0,2] [] [] t138390 = true := by
  decide +kernel
def t138389 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t138389_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,10,8,7,0,2] [11] [] t138389 = true := by
  decide +kernel
def t138388 : CertTree := (.conflictDup 3 5 9 11)
theorem t138388_ok : checkTreeNode 12 85 12 [1,4,0,10,3,6,0,8,7,11,2] [] [] t138388 = true := by
  decide +kernel
def t138387 : CertTree := (.conflictDup 3 6 6 8)
theorem t138387_ok : checkTreeNode 12 85 12 [1,4,0,10,3,6,11,8,7,0,2] [] [] t138387 = true := by
  decide +kernel
def t138386 : CertTree := (.conflictDup 1 3 7 9)
theorem t138386_ok : checkTreeNode 12 85 12 [1,4,11,10,3,6,0,8,7,0,2] [] [] t138386 = true := by
  decide +kernel
def t138385 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t138385_ok : checkTreeNode 12 85 12 [1,4,0,10,3,6,0,8,7,0,2] [11] [] t138385 = true := by
  decide +kernel
def t138384 : CertTree := (.conflictDup 3 5 9 11)
theorem t138384_ok : checkTreeNode 12 85 12 [1,4,0,10,3,6,8,0,7,11,2] [] [] t138384 = true := by
  decide +kernel
def t138383 : CertTree := (.conflictDup 3 6 6 8)
theorem t138383_ok : checkTreeNode 12 85 12 [1,4,0,10,3,6,8,11,7,0,2] [] [] t138383 = true := by
  decide +kernel
def t138382 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t138382_ok : checkTreeNode 12 85 12 [1,4,11,10,3,6,8,0,7,0,2] [] [] t138382 = true := by
  decide +kernel
def t138381 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t138381_ok : checkTreeNode 12 85 12 [1,4,0,10,3,6,8,0,7,0,2] [11] [] t138381 = true := by
  decide +kernel
def t138380 : CertTree := (.conflictDup 0 3 9 11)
theorem t138380_ok : checkTreeNode 12 85 12 [1,4,8,0,3,6,0,10,7,11,2] [] [] t138380 = true := by
  decide +kernel
def t138379 : CertTree := (.conflictDup 5 7 7 9)
theorem t138379_ok : checkTreeNode 12 85 12 [1,4,8,0,3,6,11,10,7,0,2] [] [] t138379 = true := by
  decide +kernel
def t138378 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138378_ok : checkTreeNode 12 85 12 [1,4,8,11,3,6,0,10,7,0,2] [] [] t138378 = true := by
  decide +kernel
def t138377 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138377_ok : checkTreeNode 12 85 12 [1,4,8,0,3,6,0,10,7,0,2] [11] [] t138377 = true := by
  decide +kernel
def t138376 : CertTree := (.conflictDup 0 3 9 11)
theorem t138376_ok : checkTreeNode 12 85 12 [1,4,8,0,3,6,10,0,7,11,2] [] [] t138376 = true := by
  decide +kernel
def t138375 : CertTree := (.advance 1 3 t172688)
theorem t138375_ok : checkTreeNode 12 85 12 [1,4,8,0,3,6,10,11,7,0,2] [] [] t138375 = true := by
  dsimp only [t138375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172688_ok]
  decide +kernel
def t138374 : CertTree := (.conflictDup 2 4 4 7)
theorem t138374_ok : checkTreeNode 12 85 12 [1,4,8,11,3,6,10,0,7,0,2] [] [] t138374 = true := by
  decide +kernel
def t138373 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t138373_ok : checkTreeNode 12 85 12 [1,4,8,0,3,6,10,0,7,0,2] [11] [] t138373 = true := by
  decide +kernel
def t138372 : CertTree := (.branch false t172684 [(2,t172685),(3,t172686),(6,t172687)])
theorem t138372_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,0,7,11,8,2] [] [] t138372 = true := by
  dsimp only [t138372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172684_ok,t172685_ok,t172686_ok,t172687_ok]
  decide +kernel
def t138371 : CertTree := (.branch false t172680 [(2,t172681),(3,t172682),(8,t172683)])
theorem t138371_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,11,7,0,8,2] [] [] t138371 = true := by
  dsimp only [t138371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172680_ok,t172681_ok,t172682_ok,t172683_ok]
  decide +kernel
def t138370 : CertTree := (.branch false t172676 [(2,t172677),(6,t172678),(8,t172679)])
theorem t138370_ok : checkTreeNode 12 85 12 [1,4,0,11,3,6,0,7,0,8,2] [] [] t138370 = true := by
  dsimp only [t138370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172676_ok,t172677_ok,t172678_ok,t172679_ok]
  decide +kernel
def t138369 : CertTree := (.branch false t172672 [(3,t172673),(6,t172674),(8,t172675)])
theorem t138369_ok : checkTreeNode 12 85 12 [1,4,11,0,3,6,0,7,0,8,2] [] [] t138369 = true := by
  dsimp only [t138369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172672_ok,t172673_ok,t172674_ok,t172675_ok]
  decide +kernel
def t138368 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138368_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,0,7,0,8,2] [11] [] t138368 = true := by
  decide +kernel
def t138367 : CertTree := (.conflictDup 4 7 8 11)
theorem t138367_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,11,7,8,10,2] [] [] t138367 = true := by
  decide +kernel
def t138366 : CertTree := (.conflictDup 3 6 8 11)
theorem t138366_ok : checkTreeNode 12 85 12 [1,4,0,11,3,6,0,7,8,10,2] [] [] t138366 = true := by
  decide +kernel
def t138365 : CertTree := (.conflictDup 1 3 7 9)
theorem t138365_ok : checkTreeNode 12 85 12 [1,4,11,0,3,6,0,7,8,10,2] [] [] t138365 = true := by
  decide +kernel
def t138364 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138364_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,0,7,8,10,2] [11] [] t138364 = true := by
  decide +kernel
def t138363 : CertTree := (.conflictDup 4 7 8 10)
theorem t138363_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,10,7,8,11,2] [] [] t138363 = true := by
  decide +kernel
def t138362 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t138362_ok : checkTreeNode 12 85 12 [1,4,0,11,3,6,10,7,8,0,2] [] [] t138362 = true := by
  decide +kernel
def t138361 : CertTree := (.conflictDup 1 3 7 9)
theorem t138361_ok : checkTreeNode 12 85 12 [1,4,11,0,3,6,10,7,8,0,2] [] [] t138361 = true := by
  decide +kernel
def t138360 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t138360_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,10,7,8,0,2] [11] [] t138360 = true := by
  decide +kernel
def t138359 : CertTree := (.conflictDup 3 5 9 11)
theorem t138359_ok : checkTreeNode 12 85 12 [1,4,0,10,3,6,0,7,8,11,2] [] [] t138359 = true := by
  decide +kernel
def t138358 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t138358_ok : checkTreeNode 12 85 12 [1,4,0,10,3,6,11,7,8,0,2] [] [] t138358 = true := by
  decide +kernel
def t138357 : CertTree := (.conflictDup 1 3 7 9)
theorem t138357_ok : checkTreeNode 12 85 12 [1,4,11,10,3,6,0,7,8,0,2] [] [] t138357 = true := by
  decide +kernel
def t138356 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t138356_ok : checkTreeNode 12 85 12 [1,4,0,10,3,6,0,7,8,0,2] [11] [] t138356 = true := by
  decide +kernel
def t138355 : CertTree := (.conflictDup 5 8 8 10)
theorem t138355_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,8,7,11,10,2] [] [] t138355 = true := by
  decide +kernel
def t138354 : CertTree := (.conflictDup 3 5 5 7)
theorem t138354_ok : checkTreeNode 12 85 12 [1,4,0,11,3,6,8,7,0,10,2] [] [] t138354 = true := by
  decide +kernel
def t138353 : CertTree := (.conflictDup 1 3 6 8)
theorem t138353_ok : checkTreeNode 12 85 12 [1,4,11,0,3,6,8,7,0,10,2] [] [] t138353 = true := by
  decide +kernel
def t138352 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t138352_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,8,7,0,10,2] [11] [] t138352 = true := by
  decide +kernel
def t138351 : CertTree := (.conflictDup 0 3 9 11)
theorem t138351_ok : checkTreeNode 12 85 12 [1,4,8,0,3,6,0,7,10,11,2] [] [] t138351 = true := by
  decide +kernel
def t138350 : CertTree := (.conflictDup 5 7 7 9)
theorem t138350_ok : checkTreeNode 12 85 12 [1,4,8,0,3,6,11,7,10,0,2] [] [] t138350 = true := by
  decide +kernel
def t138349 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138349_ok : checkTreeNode 12 85 12 [1,4,8,11,3,6,0,7,10,0,2] [] [] t138349 = true := by
  decide +kernel
def t138348 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138348_ok : checkTreeNode 12 85 12 [1,4,8,0,3,6,0,7,10,0,2] [11] [] t138348 = true := by
  decide +kernel
def t138347 : CertTree := (.branch false t172668 [(2,t172669),(3,t172670),(7,t172671)])
theorem t138347_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,7,0,11,8,2] [] [] t138347 = true := by
  dsimp only [t138347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172668_ok,t172669_ok,t172670_ok,t172671_ok]
  decide +kernel
def t138346 : CertTree := (.branch false t172664 [(2,t172665),(3,t172666),(8,t172667)])
theorem t138346_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,7,11,0,8,2] [] [] t138346 = true := by
  dsimp only [t138346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172664_ok,t172665_ok,t172666_ok,t172667_ok]
  decide +kernel
def t138345 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t138345_ok : checkTreeNode 12 85 12 [1,4,0,11,3,6,7,0,0,8,2] [] [] t138345 = true := by
  decide +kernel
def t138344 : CertTree := (.conflictDup 0 3 4 7)
theorem t138344_ok : checkTreeNode 12 85 12 [1,4,11,0,3,6,7,0,0,8,2] [] [] t138344 = true := by
  decide +kernel
def t138343 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t138343_ok : checkTreeNode 12 85 12 [1,4,0,0,3,6,7,0,0,8,2] [11] [] t138343 = true := by
  decide +kernel
def t138342 : CertTree := (.conflictDup 5 7 9 11)
theorem t138342_ok : checkTreeNode 12 85 12 [1,4,10,0,3,6,7,0,8,11,2] [] [] t138342 = true := by
  decide +kernel
def t138341 : CertTree := (.dual 9998 [(714,p 0x172d4916a40b51c78c41852082902),(2143,p 0xb5282108)] [])
theorem t138341_ok : checkTreeNode 12 85 12 [1,4,10,0,3,6,7,11,8,0,2] [] [] t138341 = true := by
  decide +kernel
def t138340 : CertTree := (.conflictDup 1 3 3 5)
theorem t138340_ok : checkTreeNode 12 85 12 [1,4,10,11,3,6,7,0,8,0,2] [] [] t138340 = true := by
  decide +kernel
def t138339 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t138339_ok : checkTreeNode 12 85 12 [1,4,10,0,3,6,7,0,8,0,2] [11] [] t138339 = true := by
  decide +kernel
def t99711 : CertTree := (.branch false t138397 [(2,t138398),(3,t138399),(6,t138400),(7,t138401)])
theorem t99711_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,0,0,7,8,2] [] [] t99711 = true := by
  dsimp only [t99711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138397_ok,t138398_ok,t138399_ok,t138400_ok,t138401_ok]
  decide +kernel
def t99710 : CertTree := (.branch false t138393 [(2,t138394),(3,t138395),(6,t138396)])
theorem t99710_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,0,8,7,10,2] [] [] t99710 = true := by
  dsimp only [t99710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138393_ok,t138394_ok,t138395_ok,t138396_ok]
  decide +kernel
def t99709 : CertTree := (.branch false t138389 [(2,t138390),(3,t138391),(9,t138392)])
theorem t99709_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,10,8,7,0,2] [] [] t99709 = true := by
  dsimp only [t99709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138389_ok,t138390_ok,t138391_ok,t138392_ok]
  decide +kernel
def t99708 : CertTree := (.branch false t138385 [(2,t138386),(6,t138387),(9,t138388)])
theorem t99708_ok : checkTreeNode 12 85 11 [1,4,0,10,3,6,0,8,7,0,2] [] [] t99708 = true := by
  dsimp only [t99708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138385_ok,t138386_ok,t138387_ok,t138388_ok]
  decide +kernel
def t99707 : CertTree := (.conflictDup 0 3 7 9)
theorem t99707_ok : checkTreeNode 12 85 11 [1,4,10,0,3,6,0,8,7,0,2] [] [] t99707 = true := by
  decide +kernel
def t99706 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t99706_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,0,8,7,0,2] [10] [] t99706 = true := by
  decide +kernel
def t99705 : CertTree := (.conflictDup 4 7 8 10)
theorem t99705_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,8,0,7,10,2] [] [] t99705 = true := by
  decide +kernel
def t99704 : CertTree := (.conflictDup 4 7 7 9)
theorem t99704_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,8,10,7,0,2] [] [] t99704 = true := by
  decide +kernel
def t99703 : CertTree := (.branch false t138381 [(2,t138382),(7,t138383),(9,t138384)])
theorem t99703_ok : checkTreeNode 12 85 11 [1,4,0,10,3,6,8,0,7,0,2] [] [] t99703 = true := by
  dsimp only [t99703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138381_ok,t138382_ok,t138383_ok,t138384_ok]
  decide +kernel
def t99702 : CertTree := (.conflictDup 1 3 5 7)
theorem t99702_ok : checkTreeNode 12 85 11 [1,4,10,0,3,6,8,0,7,0,2] [] [] t99702 = true := by
  decide +kernel
def t99701 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t99701_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,8,0,7,0,2] [10] [] t99701 = true := by
  decide +kernel
def t99700 : CertTree := (.conflictDup 3 6 8 10)
theorem t99700_ok : checkTreeNode 12 85 11 [1,4,0,8,3,6,0,0,7,10,2] [] [] t99700 = true := by
  decide +kernel
def t99699 : CertTree := (.conflictDup 3 6 7 9)
theorem t99699_ok : checkTreeNode 12 85 11 [1,4,0,8,3,6,0,10,7,0,2] [] [] t99699 = true := by
  decide +kernel
def t99698 : CertTree := (.dual 9998 [(769,p 0xb96a497290712830941442083c618830c2),(769,p 0xb5284210),(3077,p 0x5294)] [])
theorem t99698_ok : checkTreeNode 12 85 11 [1,4,0,8,3,6,10,0,7,0,2] [] [] t99698 = true := by
  decide +kernel
def t99697 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t99697_ok : checkTreeNode 12 85 11 [1,4,10,8,3,6,0,0,7,0,2] [] [] t99697 = true := by
  decide +kernel
def t99696 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t99696_ok : checkTreeNode 12 85 11 [1,4,0,8,3,6,0,0,7,0,2] [10] [] t99696 = true := by
  decide +kernel
def t99695 : CertTree := (.conflictDup 1 3 9 11)
theorem t99695_ok : checkTreeNode 12 85 11 [1,4,8,0,3,6,0,0,7,10,2] [] [] t99695 = true := by
  decide +kernel
def t99694 : CertTree := (.branch false t138377 [(3,t138378),(6,t138379),(9,t138380)])
theorem t99694_ok : checkTreeNode 12 85 11 [1,4,8,0,3,6,0,10,7,0,2] [] [] t99694 = true := by
  dsimp only [t99694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138377_ok,t138378_ok,t138379_ok,t138380_ok]
  decide +kernel
def t99693 : CertTree := (.branch false t138373 [(3,t138374),(7,t138375),(9,t138376)])
theorem t99693_ok : checkTreeNode 12 85 11 [1,4,8,0,3,6,10,0,7,0,2] [] [] t99693 = true := by
  dsimp only [t99693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138373_ok,t138374_ok,t138375_ok,t138376_ok]
  decide +kernel
def t99692 : CertTree := (.conflictDup 0 3 3 5)
theorem t99692_ok : checkTreeNode 12 85 11 [1,4,8,10,3,6,0,0,7,0,2] [] [] t99692 = true := by
  decide +kernel
def t99691 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t99691_ok : checkTreeNode 12 85 11 [1,4,8,0,3,6,0,0,7,0,2] [10] [] t99691 = true := by
  decide +kernel
def t99690 : CertTree := (.branch false t138368 [(2,t138369),(3,t138370),(6,t138371),(8,t138372)])
theorem t99690_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,0,7,0,8,2] [] [] t99690 = true := by
  dsimp only [t99690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138368_ok,t138369_ok,t138370_ok,t138371_ok,t138372_ok]
  decide +kernel
def t99689 : CertTree := (.branch false t138364 [(2,t138365),(3,t138366),(6,t138367)])
theorem t99689_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,0,7,8,10,2] [] [] t99689 = true := by
  dsimp only [t99689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138364_ok,t138365_ok,t138366_ok,t138367_ok]
  decide +kernel
def t99688 : CertTree := (.branch false t138360 [(2,t138361),(3,t138362),(9,t138363)])
theorem t99688_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,10,7,8,0,2] [] [] t99688 = true := by
  dsimp only [t99688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138360_ok,t138361_ok,t138362_ok,t138363_ok]
  decide +kernel
def t99687 : CertTree := (.branch false t138356 [(2,t138357),(6,t138358),(9,t138359)])
theorem t99687_ok : checkTreeNode 12 85 11 [1,4,0,10,3,6,0,7,8,0,2] [] [] t99687 = true := by
  dsimp only [t99687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138356_ok,t138357_ok,t138358_ok,t138359_ok]
  decide +kernel
def t99686 : CertTree := (.conflictDup 0 3 7 9)
theorem t99686_ok : checkTreeNode 12 85 11 [1,4,10,0,3,6,0,7,8,0,2] [] [] t99686 = true := by
  decide +kernel
def t99685 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t99685_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,0,7,8,0,2] [10] [] t99685 = true := by
  decide +kernel
def t99684 : CertTree := (.branch false t138352 [(2,t138353),(3,t138354),(8,t138355)])
theorem t99684_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,8,7,0,10,2] [] [] t99684 = true := by
  dsimp only [t99684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138352_ok,t138353_ok,t138354_ok,t138355_ok]
  decide +kernel
def t99683 : CertTree := (.conflictDup 4 7 7 9)
theorem t99683_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,8,7,10,0,2] [] [] t99683 = true := by
  decide +kernel
def t99682 : CertTree := (.dual 9998 [(294,p 0x5d72d2816938a498524a3c618830c2),(294,p 0x5d72d281493894984a4a34618830c2),(588,p 0xbae4a501c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t99682_ok : checkTreeNode 12 85 11 [1,4,0,10,3,6,8,7,0,0,2] [] [] t99682 = true := by
  decide +kernel
def t99681 : CertTree := (.conflictDup 0 3 6 8)
theorem t99681_ok : checkTreeNode 12 85 11 [1,4,10,0,3,6,8,7,0,0,2] [] [] t99681 = true := by
  decide +kernel
def t99680 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t99680_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,8,7,0,0,2] [10] [] t99680 = true := by
  decide +kernel
def t99679 : CertTree := (.conflictDup 1 3 9 11)
theorem t99679_ok : checkTreeNode 12 85 11 [1,4,8,0,3,6,0,7,0,10,2] [] [] t99679 = true := by
  decide +kernel
def t99678 : CertTree := (.branch false t138348 [(3,t138349),(6,t138350),(9,t138351)])
theorem t99678_ok : checkTreeNode 12 85 11 [1,4,8,0,3,6,0,7,10,0,2] [] [] t99678 = true := by
  dsimp only [t99678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138348_ok,t138349_ok,t138350_ok,t138351_ok]
  decide +kernel
def t99677 : CertTree := (.dual 10002 [(345,p 0xbae5a50292712930949488e41862083102),(1034,p 0x174c94a02908),(1724,p 0x174c94a02108),(1035,p 0x5c94a42108)] [])
theorem t99677_ok : checkTreeNode 12 85 11 [1,4,8,0,3,6,10,7,0,0,2] [] [] t99677 = true := by
  decide +kernel
def t99676 : CertTree := (.conflictDup 0 3 3 5)
theorem t99676_ok : checkTreeNode 12 85 11 [1,4,8,10,3,6,0,7,0,0,2] [] [] t99676 = true := by
  decide +kernel
def t99675 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t99675_ok : checkTreeNode 12 85 11 [1,4,8,0,3,6,0,7,0,0,2] [10] [] t99675 = true := by
  decide +kernel
def t99674 : CertTree := (.branch false t138343 [(2,t138344),(3,t138345),(7,t138346),(8,t138347)])
theorem t99674_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,7,0,0,8,2] [] [] t99674 = true := by
  dsimp only [t99674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138343_ok,t138344_ok,t138345_ok,t138346_ok,t138347_ok]
  decide +kernel
def t99673 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t99673_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,7,0,8,10,2] [] [] t99673 = true := by
  decide +kernel
def t99672 : CertTree := (.dual 20 [(1,p 0x2e5a922d4816a38f34518828c2),(3,p 0xb96a48d1c318818c2)] [])
theorem t99672_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,7,10,8,0,2] [] [] t99672 = true := by
  decide +kernel
def t99671 : CertTree := (.conflictDup 3 5 5 7)
theorem t99671_ok : checkTreeNode 12 85 11 [1,4,0,10,3,6,7,0,8,0,2] [] [] t99671 = true := by
  decide +kernel
def t99670 : CertTree := (.branch false t138339 [(3,t138340),(7,t138341),(9,t138342)])
theorem t99670_ok : checkTreeNode 12 85 11 [1,4,10,0,3,6,7,0,8,0,2] [] [] t99670 = true := by
  dsimp only [t99670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138339_ok,t138340_ok,t138341_ok,t138342_ok]
  decide +kernel
def t99669 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t99669_ok : checkTreeNode 12 85 11 [1,4,0,0,3,6,7,0,8,0,2] [10] [] t99669 = true := by
  decide +kernel
def t62838 : CertTree := (.conflictDup 0 3 9 11)
theorem t62838_ok : checkTreeNode 12 85 10 [1,4,6,0,0,3,0,8,7,9,2] [] [] t62838 = true := by
  decide +kernel
def t62837 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t62837_ok : checkTreeNode 12 85 10 [1,4,6,0,0,3,9,8,7,0,2] [] [] t62837 = true := by
  decide +kernel
def t62836 : CertTree := (.dual 10005 [(556,p 0xb96a48b520992730839468c41862083102),(2222,p 0x5a943c73982108),(1111,p 0x16a50739c2108)] [])
theorem t62836_ok : checkTreeNode 12 85 10 [1,4,6,0,9,3,0,8,7,0,2] [] [] t62836 = true := by
  decide +kernel
def t62835 : CertTree := (.conflictDup 2 4 7 9)
theorem t62835_ok : checkTreeNode 12 85 10 [1,4,6,9,0,3,0,8,7,0,2] [] [] t62835 = true := by
  decide +kernel
def t62834 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t62834_ok : checkTreeNode 12 85 10 [1,4,6,0,0,3,0,8,7,0,2] [9] [] t62834 = true := by
  decide +kernel
def t62833 : CertTree := (.conflictDup 0 3 9 11)
theorem t62833_ok : checkTreeNode 12 85 10 [1,4,6,0,0,3,0,7,8,9,2] [] [] t62833 = true := by
  decide +kernel
def t62832 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t62832_ok : checkTreeNode 12 85 10 [1,4,6,0,0,3,9,7,8,0,2] [] [] t62832 = true := by
  decide +kernel
def t62831 : CertTree := (.dual 10005 [(556,p 0xb96a48b520992730839468c41862083102),(2222,p 0x5a943c73982108),(1111,p 0x16a50739c2108)] [])
theorem t62831_ok : checkTreeNode 12 85 10 [1,4,6,0,9,3,0,7,8,0,2] [] [] t62831 = true := by
  decide +kernel
def t62830 : CertTree := (.conflictDup 2 4 7 9)
theorem t62830_ok : checkTreeNode 12 85 10 [1,4,6,9,0,3,0,7,8,0,2] [] [] t62830 = true := by
  decide +kernel
def t62829 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t62829_ok : checkTreeNode 12 85 10 [1,4,6,0,0,3,0,7,8,0,2] [9] [] t62829 = true := by
  decide +kernel
def t61761 : CertTree := (.advance 9 11 t99711)
theorem t61761_ok : checkTreeNode 12 85 10 [1,4,0,0,3,6,0,0,7,8,2] [] [] t61761 = true := by
  dsimp only [t61761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99711_ok]
  decide +kernel
def t61760 : CertTree := (.branch false t99706 [(2,t99707),(3,t99708),(6,t99709),(9,t99710)])
theorem t61760_ok : checkTreeNode 12 85 10 [1,4,0,0,3,6,0,8,7,0,2] [] [] t61760 = true := by
  dsimp only [t61760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99706_ok,t99707_ok,t99708_ok,t99709_ok,t99710_ok]
  decide +kernel
def t61759 : CertTree := (.branch false t99701 [(2,t99702),(3,t99703),(7,t99704),(9,t99705)])
theorem t61759_ok : checkTreeNode 12 85 10 [1,4,0,0,3,6,8,0,7,0,2] [] [] t61759 = true := by
  dsimp only [t61759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99701_ok,t99702_ok,t99703_ok,t99704_ok,t99705_ok]
  decide +kernel
def t61758 : CertTree := (.branch false t99696 [(2,t99697),(6,t99698),(7,t99699),(9,t99700)])
theorem t61758_ok : checkTreeNode 12 85 10 [1,4,0,8,3,6,0,0,7,0,2] [] [] t61758 = true := by
  dsimp only [t61758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99696_ok,t99697_ok,t99698_ok,t99699_ok,t99700_ok]
  decide +kernel
def t61757 : CertTree := (.branch false t99691 [(3,t99692),(6,t99693),(7,t99694),(9,t99695)])
theorem t61757_ok : checkTreeNode 12 85 10 [1,4,8,0,3,6,0,0,7,0,2] [] [] t61757 = true := by
  dsimp only [t61757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99691_ok,t99692_ok,t99693_ok,t99694_ok,t99695_ok]
  decide +kernel
def t61756 : CertTree := (.advance 9 11 t99690)
theorem t61756_ok : checkTreeNode 12 85 10 [1,4,0,0,3,6,0,7,0,8,2] [] [] t61756 = true := by
  dsimp only [t61756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99690_ok]
  decide +kernel
def t61755 : CertTree := (.branch false t99685 [(2,t99686),(3,t99687),(6,t99688),(9,t99689)])
theorem t61755_ok : checkTreeNode 12 85 10 [1,4,0,0,3,6,0,7,8,0,2] [] [] t61755 = true := by
  dsimp only [t61755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99685_ok,t99686_ok,t99687_ok,t99688_ok,t99689_ok]
  decide +kernel
def t61754 : CertTree := (.branch false t99680 [(2,t99681),(3,t99682),(8,t99683),(9,t99684)])
theorem t61754_ok : checkTreeNode 12 85 10 [1,4,0,0,3,6,8,7,0,0,2] [] [] t61754 = true := by
  dsimp only [t61754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99680_ok,t99681_ok,t99682_ok,t99683_ok,t99684_ok]
  decide +kernel
def t61753 : CertTree := (.branch false t99675 [(3,t99676),(6,t99677),(8,t99678),(9,t99679)])
theorem t61753_ok : checkTreeNode 12 85 10 [1,4,8,0,3,6,0,7,0,0,2] [] [] t61753 = true := by
  dsimp only [t61753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99675_ok,t99676_ok,t99677_ok,t99678_ok,t99679_ok]
  decide +kernel
def t61752 : CertTree := (.advance 9 11 t99674)
theorem t61752_ok : checkTreeNode 12 85 10 [1,4,0,0,3,6,7,0,0,8,2] [] [] t61752 = true := by
  dsimp only [t61752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99674_ok]
  decide +kernel
def t61751 : CertTree := (.branch false t99669 [(2,t99670),(3,t99671),(7,t99672),(9,t99673)])
theorem t61751_ok : checkTreeNode 12 85 10 [1,4,0,0,3,6,7,0,8,0,2] [] [] t61751 = true := by
  dsimp only [t61751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99669_ok,t99670_ok,t99671_ok,t99672_ok,t99673_ok]
  decide +kernel
def t33508 : CertTree := (.conflictDup 1 3 9 11)
theorem t33508_ok : checkTreeNode 12 85 9 [1,4,6,0,0,3,0,0,7,8,2] [] [] t33508 = true := by
  decide +kernel
def t33507 : CertTree := (.branch false t62834 [(3,t62835),(4,t62836),(6,t62837),(9,t62838)])
theorem t33507_ok : checkTreeNode 12 85 9 [1,4,6,0,0,3,0,8,7,0,2] [] [] t33507 = true := by
  dsimp only [t33507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62834_ok,t62835_ok,t62836_ok,t62837_ok,t62838_ok]
  decide +kernel
def t33506 : CertTree := (.conflictDup 0 3 5 7)
theorem t33506_ok : checkTreeNode 12 85 9 [1,4,6,0,0,3,8,0,7,0,2] [] [] t33506 = true := by
  decide +kernel
def t33505 : CertTree := (.conflictDup 0 3 4 6)
theorem t33505_ok : checkTreeNode 12 85 9 [1,4,6,0,8,3,0,0,7,0,2] [] [] t33505 = true := by
  decide +kernel
def t33504 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t33504_ok : checkTreeNode 12 85 9 [1,4,6,8,0,3,0,0,7,0,2] [] [] t33504 = true := by
  decide +kernel
def t33503 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t33503_ok : checkTreeNode 12 85 9 [1,4,6,0,0,3,0,0,7,0,2] [8] [] t33503 = true := by
  decide +kernel
def t33502 : CertTree := (.conflictDup 1 3 9 11)
theorem t33502_ok : checkTreeNode 12 85 9 [1,4,6,0,0,3,0,7,0,8,2] [] [] t33502 = true := by
  decide +kernel
def t33501 : CertTree := (.branch false t62829 [(3,t62830),(4,t62831),(6,t62832),(9,t62833)])
theorem t33501_ok : checkTreeNode 12 85 9 [1,4,6,0,0,3,0,7,8,0,2] [] [] t33501 = true := by
  dsimp only [t33501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62829_ok,t62830_ok,t62831_ok,t62832_ok,t62833_ok]
  decide +kernel
def t33500 : CertTree := (.conflictDup 0 3 5 7)
theorem t33500_ok : checkTreeNode 12 85 9 [1,4,6,0,0,3,8,7,0,0,2] [] [] t33500 = true := by
  decide +kernel
def t33499 : CertTree := (.conflictDup 0 3 4 6)
theorem t33499_ok : checkTreeNode 12 85 9 [1,4,6,0,8,3,0,7,0,0,2] [] [] t33499 = true := by
  decide +kernel
def t33498 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t33498_ok : checkTreeNode 12 85 9 [1,4,6,8,0,3,0,7,0,0,2] [] [] t33498 = true := by
  decide +kernel
def t33497 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t33497_ok : checkTreeNode 12 85 9 [1,4,6,0,0,3,0,7,0,0,2] [8] [] t33497 = true := by
  decide +kernel
def t32831 : CertTree := (.advance 4 6 t61761)
theorem t32831_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,0,0,7,8,2] [] [] t32831 = true := by
  dsimp only [t32831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61761_ok]
  decide +kernel
def t32830 : CertTree := (.advance 4 6 t61760)
theorem t32830_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,0,8,7,0,2] [] [] t32830 = true := by
  dsimp only [t32830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61760_ok]
  decide +kernel
def t32829 : CertTree := (.advance 4 6 t61759)
theorem t32829_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,8,0,7,0,2] [] [] t32829 = true := by
  dsimp only [t32829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61759_ok]
  decide +kernel
def t32828 : CertTree := (.advance 4 6 t61758)
theorem t32828_ok : checkTreeNode 12 85 9 [1,4,0,8,3,6,0,0,7,0,2] [] [] t32828 = true := by
  dsimp only [t32828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61758_ok]
  decide +kernel
def t32827 : CertTree := (.advance 4 6 t61757)
theorem t32827_ok : checkTreeNode 12 85 9 [1,4,8,0,3,6,0,0,7,0,2] [] [] t32827 = true := by
  dsimp only [t32827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61757_ok]
  decide +kernel
def t32826 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t32826_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,0,0,7,0,2] [8] [] t32826 = true := by
  decide +kernel
def t32825 : CertTree := (.advance 4 6 t61756)
theorem t32825_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,0,7,0,8,2] [] [] t32825 = true := by
  dsimp only [t32825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61756_ok]
  decide +kernel
def t32824 : CertTree := (.advance 4 6 t61755)
theorem t32824_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,0,7,8,0,2] [] [] t32824 = true := by
  dsimp only [t32824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61755_ok]
  decide +kernel
def t32823 : CertTree := (.advance 4 6 t61754)
theorem t32823_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,8,7,0,0,2] [] [] t32823 = true := by
  dsimp only [t32823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61754_ok]
  decide +kernel
def t32822 : CertTree := (.dual 9998 [(833,p 0x175cb4a0b92730839441c834618830c2),(1667,p 0x2e4a52)] [])
theorem t32822_ok : checkTreeNode 12 85 9 [1,4,0,8,3,6,0,7,0,0,2] [] [] t32822 = true := by
  decide +kernel
def t32821 : CertTree := (.advance 4 6 t61753)
theorem t32821_ok : checkTreeNode 12 85 9 [1,4,8,0,3,6,0,7,0,0,2] [] [] t32821 = true := by
  dsimp only [t32821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61753_ok]
  decide +kernel
def t32820 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t32820_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,0,7,0,0,2] [8] [] t32820 = true := by
  decide +kernel
def t32819 : CertTree := (.advance 4 6 t61752)
theorem t32819_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,7,0,0,8,2] [] [] t32819 = true := by
  dsimp only [t32819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61752_ok]
  decide +kernel
def t32818 : CertTree := (.advance 4 6 t61751)
theorem t32818_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,7,0,8,0,2] [] [] t32818 = true := by
  dsimp only [t32818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61751_ok]
  decide +kernel
def t32817 : CertTree := (.dual 40 [(1,p 0x175cb4a05a4e2d2614929144718838c2),(6,p 0x2eb92940d1c318818c2),(2,p 0xb92948b1c318818c2),(1,p 0x5294)] [])
theorem t32817_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,7,8,0,0,2] [] [] t32817 = true := by
  decide +kernel
def t32816 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t32816_ok : checkTreeNode 12 85 9 [1,4,0,8,3,6,7,0,0,0,2] [] [] t32816 = true := by
  decide +kernel
def t32815 : CertTree := (.conflictDup 0 3 5 7)
theorem t32815_ok : checkTreeNode 12 85 9 [1,4,8,0,3,6,7,0,0,0,2] [] [] t32815 = true := by
  decide +kernel
def t32814 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t32814_ok : checkTreeNode 12 85 9 [1,4,0,0,3,6,7,0,0,0,2] [8] [] t32814 = true := by
  decide +kernel
def t16843 : CertTree := (.dual 1 [(1,p 0x4d11ce7162108)] [])
theorem t16843_ok : checkTreeNode 12 85 8 [1,4,6,0,0,3,0,0,0,7,2] [] [] t16843 = true := by
  decide +kernel
def t16842 : CertTree := (.branch false t33503 [(3,t33504),(4,t33505),(6,t33506),(7,t33507),(9,t33508)])
theorem t16842_ok : checkTreeNode 12 85 8 [1,4,6,0,0,3,0,0,7,0,2] [] [] t16842 = true := by
  dsimp only [t16842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33503_ok,t33504_ok,t33505_ok,t33506_ok,t33507_ok,t33508_ok]
  decide +kernel
def t16841 : CertTree := (.branch false t33497 [(3,t33498),(4,t33499),(6,t33500),(8,t33501),(9,t33502)])
theorem t16841_ok : checkTreeNode 12 85 8 [1,4,6,0,0,3,0,7,0,0,2] [] [] t16841 = true := by
  dsimp only [t16841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33497_ok,t33498_ok,t33499_ok,t33500_ok,t33501_ok,t33502_ok]
  decide +kernel
def t16840 : CertTree := (.conflictDup 1 3 5 7)
theorem t16840_ok : checkTreeNode 12 85 8 [1,4,6,0,0,3,7,0,0,0,2] [] [] t16840 = true := by
  decide +kernel
def t16839 : CertTree := (.conflictDup 1 3 4 6)
theorem t16839_ok : checkTreeNode 12 85 8 [1,4,6,0,7,3,0,0,0,0,2] [] [] t16839 = true := by
  decide +kernel
def t16838 : CertTree := (.dual 8 [(1,p 0xbae9a641cc3462902946),(1,p 0x5d74511ce61a2948)] [])
theorem t16838_ok : checkTreeNode 12 85 8 [1,4,6,7,0,3,0,0,0,0,2] [] [] t16838 = true := by
  decide +kernel
def t16837 : CertTree := (.dual 48 [(2,p 0x5d75d724e62278c41852082902),(1,p 0x5d75d320e61e68a41842082102),(2,p 0x5d75d120e61e68841842082102),(3,p 0x5d74511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t16837_ok : checkTreeNode 12 85 8 [1,4,6,0,0,3,0,0,0,0,2] [7] [] t16837 = true := by
  decide +kernel
def t16458 : CertTree := (.conflictDup 4 6 9 11)
theorem t16458_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,0,0,0,7,2] [] [] t16458 = true := by
  decide +kernel
def t16457 : CertTree := (.branch false t32826 [(2,t32827),(3,t32828),(6,t32829),(7,t32830),(9,t32831)])
theorem t16457_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,0,0,7,0,2] [] [] t16457 = true := by
  dsimp only [t16457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32826_ok,t32827_ok,t32828_ok,t32829_ok,t32830_ok,t32831_ok]
  decide +kernel
def t16456 : CertTree := (.branch false t32820 [(2,t32821),(3,t32822),(6,t32823),(8,t32824),(9,t32825)])
theorem t16456_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,0,7,0,0,2] [] [] t16456 = true := by
  dsimp only [t16456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32820_ok,t32821_ok,t32822_ok,t32823_ok,t32824_ok,t32825_ok]
  decide +kernel
def t16455 : CertTree := (.branch false t32814 [(2,t32815),(3,t32816),(7,t32817),(8,t32818),(9,t32819)])
theorem t16455_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,7,0,0,0,2] [] [] t16455 = true := by
  dsimp only [t16455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32814_ok,t32815_ok,t32816_ok,t32817_ok,t32818_ok,t32819_ok]
  decide +kernel
def t16454 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t16454_ok : checkTreeNode 12 85 8 [1,4,0,7,3,6,0,0,0,0,2] [] [] t16454 = true := by
  decide +kernel
def t16453 : CertTree := (.dual 10004 [(667,p 0x2ebae990730839478c41862083102),(1333,p 0x5d344739c2108),(3333,p 0x2a9a239ce)] [])
theorem t16453_ok : checkTreeNode 12 85 8 [1,4,7,0,3,6,0,0,0,0,2] [] [] t16453 = true := by
  decide +kernel
def t16452 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t16452_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,0,0,0,0,2] [7] [] t16452 = true := by
  decide +kernel
def t7820 : CertTree := (.branch false t16837 [(3,t16838),(4,t16839),(6,t16840),(7,t16841),(8,t16842),(9,t16843)])
theorem t7820_ok : checkTreeNode 12 85 7 [1,4,6,0,0,3,0,0,0,0,2] [] [] t7820 = true := by
  dsimp only [t7820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16837_ok,t16838_ok,t16839_ok,t16840_ok,t16841_ok,t16842_ok,t16843_ok]
  decide +kernel
def t7819 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t7819_ok : checkTreeNode 12 85 7 [1,4,0,0,0,3,0,0,0,0,2] [6] [] t7819 = true := by
  decide +kernel
def t7621 : CertTree := (.branch false t16452 [(2,t16453),(3,t16454),(6,t16455),(7,t16456),(8,t16457),(9,t16458)])
theorem t7621_ok : checkTreeNode 12 85 7 [1,4,0,0,3,6,0,0,0,0,2] [] [] t7621 = true := by
  dsimp only [t7621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16452_ok,t16453_ok,t16454_ok,t16455_ok,t16456_ok,t16457_ok,t16458_ok]
  decide +kernel
end Pure12L85
