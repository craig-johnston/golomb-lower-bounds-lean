import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210627 : CertTree := (.conflictDup 0 3 8 10)
theorem t210627_ok : checkTreeNode 12 85 17 [1,5,16,12,8,3,10,4,15,7,2] [] [] t210627 = true := by
  decide +kernel
def t210626 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210626_ok : checkTreeNode 12 85 17 [1,5,0,12,8,3,10,4,15,7,2] [16] [] t210626 = true := by
  decide +kernel
def t210625 : CertTree := (.conflictDup 5 7 8 10)
theorem t210625_ok : checkTreeNode 12 85 17 [1,5,9,0,7,3,16,4,8,11,2] [] [] t210625 = true := by
  decide +kernel
def t210624 : CertTree := (.conflictDup 2 4 7 11)
theorem t210624_ok : checkTreeNode 12 85 17 [1,5,9,16,7,3,0,4,8,11,2] [] [] t210624 = true := by
  decide +kernel
def t210623 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210623_ok : checkTreeNode 12 85 17 [1,5,9,0,7,3,0,4,8,11,2] [16] [] t210623 = true := by
  decide +kernel
def t209444 : CertTree := (.branch false t210626 [(2,t210627)])
theorem t209444_ok : checkTreeNode 12 85 16 [1,5,0,12,8,3,10,4,15,7,2] [] [] t209444 = true := by
  dsimp only [t209444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210626_ok,t210627_ok]
  decide +kernel
def t209443 : CertTree := (.conflictDup 0 3 4 7)
theorem t209443_ok : checkTreeNode 12 85 16 [1,5,15,12,8,3,10,4,0,7,2] [] [] t209443 = true := by
  decide +kernel
def t209442 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209442_ok : checkTreeNode 12 85 16 [1,5,0,12,8,3,10,4,0,7,2] [15] [] t209442 = true := by
  decide +kernel
def t209441 : CertTree := (.branch false t210623 [(3,t210624),(6,t210625)])
theorem t209441_ok : checkTreeNode 12 85 16 [1,5,9,0,7,3,0,4,8,11,2] [] [] t209441 = true := by
  dsimp only [t209441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210623_ok,t210624_ok,t210625_ok]
  decide +kernel
def t209440 : CertTree := (.conflictDup 4 7 7 10)
theorem t209440_ok : checkTreeNode 12 85 16 [1,5,8,0,7,3,15,4,12,9,2] [] [] t209440 = true := by
  decide +kernel
def t209439 : CertTree := (.conflictDup 2 4 8 11)
theorem t209439_ok : checkTreeNode 12 85 16 [1,5,8,15,7,3,0,4,12,9,2] [] [] t209439 = true := by
  decide +kernel
def t209438 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209438_ok : checkTreeNode 12 85 16 [1,5,8,0,7,3,0,4,12,9,2] [15] [] t209438 = true := by
  decide +kernel
def t205537 : CertTree := (.conflictDup 3 5 8 11)
theorem t205537_ok : checkTreeNode 12 85 15 [1,5,0,10,13,3,8,4,14,7,2] [] [] t205537 = true := by
  decide +kernel
def t205536 : CertTree := (.conflictDup 2 4 4 7)
theorem t205536_ok : checkTreeNode 12 85 15 [1,5,14,10,13,3,8,4,0,7,2] [] [] t205536 = true := by
  decide +kernel
def t205535 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205535_ok : checkTreeNode 12 85 15 [1,5,0,10,13,3,8,4,0,7,2] [14] [] t205535 = true := by
  decide +kernel
def t205534 : CertTree := (.conflictDup 2 4 8 11)
theorem t205534_ok : checkTreeNode 12 85 15 [1,5,13,10,0,3,8,4,14,7,2] [] [] t205534 = true := by
  decide +kernel
def t205533 : CertTree := (.conflictDup 0 4 4 8)
theorem t205533_ok : checkTreeNode 12 85 15 [1,5,13,10,14,3,8,4,0,7,2] [] [] t205533 = true := by
  decide +kernel
def t205532 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205532_ok : checkTreeNode 12 85 15 [1,5,13,10,0,3,8,4,0,7,2] [14] [] t205532 = true := by
  decide +kernel
def t205531 : CertTree := (.branch false t209442 [(2,t209443),(8,t209444)])
theorem t205531_ok : checkTreeNode 12 85 15 [1,5,0,12,8,3,10,4,0,7,2] [] [] t205531 = true := by
  dsimp only [t205531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209442_ok,t209443_ok,t209444_ok]
  decide +kernel
def t205530 : CertTree := (.conflictDup 0 3 8 10)
theorem t205530_ok : checkTreeNode 12 85 15 [1,5,14,10,8,3,12,4,13,7,2] [] [] t205530 = true := by
  decide +kernel
def t205529 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205529_ok : checkTreeNode 12 85 15 [1,5,0,10,8,3,12,4,13,7,2] [14] [] t205529 = true := by
  decide +kernel
def t205528 : CertTree := (.advance 0 3 t209441)
theorem t205528_ok : checkTreeNode 12 85 15 [1,5,9,0,7,3,0,4,8,11,2] [] [] t205528 = true := by
  dsimp only [t205528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209441_ok]
  decide +kernel
def t205527 : CertTree := (.branch false t209438 [(3,t209439),(6,t209440)])
theorem t205527_ok : checkTreeNode 12 85 15 [1,5,8,0,7,3,0,4,12,9,2] [] [] t205527 = true := by
  dsimp only [t205527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209438_ok,t209439_ok,t209440_ok]
  decide +kernel
def t205526 : CertTree := (.conflictDup 5 8 8 11)
theorem t205526_ok : checkTreeNode 12 85 15 [1,5,0,7,8,3,14,4,9,10,2] [] [] t205526 = true := by
  decide +kernel
def t205525 : CertTree := (.conflictDup 2 4 8 11)
theorem t205525_ok : checkTreeNode 12 85 15 [1,5,14,7,8,3,0,4,9,10,2] [] [] t205525 = true := by
  decide +kernel
def t205524 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205524_ok : checkTreeNode 12 85 15 [1,5,0,7,8,3,0,4,9,10,2] [14] [] t205524 = true := by
  decide +kernel
def t195296 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t195296_ok : checkTreeNode 12 85 14 [1,5,0,10,0,3,8,4,13,7,2] [] [] t195296 = true := by
  decide +kernel
def t195295 : CertTree := (.branch false t205535 [(2,t205536),(8,t205537)])
theorem t195295_ok : checkTreeNode 12 85 14 [1,5,0,10,13,3,8,4,0,7,2] [] [] t195295 = true := by
  dsimp only [t195295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205535_ok,t205536_ok,t205537_ok]
  decide +kernel
def t195294 : CertTree := (.branch false t205532 [(4,t205533),(8,t205534)])
theorem t195294_ok : checkTreeNode 12 85 14 [1,5,13,10,0,3,8,4,0,7,2] [] [] t195294 = true := by
  dsimp only [t195294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205532_ok,t205533_ok,t205534_ok]
  decide +kernel
def t195293 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t195293_ok : checkTreeNode 12 85 14 [1,5,0,10,0,3,8,4,0,7,2] [13] [] t195293 = true := by
  decide +kernel
def t195292 : CertTree := (.advance 6 8 t205531)
theorem t195292_ok : checkTreeNode 12 85 14 [1,5,0,12,8,3,10,4,0,7,2] [] [] t195292 = true := by
  dsimp only [t195292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205531_ok]
  decide +kernel
def t195291 : CertTree := (.branch false t205529 [(2,t205530)])
theorem t195291_ok : checkTreeNode 12 85 14 [1,5,0,10,8,3,12,4,13,7,2] [] [] t195291 = true := by
  dsimp only [t195291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205529_ok,t205530_ok]
  decide +kernel
def t195290 : CertTree := (.conflictDup 0 3 5 8)
theorem t195290_ok : checkTreeNode 12 85 14 [1,5,13,10,8,3,12,4,0,7,2] [] [] t195290 = true := by
  decide +kernel
def t195289 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195289_ok : checkTreeNode 12 85 14 [1,5,0,10,8,3,12,4,0,7,2] [13] [] t195289 = true := by
  decide +kernel
def t195288 : CertTree := (.conflictDup 2 4 8 11)
theorem t195288_ok : checkTreeNode 12 85 14 [1,5,10,12,8,3,0,4,13,7,2] [] [] t195288 = true := by
  decide +kernel
def t195287 : CertTree := (.conflictDup 3 5 5 8)
theorem t195287_ok : checkTreeNode 12 85 14 [1,5,10,12,8,3,13,4,0,7,2] [] [] t195287 = true := by
  decide +kernel
def t195286 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195286_ok : checkTreeNode 12 85 14 [1,5,10,12,8,3,0,4,0,7,2] [13] [] t195286 = true := by
  decide +kernel
def t195285 : CertTree := (.conflictDup 6 8 8 10)
theorem t195285_ok : checkTreeNode 12 85 14 [1,5,0,0,7,3,13,4,8,9,2] [] [] t195285 = true := by
  decide +kernel
def t195284 : CertTree := (.conflictDup 3 6 7 11)
theorem t195284_ok : checkTreeNode 12 85 14 [1,5,0,13,7,3,0,4,8,9,2] [] [] t195284 = true := by
  decide +kernel
def t195283 : CertTree := (.conflictDup 0 3 8 11)
theorem t195283_ok : checkTreeNode 12 85 14 [1,5,13,0,7,3,0,4,8,9,2] [] [] t195283 = true := by
  decide +kernel
def t195282 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t195282_ok : checkTreeNode 12 85 14 [1,5,0,0,7,3,0,4,8,9,2] [13] [] t195282 = true := by
  decide +kernel
def t195281 : CertTree := (.advance 1 3 t205528)
theorem t195281_ok : checkTreeNode 12 85 14 [1,5,9,0,7,3,0,4,8,11,2] [] [] t195281 = true := by
  dsimp only [t195281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205528_ok]
  decide +kernel
def t195280 : CertTree := (.conflictDup 4 7 8 11)
theorem t195280_ok : checkTreeNode 12 85 14 [1,5,0,8,7,3,13,4,12,9,2] [] [] t195280 = true := by
  decide +kernel
def t195279 : CertTree := (.conflictDup 2 4 8 10)
theorem t195279_ok : checkTreeNode 12 85 14 [1,5,13,8,7,3,0,4,12,9,2] [] [] t195279 = true := by
  decide +kernel
def t195278 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195278_ok : checkTreeNode 12 85 14 [1,5,0,8,7,3,0,4,12,9,2] [13] [] t195278 = true := by
  decide +kernel
def t195277 : CertTree := (.advance 0 3 t205527)
theorem t195277_ok : checkTreeNode 12 85 14 [1,5,8,0,7,3,0,4,12,9,2] [] [] t195277 = true := by
  dsimp only [t195277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205527_ok]
  decide +kernel
def t195276 : CertTree := (.branch false t205524 [(2,t205525),(6,t205526)])
theorem t195276_ok : checkTreeNode 12 85 14 [1,5,0,7,8,3,0,4,9,10,2] [] [] t195276 = true := by
  dsimp only [t195276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205524_ok,t205525_ok,t205526_ok]
  decide +kernel
def t174347 : CertTree := (.branch false t195293 [(2,t195294),(4,t195295),(8,t195296)])
theorem t174347_ok : checkTreeNode 12 85 13 [1,5,0,10,0,3,8,4,0,7,2] [] [] t174347 = true := by
  dsimp only [t174347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195293_ok,t195294_ok,t195295_ok,t195296_ok]
  decide +kernel
def t174346 : CertTree := (.conflictDup 5 8 8 11)
theorem t174346_ok : checkTreeNode 12 85 13 [1,5,0,0,8,3,12,4,10,7,2] [] [] t174346 = true := by
  decide +kernel
def t174345 : CertTree := (.conflictDup 3 6 7 11)
theorem t174345_ok : checkTreeNode 12 85 13 [1,5,0,12,8,3,0,4,10,7,2] [] [] t174345 = true := by
  decide +kernel
def t174344 : CertTree := (.conflictDup 1 3 8 10)
theorem t174344_ok : checkTreeNode 12 85 13 [1,5,12,0,8,3,0,4,10,7,2] [] [] t174344 = true := by
  decide +kernel
def t174343 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t174343_ok : checkTreeNode 12 85 13 [1,5,0,0,8,3,0,4,10,7,2] [12] [] t174343 = true := by
  decide +kernel
def t174342 : CertTree := (.conflictDup 4 7 8 11)
theorem t174342_ok : checkTreeNode 12 85 13 [1,5,0,0,8,3,10,4,12,7,2] [] [] t174342 = true := by
  decide +kernel
def t174341 : CertTree := (.advance 5 7 t195292)
theorem t174341_ok : checkTreeNode 12 85 13 [1,5,0,12,8,3,10,4,0,7,2] [] [] t174341 = true := by
  dsimp only [t174341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195292_ok]
  decide +kernel
def t174340 : CertTree := (.conflictDup 1 3 5 8)
theorem t174340_ok : checkTreeNode 12 85 13 [1,5,12,0,8,3,10,4,0,7,2] [] [] t174340 = true := by
  decide +kernel
def t174339 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174339_ok : checkTreeNode 12 85 13 [1,5,0,0,8,3,10,4,0,7,2] [12] [] t174339 = true := by
  decide +kernel
def t174338 : CertTree := (.conflictDup 3 6 8 11)
theorem t174338_ok : checkTreeNode 12 85 13 [1,5,0,10,8,3,0,4,12,7,2] [] [] t174338 = true := by
  decide +kernel
def t174337 : CertTree := (.branch false t195289 [(2,t195290),(8,t195291)])
theorem t174337_ok : checkTreeNode 12 85 13 [1,5,0,10,8,3,12,4,0,7,2] [] [] t174337 = true := by
  dsimp only [t174337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195289_ok,t195290_ok,t195291_ok]
  decide +kernel
def t174336 : CertTree := (.conflictDup 0 3 3 5)
theorem t174336_ok : checkTreeNode 12 85 13 [1,5,12,10,8,3,0,4,0,7,2] [] [] t174336 = true := by
  decide +kernel
def t174335 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174335_ok : checkTreeNode 12 85 13 [1,5,0,10,8,3,0,4,0,7,2] [12] [] t174335 = true := by
  decide +kernel
def t174334 : CertTree := (.conflictDup 0 3 7 9)
theorem t174334_ok : checkTreeNode 12 85 13 [1,5,10,0,8,3,0,4,12,7,2] [] [] t174334 = true := by
  decide +kernel
def t174333 : CertTree := (.conflictDup 0 3 6 8)
theorem t174333_ok : checkTreeNode 12 85 13 [1,5,10,0,8,3,12,4,0,7,2] [] [] t174333 = true := by
  decide +kernel
def t174332 : CertTree := (.branch false t195286 [(6,t195287),(8,t195288)])
theorem t174332_ok : checkTreeNode 12 85 13 [1,5,10,12,8,3,0,4,0,7,2] [] [] t174332 = true := by
  dsimp only [t174332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195286_ok,t195287_ok,t195288_ok]
  decide +kernel
def t174331 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174331_ok : checkTreeNode 12 85 13 [1,5,10,0,8,3,0,4,0,7,2] [12] [] t174331 = true := by
  decide +kernel
def t174330 : CertTree := (.conflictDup 3 6 8 11)
theorem t174330_ok : checkTreeNode 12 85 13 [1,5,11,8,10,3,0,4,12,7,2] [] [] t174330 = true := by
  decide +kernel
def t174329 : CertTree := (.conflictDup 1 3 6 8)
theorem t174329_ok : checkTreeNode 12 85 13 [1,5,11,8,10,3,12,4,0,7,2] [] [] t174329 = true := by
  decide +kernel
def t174328 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174328_ok : checkTreeNode 12 85 13 [1,5,11,8,10,3,0,4,0,7,2] [12] [] t174328 = true := by
  decide +kernel
def t174327 : CertTree := (.conflictDup 3 5 8 10)
theorem t174327_ok : checkTreeNode 12 85 13 [1,5,10,8,11,3,0,4,12,7,2] [] [] t174327 = true := by
  decide +kernel
def t174326 : CertTree := (.conflictDup 0 3 6 8)
theorem t174326_ok : checkTreeNode 12 85 13 [1,5,10,8,11,3,12,4,0,7,2] [] [] t174326 = true := by
  decide +kernel
def t174325 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t174325_ok : checkTreeNode 12 85 13 [1,5,10,8,11,3,0,4,0,7,2] [12] [] t174325 = true := by
  decide +kernel
def t174324 : CertTree := (.branch false t195282 [(2,t195283),(3,t195284),(6,t195285)])
theorem t174324_ok : checkTreeNode 12 85 13 [1,5,0,0,7,3,0,4,8,9,2] [] [] t174324 = true := by
  dsimp only [t174324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195282_ok,t195283_ok,t195284_ok,t195285_ok]
  decide +kernel
def t174323 : CertTree := (.advance 9 11 t195281)
theorem t174323_ok : checkTreeNode 12 85 13 [1,5,9,0,7,3,0,4,8,11,2] [] [] t174323 = true := by
  dsimp only [t174323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195281_ok]
  decide +kernel
def t174322 : CertTree := (.branch false t195278 [(2,t195279),(6,t195280)])
theorem t174322_ok : checkTreeNode 12 85 13 [1,5,0,8,7,3,0,4,12,9,2] [] [] t174322 = true := by
  dsimp only [t174322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195278_ok,t195279_ok,t195280_ok]
  decide +kernel
def t174321 : CertTree := (.conflictDup 3 5 5 7)
theorem t174321_ok : checkTreeNode 12 85 13 [1,5,0,8,7,3,12,4,0,9,2] [] [] t174321 = true := by
  decide +kernel
def t174320 : CertTree := (.conflictDup 0 3 3 6)
theorem t174320_ok : checkTreeNode 12 85 13 [1,5,12,8,7,3,0,4,0,9,2] [] [] t174320 = true := by
  decide +kernel
def t174319 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174319_ok : checkTreeNode 12 85 13 [1,5,0,8,7,3,0,4,0,9,2] [12] [] t174319 = true := by
  decide +kernel
def t174318 : CertTree := (.advance 1 3 t195277)
theorem t174318_ok : checkTreeNode 12 85 13 [1,5,8,0,7,3,0,4,12,9,2] [] [] t174318 = true := by
  dsimp only [t174318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195277_ok]
  decide +kernel
def t174317 : CertTree := (.dual 2 [(1,p 0x4c94a02108),(1,p 0x2108)] [])
theorem t174317_ok : checkTreeNode 12 85 13 [1,5,8,0,7,3,12,4,0,9,2] [] [] t174317 = true := by
  decide +kernel
def t174316 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t174316_ok : checkTreeNode 12 85 13 [1,5,8,12,7,3,0,4,0,9,2] [] [] t174316 = true := by
  decide +kernel
def t174315 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174315_ok : checkTreeNode 12 85 13 [1,5,8,0,7,3,0,4,0,9,2] [12] [] t174315 = true := by
  decide +kernel
def t174314 : CertTree := (.advance 7 9 t195276)
theorem t174314_ok : checkTreeNode 12 85 13 [1,5,0,7,8,3,0,4,9,10,2] [] [] t174314 = true := by
  dsimp only [t174314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195276_ok]
  decide +kernel
def t140420 : CertTree := (.advance 6 8 t174347)
theorem t140420_ok : checkTreeNode 12 85 12 [1,5,0,10,0,3,8,4,0,7,2] [] [] t140420 = true := by
  dsimp only [t140420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174347_ok]
  decide +kernel
def t140419 : CertTree := (.branch false t174343 [(2,t174344),(3,t174345),(6,t174346)])
theorem t140419_ok : checkTreeNode 12 85 12 [1,5,0,0,8,3,0,4,10,7,2] [] [] t140419 = true := by
  dsimp only [t140419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174343_ok,t174344_ok,t174345_ok,t174346_ok]
  decide +kernel
def t140418 : CertTree := (.branch false t174339 [(2,t174340),(3,t174341),(8,t174342)])
theorem t140418_ok : checkTreeNode 12 85 12 [1,5,0,0,8,3,10,4,0,7,2] [] [] t140418 = true := by
  dsimp only [t140418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174339_ok,t174340_ok,t174341_ok,t174342_ok]
  decide +kernel
def t140417 : CertTree := (.branch false t174335 [(2,t174336),(6,t174337),(8,t174338)])
theorem t140417_ok : checkTreeNode 12 85 12 [1,5,0,10,8,3,0,4,0,7,2] [] [] t140417 = true := by
  dsimp only [t140417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174335_ok,t174336_ok,t174337_ok,t174338_ok]
  decide +kernel
def t140416 : CertTree := (.branch false t174331 [(3,t174332),(6,t174333),(8,t174334)])
theorem t140416_ok : checkTreeNode 12 85 12 [1,5,10,0,8,3,0,4,0,7,2] [] [] t140416 = true := by
  dsimp only [t140416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174331_ok,t174332_ok,t174333_ok,t174334_ok]
  decide +kernel
def t140415 : CertTree := (.conflictDup 5 7 7 9)
theorem t140415_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,11,4,10,7,2] [] [] t140415 = true := by
  decide +kernel
def t140414 : CertTree := (.conflictDup 3 5 8 11)
theorem t140414_ok : checkTreeNode 12 85 12 [1,5,0,8,11,3,0,4,10,7,2] [] [] t140414 = true := by
  decide +kernel
def t140413 : CertTree := (.conflictDup 2 4 8 11)
theorem t140413_ok : checkTreeNode 12 85 12 [1,5,11,8,0,3,0,4,10,7,2] [] [] t140413 = true := by
  decide +kernel
def t140412 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140412_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,0,4,10,7,2] [11] [] t140412 = true := by
  decide +kernel
def t140411 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t140411_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,10,4,11,7,2] [] [] t140411 = true := by
  decide +kernel
def t140410 : CertTree := (.conflictDup 4 6 6 8)
theorem t140410_ok : checkTreeNode 12 85 12 [1,5,0,8,11,3,10,4,0,7,2] [] [] t140410 = true := by
  decide +kernel
def t140409 : CertTree := (.conflictDup 0 3 5 8)
theorem t140409_ok : checkTreeNode 12 85 12 [1,5,11,8,0,3,10,4,0,7,2] [] [] t140409 = true := by
  decide +kernel
def t140408 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140408_ok : checkTreeNode 12 85 12 [1,5,0,8,0,3,10,4,0,7,2] [11] [] t140408 = true := by
  decide +kernel
def t140407 : CertTree := (.conflictDup 3 5 8 10)
theorem t140407_ok : checkTreeNode 12 85 12 [1,5,0,8,10,3,0,4,11,7,2] [] [] t140407 = true := by
  decide +kernel
def t140406 : CertTree := (.conflictDup 3 5 5 8)
theorem t140406_ok : checkTreeNode 12 85 12 [1,5,0,8,10,3,11,4,0,7,2] [] [] t140406 = true := by
  decide +kernel
def t140405 : CertTree := (.branch false t174328 [(6,t174329),(8,t174330)])
theorem t140405_ok : checkTreeNode 12 85 12 [1,5,11,8,10,3,0,4,0,7,2] [] [] t140405 = true := by
  dsimp only [t140405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174328_ok,t174329_ok,t174330_ok]
  decide +kernel
def t140404 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140404_ok : checkTreeNode 12 85 12 [1,5,0,8,10,3,0,4,0,7,2] [11] [] t140404 = true := by
  decide +kernel
def t140403 : CertTree := (.conflictDup 2 4 8 10)
theorem t140403_ok : checkTreeNode 12 85 12 [1,5,10,8,0,3,0,4,11,7,2] [] [] t140403 = true := by
  decide +kernel
def t140402 : CertTree := (.conflictDup 1 3 6 8)
theorem t140402_ok : checkTreeNode 12 85 12 [1,5,10,8,0,3,11,4,0,7,2] [] [] t140402 = true := by
  decide +kernel
def t140401 : CertTree := (.branch false t174325 [(6,t174326),(8,t174327)])
theorem t140401_ok : checkTreeNode 12 85 12 [1,5,10,8,11,3,0,4,0,7,2] [] [] t140401 = true := by
  dsimp only [t140401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174325_ok,t174326_ok,t174327_ok]
  decide +kernel
def t140400 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140400_ok : checkTreeNode 12 85 12 [1,5,10,8,0,3,0,4,0,7,2] [11] [] t140400 = true := by
  decide +kernel
def t140399 : CertTree := (.conflictDup 2 4 8 10)
theorem t140399_ok : checkTreeNode 12 85 12 [1,5,8,10,0,3,0,4,11,7,2] [] [] t140399 = true := by
  decide +kernel
def t140398 : CertTree := (.conflictDup 2 4 5 8)
theorem t140398_ok : checkTreeNode 12 85 12 [1,5,8,10,0,3,11,4,0,7,2] [] [] t140398 = true := by
  decide +kernel
def t140397 : CertTree := (.conflictDup 0 3 4 6)
theorem t140397_ok : checkTreeNode 12 85 12 [1,5,8,10,11,3,0,4,0,7,2] [] [] t140397 = true := by
  decide +kernel
def t140396 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140396_ok : checkTreeNode 12 85 12 [1,5,8,10,0,3,0,4,0,7,2] [11] [] t140396 = true := by
  decide +kernel
def t140395 : CertTree := (.advance 7 9 t174324)
theorem t140395_ok : checkTreeNode 12 85 12 [1,5,0,0,7,3,0,4,8,9,2] [] [] t140395 = true := by
  dsimp only [t140395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174324_ok]
  decide +kernel
def t140394 : CertTree := (.conflictDup 3 6 8 10)
theorem t140394_ok : checkTreeNode 12 85 12 [1,5,0,9,7,3,0,4,8,11,2] [] [] t140394 = true := by
  decide +kernel
def t140393 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t140393_ok : checkTreeNode 12 85 12 [1,5,0,9,7,3,11,4,8,0,2] [] [] t140393 = true := by
  decide +kernel
def t140392 : CertTree := (.conflictDup 1 3 3 5)
theorem t140392_ok : checkTreeNode 12 85 12 [1,5,11,9,7,3,0,4,8,0,2] [] [] t140392 = true := by
  decide +kernel
def t140391 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t140391_ok : checkTreeNode 12 85 12 [1,5,0,9,7,3,0,4,8,0,2] [11] [] t140391 = true := by
  decide +kernel
def t140390 : CertTree := (.advance 7 9 t174323)
theorem t140390_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,0,4,8,11,2] [] [] t140390 = true := by
  dsimp only [t140390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174323_ok]
  decide +kernel
def t140389 : CertTree := (.conflictDup 0 3 6 8)
theorem t140389_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,11,4,8,0,2] [] [] t140389 = true := by
  decide +kernel
def t140388 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t140388_ok : checkTreeNode 12 85 12 [1,5,9,11,7,3,0,4,8,0,2] [] [] t140388 = true := by
  decide +kernel
def t140387 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140387_ok : checkTreeNode 12 85 12 [1,5,9,0,7,3,0,4,8,0,2] [11] [] t140387 = true := by
  decide +kernel
def t140386 : CertTree := (.branch false t174319 [(2,t174320),(6,t174321),(8,t174322)])
theorem t140386_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,0,4,0,9,2] [] [] t140386 = true := by
  dsimp only [t140386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174319_ok,t174320_ok,t174321_ok,t174322_ok]
  decide +kernel
def t140385 : CertTree := (.conflictDup 7 9 9 11)
theorem t140385_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,0,4,9,11,2] [] [] t140385 = true := by
  decide +kernel
def t140384 : CertTree := (.conflictDup 3 5 6 8)
theorem t140384_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,11,4,9,0,2] [] [] t140384 = true := by
  decide +kernel
def t140383 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t140383_ok : checkTreeNode 12 85 12 [1,5,11,8,7,3,0,4,9,0,2] [] [] t140383 = true := by
  decide +kernel
def t140382 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t140382_ok : checkTreeNode 12 85 12 [1,5,0,8,7,3,0,4,9,0,2] [11] [] t140382 = true := by
  decide +kernel
def t140381 : CertTree := (.branch false t174315 [(3,t174316),(6,t174317),(8,t174318)])
theorem t140381_ok : checkTreeNode 12 85 12 [1,5,8,0,7,3,0,4,0,9,2] [] [] t140381 = true := by
  dsimp only [t140381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174315_ok,t174316_ok,t174317_ok,t174318_ok]
  decide +kernel
def t140380 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t140380_ok : checkTreeNode 12 85 12 [1,5,0,7,0,3,11,4,9,8,2] [] [] t140380 = true := by
  decide +kernel
def t140379 : CertTree := (.conflictDup 3 6 7 10)
theorem t140379_ok : checkTreeNode 12 85 12 [1,5,0,7,11,3,0,4,9,8,2] [] [] t140379 = true := by
  decide +kernel
def t140378 : CertTree := (.conflictDup 0 3 8 10)
theorem t140378_ok : checkTreeNode 12 85 12 [1,5,11,7,0,3,0,4,9,8,2] [] [] t140378 = true := by
  decide +kernel
def t140377 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140377_ok : checkTreeNode 12 85 12 [1,5,0,7,0,3,0,4,9,8,2] [11] [] t140377 = true := by
  decide +kernel
def t140376 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t140376_ok : checkTreeNode 12 85 12 [1,5,0,7,0,3,9,4,11,8,2] [] [] t140376 = true := by
  decide +kernel
def t140375 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t140375_ok : checkTreeNode 12 85 12 [1,5,0,7,11,3,9,4,0,8,2] [] [] t140375 = true := by
  decide +kernel
def t140374 : CertTree := (.conflictDup 1 3 5 8)
theorem t140374_ok : checkTreeNode 12 85 12 [1,5,11,7,0,3,9,4,0,8,2] [] [] t140374 = true := by
  decide +kernel
def t140373 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140373_ok : checkTreeNode 12 85 12 [1,5,0,7,0,3,9,4,0,8,2] [11] [] t140373 = true := by
  decide +kernel
def t140372 : CertTree := (.conflictDup 3 6 8 10)
theorem t140372_ok : checkTreeNode 12 85 12 [1,5,0,7,9,3,0,4,11,8,2] [] [] t140372 = true := by
  decide +kernel
def t140371 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t140371_ok : checkTreeNode 12 85 12 [1,5,0,7,9,3,11,4,0,8,2] [] [] t140371 = true := by
  decide +kernel
def t140370 : CertTree := (.conflictDup 1 3 3 5)
theorem t140370_ok : checkTreeNode 12 85 12 [1,5,11,7,9,3,0,4,0,8,2] [] [] t140370 = true := by
  decide +kernel
def t140369 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140369_ok : checkTreeNode 12 85 12 [1,5,0,7,9,3,0,4,0,8,2] [11] [] t140369 = true := by
  decide +kernel
def t140368 : CertTree := (.conflictDup 1 4 8 11)
theorem t140368_ok : checkTreeNode 12 85 12 [1,5,9,7,0,3,0,4,11,8,2] [] [] t140368 = true := by
  decide +kernel
def t140367 : CertTree := (.conflictDup 0 3 6 8)
theorem t140367_ok : checkTreeNode 12 85 12 [1,5,9,7,0,3,11,4,0,8,2] [] [] t140367 = true := by
  decide +kernel
def t140366 : CertTree := (.conflictDup 1 3 4 6)
theorem t140366_ok : checkTreeNode 12 85 12 [1,5,9,7,11,3,0,4,0,8,2] [] [] t140366 = true := by
  decide +kernel
def t140365 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140365_ok : checkTreeNode 12 85 12 [1,5,9,7,0,3,0,4,0,8,2] [11] [] t140365 = true := by
  decide +kernel
def t140364 : CertTree := (.advance 9 11 t174314)
theorem t140364_ok : checkTreeNode 12 85 12 [1,5,0,7,8,3,0,4,9,10,2] [] [] t140364 = true := by
  dsimp only [t140364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174314_ok]
  decide +kernel
def t140363 : CertTree := (.conflictDup 1 4 8 11)
theorem t140363_ok : checkTreeNode 12 85 12 [1,5,7,9,0,3,0,4,11,8,2] [] [] t140363 = true := by
  decide +kernel
def t140362 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t140362_ok : checkTreeNode 12 85 12 [1,5,7,9,0,3,11,4,0,8,2] [] [] t140362 = true := by
  decide +kernel
def t140361 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t140361_ok : checkTreeNode 12 85 12 [1,5,7,9,11,3,0,4,0,8,2] [] [] t140361 = true := by
  decide +kernel
def t140360 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140360_ok : checkTreeNode 12 85 12 [1,5,7,9,0,3,0,4,0,8,2] [11] [] t140360 = true := by
  decide +kernel
def t101560 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t101560_ok : checkTreeNode 12 85 11 [1,5,0,0,0,3,8,4,10,7,2] [] [] t101560 = true := by
  decide +kernel
def t101559 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t101559_ok : checkTreeNode 12 85 11 [1,5,0,0,10,3,8,4,0,7,2] [] [] t101559 = true := by
  decide +kernel
def t101558 : CertTree := (.advance 5 7 t140420)
theorem t101558_ok : checkTreeNode 12 85 11 [1,5,0,10,0,3,8,4,0,7,2] [] [] t101558 = true := by
  dsimp only [t101558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140420_ok]
  decide +kernel
def t101557 : CertTree := (.conflictDup 1 3 5 8)
theorem t101557_ok : checkTreeNode 12 85 11 [1,5,10,0,0,3,8,4,0,7,2] [] [] t101557 = true := by
  decide +kernel
def t101556 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t101556_ok : checkTreeNode 12 85 11 [1,5,0,0,0,3,8,4,0,7,2] [10] [] t101556 = true := by
  decide +kernel
def t101555 : CertTree := (.advance 4 6 t140419)
theorem t101555_ok : checkTreeNode 12 85 11 [1,5,0,0,8,3,0,4,10,7,2] [] [] t101555 = true := by
  dsimp only [t101555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140419_ok]
  decide +kernel
def t101554 : CertTree := (.advance 4 6 t140418)
theorem t101554_ok : checkTreeNode 12 85 11 [1,5,0,0,8,3,10,4,0,7,2] [] [] t101554 = true := by
  dsimp only [t101554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140418_ok]
  decide +kernel
def t101553 : CertTree := (.advance 4 6 t140417)
theorem t101553_ok : checkTreeNode 12 85 11 [1,5,0,10,8,3,0,4,0,7,2] [] [] t101553 = true := by
  dsimp only [t101553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140417_ok]
  decide +kernel
def t101552 : CertTree := (.advance 4 6 t140416)
theorem t101552_ok : checkTreeNode 12 85 11 [1,5,10,0,8,3,0,4,0,7,2] [] [] t101552 = true := by
  dsimp only [t101552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140416_ok]
  decide +kernel
def t101551 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t101551_ok : checkTreeNode 12 85 11 [1,5,0,0,8,3,0,4,0,7,2] [10] [] t101551 = true := by
  decide +kernel
def t101550 : CertTree := (.branch false t140412 [(2,t140413),(4,t140414),(6,t140415)])
theorem t101550_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,0,4,10,7,2] [] [] t101550 = true := by
  dsimp only [t101550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140412_ok,t140413_ok,t140414_ok,t140415_ok]
  decide +kernel
def t101549 : CertTree := (.branch false t140408 [(2,t140409),(4,t140410),(8,t140411)])
theorem t101549_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,10,4,0,7,2] [] [] t101549 = true := by
  dsimp only [t101549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140408_ok,t140409_ok,t140410_ok,t140411_ok]
  decide +kernel
def t101548 : CertTree := (.branch false t140404 [(2,t140405),(6,t140406),(8,t140407)])
theorem t101548_ok : checkTreeNode 12 85 11 [1,5,0,8,10,3,0,4,0,7,2] [] [] t101548 = true := by
  dsimp only [t101548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140404_ok,t140405_ok,t140406_ok,t140407_ok]
  decide +kernel
def t101547 : CertTree := (.branch false t140400 [(4,t140401),(6,t140402),(8,t140403)])
theorem t101547_ok : checkTreeNode 12 85 11 [1,5,10,8,0,3,0,4,0,7,2] [] [] t101547 = true := by
  dsimp only [t101547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140400_ok,t140401_ok,t140402_ok,t140403_ok]
  decide +kernel
def t101546 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101546_ok : checkTreeNode 12 85 11 [1,5,0,8,0,3,0,4,0,7,2] [10] [] t101546 = true := by
  decide +kernel
def t101545 : CertTree := (.conflictDup 0 3 7 9)
theorem t101545_ok : checkTreeNode 12 85 11 [1,5,8,0,0,3,0,4,10,7,2] [] [] t101545 = true := by
  decide +kernel
def t101544 : CertTree := (.conflictDup 0 3 6 8)
theorem t101544_ok : checkTreeNode 12 85 11 [1,5,8,0,0,3,10,4,0,7,2] [] [] t101544 = true := by
  decide +kernel
def t101543 : CertTree := (.conflictDup 1 3 4 6)
theorem t101543_ok : checkTreeNode 12 85 11 [1,5,8,0,10,3,0,4,0,7,2] [] [] t101543 = true := by
  decide +kernel
def t101542 : CertTree := (.branch false t140396 [(4,t140397),(6,t140398),(8,t140399)])
theorem t101542_ok : checkTreeNode 12 85 11 [1,5,8,10,0,3,0,4,0,7,2] [] [] t101542 = true := by
  dsimp only [t101542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140396_ok,t140397_ok,t140398_ok,t140399_ok]
  decide +kernel
def t101541 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t101541_ok : checkTreeNode 12 85 11 [1,5,8,0,0,3,0,4,0,7,2] [10] [] t101541 = true := by
  decide +kernel
def t101540 : CertTree := (.conflictDup 4 6 9 11)
theorem t101540_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,0,4,7,10,2] [] [] t101540 = true := by
  decide +kernel
def t101539 : CertTree := (.conflictDup 3 5 5 8)
theorem t101539_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,10,4,7,0,2] [] [] t101539 = true := by
  decide +kernel
def t101538 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t101538_ok : checkTreeNode 12 85 11 [1,5,10,8,9,3,0,4,7,0,2] [] [] t101538 = true := by
  decide +kernel
def t101537 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101537_ok : checkTreeNode 12 85 11 [1,5,0,8,9,3,0,4,7,0,2] [10] [] t101537 = true := by
  decide +kernel
def t101536 : CertTree := (.conflictDup 4 6 9 11)
theorem t101536_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,0,4,7,10,2] [] [] t101536 = true := by
  decide +kernel
def t101535 : CertTree := (.conflictDup 0 3 6 8)
theorem t101535_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,10,4,7,0,2] [] [] t101535 = true := by
  decide +kernel
def t101534 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t101534_ok : checkTreeNode 12 85 11 [1,5,8,10,9,3,0,4,7,0,2] [] [] t101534 = true := by
  decide +kernel
def t101533 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t101533_ok : checkTreeNode 12 85 11 [1,5,8,0,9,3,0,4,7,0,2] [10] [] t101533 = true := by
  decide +kernel
def t101532 : CertTree := (.advance 9 11 t140395)
theorem t101532_ok : checkTreeNode 12 85 11 [1,5,0,0,7,3,0,4,8,9,2] [] [] t101532 = true := by
  dsimp only [t101532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140395_ok]
  decide +kernel
def t101531 : CertTree := (.branch false t140391 [(2,t140392),(6,t140393),(9,t140394)])
theorem t101531_ok : checkTreeNode 12 85 11 [1,5,0,9,7,3,0,4,8,0,2] [] [] t101531 = true := by
  dsimp only [t101531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140391_ok,t140392_ok,t140393_ok,t140394_ok]
  decide +kernel
def t101530 : CertTree := (.branch false t140387 [(3,t140388),(6,t140389),(9,t140390)])
theorem t101530_ok : checkTreeNode 12 85 11 [1,5,9,0,7,3,0,4,8,0,2] [] [] t101530 = true := by
  dsimp only [t101530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140387_ok,t140388_ok,t140389_ok,t140390_ok]
  decide +kernel
def t101529 : CertTree := (.advance 9 11 t140386)
theorem t101529_ok : checkTreeNode 12 85 11 [1,5,0,8,7,3,0,4,0,9,2] [] [] t101529 = true := by
  dsimp only [t101529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140386_ok]
  decide +kernel
def t101528 : CertTree := (.branch false t140382 [(2,t140383),(6,t140384),(9,t140385)])
theorem t101528_ok : checkTreeNode 12 85 11 [1,5,0,8,7,3,0,4,9,0,2] [] [] t101528 = true := by
  dsimp only [t101528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140382_ok,t140383_ok,t140384_ok,t140385_ok]
  decide +kernel
def t101527 : CertTree := (.advance 9 11 t140381)
theorem t101527_ok : checkTreeNode 12 85 11 [1,5,8,0,7,3,0,4,0,9,2] [] [] t101527 = true := by
  dsimp only [t101527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140381_ok]
  decide +kernel
def t101526 : CertTree := (.branch false t140377 [(2,t140378),(4,t140379),(6,t140380)])
theorem t101526_ok : checkTreeNode 12 85 11 [1,5,0,7,0,3,0,4,9,8,2] [] [] t101526 = true := by
  dsimp only [t101526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140377_ok,t140378_ok,t140379_ok,t140380_ok]
  decide +kernel
def t101525 : CertTree := (.branch false t140373 [(2,t140374),(4,t140375),(8,t140376)])
theorem t101525_ok : checkTreeNode 12 85 11 [1,5,0,7,0,3,9,4,0,8,2] [] [] t101525 = true := by
  dsimp only [t101525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140373_ok,t140374_ok,t140375_ok,t140376_ok]
  decide +kernel
def t101524 : CertTree := (.branch false t140369 [(2,t140370),(6,t140371),(8,t140372)])
theorem t101524_ok : checkTreeNode 12 85 11 [1,5,0,7,9,3,0,4,0,8,2] [] [] t101524 = true := by
  dsimp only [t101524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140369_ok,t140370_ok,t140371_ok,t140372_ok]
  decide +kernel
def t101523 : CertTree := (.branch false t140365 [(4,t140366),(6,t140367),(8,t140368)])
theorem t101523_ok : checkTreeNode 12 85 11 [1,5,9,7,0,3,0,4,0,8,2] [] [] t101523 = true := by
  dsimp only [t101523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140365_ok,t140366_ok,t140367_ok,t140368_ok]
  decide +kernel
def t101522 : CertTree := (.conflictDup 5 8 8 10)
theorem t101522_ok : checkTreeNode 12 85 11 [1,5,0,7,0,3,10,4,8,9,2] [] [] t101522 = true := by
  decide +kernel
def t101521 : CertTree := (.conflictDup 3 5 8 10)
theorem t101521_ok : checkTreeNode 12 85 11 [1,5,0,7,10,3,0,4,8,9,2] [] [] t101521 = true := by
  decide +kernel
def t101520 : CertTree := (.conflictDup 2 4 8 10)
theorem t101520_ok : checkTreeNode 12 85 11 [1,5,10,7,0,3,0,4,8,9,2] [] [] t101520 = true := by
  decide +kernel
def t101519 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101519_ok : checkTreeNode 12 85 11 [1,5,0,7,0,3,0,4,8,9,2] [10] [] t101519 = true := by
  decide +kernel
def t101518 : CertTree := (.advance 4 6 t140364)
theorem t101518_ok : checkTreeNode 12 85 11 [1,5,0,7,8,3,0,4,9,10,2] [] [] t101518 = true := by
  dsimp only [t101518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140364_ok]
  decide +kernel
def t101517 : CertTree := (.conflictDup 5 7 7 9)
theorem t101517_ok : checkTreeNode 12 85 11 [1,5,0,7,8,3,10,4,9,0,2] [] [] t101517 = true := by
  decide +kernel
def t101516 : CertTree := (.conflictDup 1 3 3 5)
theorem t101516_ok : checkTreeNode 12 85 11 [1,5,10,7,8,3,0,4,9,0,2] [] [] t101516 = true := by
  decide +kernel
def t101515 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t101515_ok : checkTreeNode 12 85 11 [1,5,0,7,8,3,0,4,9,0,2] [10] [] t101515 = true := by
  decide +kernel
def t101514 : CertTree := (.branch false t140360 [(4,t140361),(6,t140362),(8,t140363)])
theorem t101514_ok : checkTreeNode 12 85 11 [1,5,7,9,0,3,0,4,0,8,2] [] [] t101514 = true := by
  dsimp only [t101514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140360_ok,t140361_ok,t140362_ok,t140363_ok]
  decide +kernel
def t63585 : CertTree := (.branch false t101556 [(2,t101557),(3,t101558),(4,t101559),(8,t101560)])
theorem t63585_ok : checkTreeNode 12 85 10 [1,5,0,0,0,3,8,4,0,7,2] [] [] t63585 = true := by
  dsimp only [t63585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101556_ok,t101557_ok,t101558_ok,t101559_ok,t101560_ok]
  decide +kernel
def t63584 : CertTree := (.branch false t101551 [(2,t101552),(3,t101553),(6,t101554),(8,t101555)])
theorem t63584_ok : checkTreeNode 12 85 10 [1,5,0,0,8,3,0,4,0,7,2] [] [] t63584 = true := by
  dsimp only [t63584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101551_ok,t101552_ok,t101553_ok,t101554_ok,t101555_ok]
  decide +kernel
def t63583 : CertTree := (.branch false t101546 [(2,t101547),(4,t101548),(6,t101549),(8,t101550)])
theorem t63583_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,0,4,0,7,2] [] [] t63583 = true := by
  dsimp only [t63583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101546_ok,t101547_ok,t101548_ok,t101549_ok,t101550_ok]
  decide +kernel
def t63582 : CertTree := (.branch false t101541 [(3,t101542),(4,t101543),(6,t101544),(8,t101545)])
theorem t63582_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,0,4,0,7,2] [] [] t63582 = true := by
  dsimp only [t63582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101541_ok,t101542_ok,t101543_ok,t101544_ok,t101545_ok]
  decide +kernel
def t63581 : CertTree := (.conflictDup 7 9 9 11)
theorem t63581_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,0,4,7,9,2] [] [] t63581 = true := by
  decide +kernel
def t63580 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63580_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,9,4,7,0,2] [] [] t63580 = true := by
  decide +kernel
def t63579 : CertTree := (.branch false t101537 [(2,t101538),(6,t101539),(9,t101540)])
theorem t63579_ok : checkTreeNode 12 85 10 [1,5,0,8,9,3,0,4,7,0,2] [] [] t63579 = true := by
  dsimp only [t63579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101537_ok,t101538_ok,t101539_ok,t101540_ok]
  decide +kernel
def t63578 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63578_ok : checkTreeNode 12 85 10 [1,5,9,8,0,3,0,4,7,0,2] [] [] t63578 = true := by
  decide +kernel
def t63577 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63577_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,0,4,7,0,2] [9] [] t63577 = true := by
  decide +kernel
def t63576 : CertTree := (.conflictDup 7 9 9 11)
theorem t63576_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,0,4,7,9,2] [] [] t63576 = true := by
  decide +kernel
def t63575 : CertTree := (.conflictDup 1 3 6 8)
theorem t63575_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,9,4,7,0,2] [] [] t63575 = true := by
  decide +kernel
def t63574 : CertTree := (.branch false t101533 [(3,t101534),(6,t101535),(9,t101536)])
theorem t63574_ok : checkTreeNode 12 85 10 [1,5,8,0,9,3,0,4,7,0,2] [] [] t63574 = true := by
  dsimp only [t63574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101533_ok,t101534_ok,t101535_ok,t101536_ok]
  decide +kernel
def t63573 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63573_ok : checkTreeNode 12 85 10 [1,5,8,9,0,3,0,4,7,0,2] [] [] t63573 = true := by
  decide +kernel
def t63572 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t63572_ok : checkTreeNode 12 85 10 [1,5,8,0,0,3,0,4,7,0,2] [9] [] t63572 = true := by
  decide +kernel
def t63571 : CertTree := (.conflictDup 6 8 9 11)
theorem t63571_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,7,4,0,9,2] [] [] t63571 = true := by
  decide +kernel
def t63570 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63570_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,7,4,9,0,2] [] [] t63570 = true := by
  decide +kernel
def t63569 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t63569_ok : checkTreeNode 12 85 10 [1,5,0,8,9,3,7,4,0,0,2] [] [] t63569 = true := by
  decide +kernel
def t63568 : CertTree := (.conflictDup 1 3 5 8)
theorem t63568_ok : checkTreeNode 12 85 10 [1,5,9,8,0,3,7,4,0,0,2] [] [] t63568 = true := by
  decide +kernel
def t63567 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63567_ok : checkTreeNode 12 85 10 [1,5,0,8,0,3,7,4,0,0,2] [9] [] t63567 = true := by
  decide +kernel
def t63566 : CertTree := (.advance 4 6 t101532)
theorem t63566_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,0,4,8,9,2] [] [] t63566 = true := by
  dsimp only [t63566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101532_ok]
  decide +kernel
def t63565 : CertTree := (.conflictDup 5 7 7 9)
theorem t63565_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,9,4,8,0,2] [] [] t63565 = true := by
  decide +kernel
def t63564 : CertTree := (.advance 4 6 t101531)
theorem t63564_ok : checkTreeNode 12 85 10 [1,5,0,9,7,3,0,4,8,0,2] [] [] t63564 = true := by
  dsimp only [t63564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101531_ok]
  decide +kernel
def t63563 : CertTree := (.advance 4 6 t101530)
theorem t63563_ok : checkTreeNode 12 85 10 [1,5,9,0,7,3,0,4,8,0,2] [] [] t63563 = true := by
  dsimp only [t63563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101530_ok]
  decide +kernel
def t63562 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t63562_ok : checkTreeNode 12 85 10 [1,5,0,0,7,3,0,4,8,0,2] [9] [] t63562 = true := by
  decide +kernel
def t63561 : CertTree := (.advance 4 6 t101529)
theorem t63561_ok : checkTreeNode 12 85 10 [1,5,0,8,7,3,0,4,0,9,2] [] [] t63561 = true := by
  dsimp only [t63561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101529_ok]
  decide +kernel
def t63560 : CertTree := (.advance 4 6 t101528)
theorem t63560_ok : checkTreeNode 12 85 10 [1,5,0,8,7,3,0,4,9,0,2] [] [] t63560 = true := by
  dsimp only [t63560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101528_ok]
  decide +kernel
def t63559 : CertTree := (.dual 40 [(2,p 0xbae5a502d271693094944a483c718838c2),(1,p 0xbae4a5024418820c2),(4,p 0x5c94a418c6),(4,p 0x2e4a52)] [])
theorem t63559_ok : checkTreeNode 12 85 10 [1,5,0,8,7,3,9,4,0,0,2] [] [] t63559 = true := by
  decide +kernel
def t63558 : CertTree := (.conflictDup 0 3 3 5)
theorem t63558_ok : checkTreeNode 12 85 10 [1,5,9,8,7,3,0,4,0,0,2] [] [] t63558 = true := by
  decide +kernel
def t63557 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t63557_ok : checkTreeNode 12 85 10 [1,5,0,8,7,3,0,4,0,0,2] [9] [] t63557 = true := by
  decide +kernel
def t63556 : CertTree := (.advance 4 6 t101527)
theorem t63556_ok : checkTreeNode 12 85 10 [1,5,8,0,7,3,0,4,0,9,2] [] [] t63556 = true := by
  dsimp only [t63556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101527_ok]
  decide +kernel
def t63555 : CertTree := (.conflictDup 1 3 7 9)
theorem t63555_ok : checkTreeNode 12 85 10 [1,5,8,0,7,3,0,4,9,0,2] [] [] t63555 = true := by
  decide +kernel
def t63554 : CertTree := (.conflictDup 1 3 6 8)
theorem t63554_ok : checkTreeNode 12 85 10 [1,5,8,0,7,3,9,4,0,0,2] [] [] t63554 = true := by
  decide +kernel
def t63553 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t63553_ok : checkTreeNode 12 85 10 [1,5,8,9,7,3,0,4,0,0,2] [] [] t63553 = true := by
  decide +kernel
def t63552 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t63552_ok : checkTreeNode 12 85 10 [1,5,8,0,7,3,0,4,0,0,2] [9] [] t63552 = true := by
  decide +kernel
def t63551 : CertTree := (.advance 9 11 t101526)
theorem t63551_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,4,9,8,2] [] [] t63551 = true := by
  dsimp only [t63551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101526_ok]
  decide +kernel
def t63550 : CertTree := (.advance 9 11 t101525)
theorem t63550_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,9,4,0,8,2] [] [] t63550 = true := by
  dsimp only [t63550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101525_ok]
  decide +kernel
def t63549 : CertTree := (.advance 9 11 t101524)
theorem t63549_ok : checkTreeNode 12 85 10 [1,5,0,7,9,3,0,4,0,8,2] [] [] t63549 = true := by
  dsimp only [t63549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101524_ok]
  decide +kernel
def t63548 : CertTree := (.advance 9 11 t101523)
theorem t63548_ok : checkTreeNode 12 85 10 [1,5,9,7,0,3,0,4,0,8,2] [] [] t63548 = true := by
  dsimp only [t63548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101523_ok]
  decide +kernel
def t63547 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t63547_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,4,0,8,2] [9] [] t63547 = true := by
  decide +kernel
def t63546 : CertTree := (.branch false t101519 [(2,t101520),(4,t101521),(6,t101522)])
theorem t63546_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,4,8,9,2] [] [] t63546 = true := by
  dsimp only [t63546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101519_ok,t101520_ok,t101521_ok,t101522_ok]
  decide +kernel
def t63545 : CertTree := (.conflictDup 5 7 7 9)
theorem t63545_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,9,4,8,0,2] [] [] t63545 = true := by
  decide +kernel
def t63544 : CertTree := (.conflictDup 4 6 7 9)
theorem t63544_ok : checkTreeNode 12 85 10 [1,5,0,7,9,3,0,4,8,0,2] [] [] t63544 = true := by
  decide +kernel
def t63543 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63543_ok : checkTreeNode 12 85 10 [1,5,9,7,0,3,0,4,8,0,2] [] [] t63543 = true := by
  decide +kernel
def t63542 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63542_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,0,4,8,0,2] [9] [] t63542 = true := by
  decide +kernel
def t63541 : CertTree := (.conflictDup 5 7 9 11)
theorem t63541_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,8,4,0,9,2] [] [] t63541 = true := by
  decide +kernel
def t63540 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t63540_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,8,4,9,0,2] [] [] t63540 = true := by
  decide +kernel
def t63539 : CertTree := (.conflictDup 4 6 6 8)
theorem t63539_ok : checkTreeNode 12 85 10 [1,5,0,7,9,3,8,4,0,0,2] [] [] t63539 = true := by
  decide +kernel
def t63538 : CertTree := (.conflictDup 0 3 5 8)
theorem t63538_ok : checkTreeNode 12 85 10 [1,5,9,7,0,3,8,4,0,0,2] [] [] t63538 = true := by
  decide +kernel
def t63537 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63537_ok : checkTreeNode 12 85 10 [1,5,0,7,0,3,8,4,0,0,2] [9] [] t63537 = true := by
  decide +kernel
def t63536 : CertTree := (.conflictDup 4 6 9 11)
theorem t63536_ok : checkTreeNode 12 85 10 [1,5,0,7,8,3,0,4,0,9,2] [] [] t63536 = true := by
  decide +kernel
def t63535 : CertTree := (.branch false t101515 [(2,t101516),(6,t101517),(9,t101518)])
theorem t63535_ok : checkTreeNode 12 85 10 [1,5,0,7,8,3,0,4,9,0,2] [] [] t63535 = true := by
  dsimp only [t63535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101515_ok,t101516_ok,t101517_ok,t101518_ok]
  decide +kernel
def t63534 : CertTree := (.dual 40 [(2,p 0xbae5a502d271693094944a483c718838c2),(1,p 0xbae4a5024418820c2),(4,p 0x5c94a418c6),(4,p 0x2e4a52)] [])
theorem t63534_ok : checkTreeNode 12 85 10 [1,5,0,7,8,3,9,4,0,0,2] [] [] t63534 = true := by
  decide +kernel
def t63533 : CertTree := (.conflictDup 0 3 3 5)
theorem t63533_ok : checkTreeNode 12 85 10 [1,5,9,7,8,3,0,4,0,0,2] [] [] t63533 = true := by
  decide +kernel
def t63532 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t63532_ok : checkTreeNode 12 85 10 [1,5,0,7,8,3,0,4,0,0,2] [9] [] t63532 = true := by
  decide +kernel
def t63531 : CertTree := (.conflictDup 0 3 7 9)
theorem t63531_ok : checkTreeNode 12 85 10 [1,5,7,0,0,3,0,4,9,8,2] [] [] t63531 = true := by
  decide +kernel
def t63530 : CertTree := (.conflictDup 0 3 6 8)
theorem t63530_ok : checkTreeNode 12 85 10 [1,5,7,0,0,3,9,4,0,8,2] [] [] t63530 = true := by
  decide +kernel
def t63529 : CertTree := (.conflictDup 1 3 4 6)
theorem t63529_ok : checkTreeNode 12 85 10 [1,5,7,0,9,3,0,4,0,8,2] [] [] t63529 = true := by
  decide +kernel
def t63528 : CertTree := (.advance 9 11 t101514)
theorem t63528_ok : checkTreeNode 12 85 10 [1,5,7,9,0,3,0,4,0,8,2] [] [] t63528 = true := by
  dsimp only [t63528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101514_ok]
  decide +kernel
def t63527 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t63527_ok : checkTreeNode 12 85 10 [1,5,7,0,0,3,0,4,0,8,2] [9] [] t63527 = true := by
  decide +kernel
def t63526 : CertTree := (.conflictDup 4 6 9 11)
theorem t63526_ok : checkTreeNode 12 85 10 [1,5,7,0,8,3,0,4,0,9,2] [] [] t63526 = true := by
  decide +kernel
def t63525 : CertTree := (.conflictDup 0 3 7 9)
theorem t63525_ok : checkTreeNode 12 85 10 [1,5,7,0,8,3,0,4,9,0,2] [] [] t63525 = true := by
  decide +kernel
def t63524 : CertTree := (.conflictDup 0 3 6 8)
theorem t63524_ok : checkTreeNode 12 85 10 [1,5,7,0,8,3,9,4,0,0,2] [] [] t63524 = true := by
  decide +kernel
def t63523 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t63523_ok : checkTreeNode 12 85 10 [1,5,7,9,8,3,0,4,0,0,2] [] [] t63523 = true := by
  decide +kernel
def t63522 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t63522_ok : checkTreeNode 12 85 10 [1,5,7,0,8,3,0,4,0,0,2] [9] [] t63522 = true := by
  decide +kernel
def t33936 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t33936_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,4,8,7,2] [] [] t33936 = true := by
  decide +kernel
def t33935 : CertTree := (.advance 9 11 t63585)
theorem t33935_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,8,4,0,7,2] [] [] t33935 = true := by
  dsimp only [t33935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63585_ok]
  decide +kernel
def t33934 : CertTree := (.advance 9 11 t63584)
theorem t33934_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,0,4,0,7,2] [] [] t33934 = true := by
  dsimp only [t33934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63584_ok]
  decide +kernel
def t33933 : CertTree := (.advance 9 11 t63583)
theorem t33933_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,0,4,0,7,2] [] [] t33933 = true := by
  dsimp only [t33933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63583_ok]
  decide +kernel
def t33932 : CertTree := (.advance 9 11 t63582)
theorem t33932_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,0,4,0,7,2] [] [] t33932 = true := by
  dsimp only [t33932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63582_ok]
  decide +kernel
def t33931 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t33931_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,4,0,7,2] [8] [] t33931 = true := by
  decide +kernel
def t33930 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t33930_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,4,7,8,2] [] [] t33930 = true := by
  decide +kernel
def t33929 : CertTree := (.conflictDup 5 7 7 9)
theorem t33929_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,8,4,7,0,2] [] [] t33929 = true := by
  decide +kernel
def t33928 : CertTree := (.conflictDup 4 6 7 9)
theorem t33928_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,0,4,7,0,2] [] [] t33928 = true := by
  decide +kernel
def t33927 : CertTree := (.branch false t63577 [(2,t63578),(4,t63579),(6,t63580),(9,t63581)])
theorem t33927_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,0,4,7,0,2] [] [] t33927 = true := by
  dsimp only [t33927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63577_ok,t63578_ok,t63579_ok,t63580_ok,t63581_ok]
  decide +kernel
def t33926 : CertTree := (.branch false t63572 [(3,t63573),(4,t63574),(6,t63575),(9,t63576)])
theorem t33926_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,0,4,7,0,2] [] [] t33926 = true := by
  dsimp only [t33926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63572_ok,t63573_ok,t63574_ok,t63575_ok,t63576_ok]
  decide +kernel
def t33925 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t33925_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,0,4,7,0,2] [8] [] t33925 = true := by
  decide +kernel
def t33924 : CertTree := (.conflictDup 5 7 9 11)
theorem t33924_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,7,4,0,8,2] [] [] t33924 = true := by
  decide +kernel
def t33923 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t33923_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,7,4,8,0,2] [] [] t33923 = true := by
  decide +kernel
def t33922 : CertTree := (.conflictDup 4 6 6 8)
theorem t33922_ok : checkTreeNode 12 85 9 [1,5,0,0,8,3,7,4,0,0,2] [] [] t33922 = true := by
  decide +kernel
def t33921 : CertTree := (.branch false t63567 [(2,t63568),(4,t63569),(8,t63570),(9,t63571)])
theorem t33921_ok : checkTreeNode 12 85 9 [1,5,0,8,0,3,7,4,0,0,2] [] [] t33921 = true := by
  dsimp only [t33921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63567_ok,t63568_ok,t63569_ok,t63570_ok,t63571_ok]
  decide +kernel
def t33920 : CertTree := (.conflictDup 0 3 5 8)
theorem t33920_ok : checkTreeNode 12 85 9 [1,5,8,0,0,3,7,4,0,0,2] [] [] t33920 = true := by
  decide +kernel
def t33919 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t33919_ok : checkTreeNode 12 85 9 [1,5,0,0,0,3,7,4,0,0,2] [8] [] t33919 = true := by
  decide +kernel
def t33918 : CertTree := (.conflictDup 4 6 9 11)
theorem t33918_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,4,0,8,2] [] [] t33918 = true := by
  decide +kernel
def t33917 : CertTree := (.branch false t63562 [(2,t63563),(3,t63564),(6,t63565),(9,t63566)])
theorem t33917_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,4,8,0,2] [] [] t33917 = true := by
  dsimp only [t33917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63562_ok,t63563_ok,t63564_ok,t63565_ok,t63566_ok]
  decide +kernel
def t33916 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t33916_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,8,4,0,0,2] [] [] t33916 = true := by
  decide +kernel
def t33915 : CertTree := (.branch false t63557 [(2,t63558),(6,t63559),(8,t63560),(9,t63561)])
theorem t33915_ok : checkTreeNode 12 85 9 [1,5,0,8,7,3,0,4,0,0,2] [] [] t33915 = true := by
  dsimp only [t33915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63557_ok,t63558_ok,t63559_ok,t63560_ok,t63561_ok]
  decide +kernel
def t33914 : CertTree := (.branch false t63552 [(3,t63553),(6,t63554),(8,t63555),(9,t63556)])
theorem t33914_ok : checkTreeNode 12 85 9 [1,5,8,0,7,3,0,4,0,0,2] [] [] t33914 = true := by
  dsimp only [t33914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63552_ok,t63553_ok,t63554_ok,t63555_ok,t63556_ok]
  decide +kernel
def t33913 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t33913_ok : checkTreeNode 12 85 9 [1,5,0,0,7,3,0,4,0,0,2] [8] [] t33913 = true := by
  decide +kernel
def t33912 : CertTree := (.branch false t63547 [(2,t63548),(4,t63549),(6,t63550),(8,t63551)])
theorem t33912_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,4,0,8,2] [] [] t33912 = true := by
  dsimp only [t33912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63547_ok,t63548_ok,t63549_ok,t63550_ok,t63551_ok]
  decide +kernel
def t33911 : CertTree := (.branch false t63542 [(2,t63543),(4,t63544),(6,t63545),(9,t63546)])
theorem t33911_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,4,8,0,2] [] [] t33911 = true := by
  dsimp only [t33911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63542_ok,t63543_ok,t63544_ok,t63545_ok,t63546_ok]
  decide +kernel
def t33910 : CertTree := (.branch false t63537 [(2,t63538),(4,t63539),(8,t63540),(9,t63541)])
theorem t33910_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,8,4,0,0,2] [] [] t33910 = true := by
  dsimp only [t33910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63537_ok,t63538_ok,t63539_ok,t63540_ok,t63541_ok]
  decide +kernel
def t33909 : CertTree := (.branch false t63532 [(2,t63533),(6,t63534),(8,t63535),(9,t63536)])
theorem t33909_ok : checkTreeNode 12 85 9 [1,5,0,7,8,3,0,4,0,0,2] [] [] t33909 = true := by
  dsimp only [t33909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63532_ok,t63533_ok,t63534_ok,t63535_ok,t63536_ok]
  decide +kernel
def t33908 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t33908_ok : checkTreeNode 12 85 9 [1,5,8,7,0,3,0,4,0,0,2] [] [] t33908 = true := by
  decide +kernel
def t33907 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t33907_ok : checkTreeNode 12 85 9 [1,5,0,7,0,3,0,4,0,0,2] [8] [] t33907 = true := by
  decide +kernel
def t33906 : CertTree := (.branch false t63527 [(3,t63528),(4,t63529),(6,t63530),(8,t63531)])
theorem t33906_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,0,4,0,8,2] [] [] t33906 = true := by
  dsimp only [t33906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63527_ok,t63528_ok,t63529_ok,t63530_ok,t63531_ok]
  decide +kernel
def t33905 : CertTree := (.conflictDup 1 3 7 9)
theorem t33905_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,0,4,8,0,2] [] [] t33905 = true := by
  decide +kernel
def t33904 : CertTree := (.conflictDup 1 3 6 8)
theorem t33904_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,8,4,0,0,2] [] [] t33904 = true := by
  decide +kernel
def t33903 : CertTree := (.branch false t63522 [(3,t63523),(6,t63524),(8,t63525),(9,t63526)])
theorem t33903_ok : checkTreeNode 12 85 9 [1,5,7,0,8,3,0,4,0,0,2] [] [] t33903 = true := by
  dsimp only [t33903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63522_ok,t63523_ok,t63524_ok,t63525_ok,t63526_ok]
  decide +kernel
def t33902 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t33902_ok : checkTreeNode 12 85 9 [1,5,7,8,0,3,0,4,0,0,2] [] [] t33902 = true := by
  decide +kernel
def t33901 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t33901_ok : checkTreeNode 12 85 9 [1,5,7,0,0,3,0,4,0,0,2] [8] [] t33901 = true := by
  decide +kernel
def t17064 : CertTree := (.branch false t33931 [(2,t33932),(3,t33933),(4,t33934),(6,t33935),(8,t33936)])
theorem t17064_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,4,0,7,2] [] [] t17064 = true := by
  dsimp only [t17064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33931_ok,t33932_ok,t33933_ok,t33934_ok,t33935_ok,t33936_ok]
  decide +kernel
def t17063 : CertTree := (.branch false t33925 [(2,t33926),(3,t33927),(4,t33928),(6,t33929),(9,t33930)])
theorem t17063_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,4,7,0,2] [] [] t17063 = true := by
  dsimp only [t17063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33925_ok,t33926_ok,t33927_ok,t33928_ok,t33929_ok,t33930_ok]
  decide +kernel
def t17062 : CertTree := (.branch false t33919 [(2,t33920),(3,t33921),(4,t33922),(8,t33923),(9,t33924)])
theorem t17062_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,7,4,0,0,2] [] [] t17062 = true := by
  dsimp only [t17062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33919_ok,t33920_ok,t33921_ok,t33922_ok,t33923_ok,t33924_ok]
  decide +kernel
def t17061 : CertTree := (.branch false t33913 [(2,t33914),(3,t33915),(6,t33916),(8,t33917),(9,t33918)])
theorem t17061_ok : checkTreeNode 12 85 8 [1,5,0,0,7,3,0,4,0,0,2] [] [] t17061 = true := by
  dsimp only [t17061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33913_ok,t33914_ok,t33915_ok,t33916_ok,t33917_ok,t33918_ok]
  decide +kernel
def t17060 : CertTree := (.branch false t33907 [(2,t33908),(4,t33909),(6,t33910),(8,t33911),(9,t33912)])
theorem t17060_ok : checkTreeNode 12 85 8 [1,5,0,7,0,3,0,4,0,0,2] [] [] t17060 = true := by
  dsimp only [t17060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33907_ok,t33908_ok,t33909_ok,t33910_ok,t33911_ok,t33912_ok]
  decide +kernel
def t17059 : CertTree := (.branch false t33901 [(3,t33902),(4,t33903),(6,t33904),(8,t33905),(9,t33906)])
theorem t17059_ok : checkTreeNode 12 85 8 [1,5,7,0,0,3,0,4,0,0,2] [] [] t17059 = true := by
  dsimp only [t17059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33901_ok,t33902_ok,t33903_ok,t33904_ok,t33905_ok,t33906_ok]
  decide +kernel
def t17058 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t17058_ok : checkTreeNode 12 85 8 [1,5,0,0,0,3,0,4,0,0,2] [7] [] t17058 = true := by
  decide +kernel
def t7950 : CertTree := (.branch false t17058 [(2,t17059),(3,t17060),(4,t17061),(6,t17062),(8,t17063),(9,t17064)])
theorem t7950_ok : checkTreeNode 12 85 7 [1,5,0,0,0,3,0,4,0,0,2] [] [] t7950 = true := by
  dsimp only [t7950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17058_ok,t17059_ok,t17060_ok,t17061_ok,t17062_ok,t17063_ok,t17064_ok]
  decide +kernel
def t3044 : CertTree := (.advance 0 2 t7950)
theorem t3044_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,0,4,0,0,2] [] [] t3044 = true := by
  dsimp only [t3044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7950_ok]
  decide +kernel
end Pure12L85
