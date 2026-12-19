import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190575 : CertTree := (.conflictDup 0 3 8 10)
theorem t190575_ok : checkTreeNode 12 85 14 [1,4,10,0,3,8,12,6,13,2,7] [] [] t190575 = true := by
  decide +kernel
def t190574 : CertTree := (.conflictDup 2 5 5 8)
theorem t190574_ok : checkTreeNode 12 85 14 [1,4,10,13,3,8,12,6,0,2,7] [] [] t190574 = true := by
  decide +kernel
def t190573 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190573_ok : checkTreeNode 12 85 14 [1,4,10,0,3,8,12,6,0,2,7] [13] [] t190573 = true := by
  decide +kernel
def t190572 : CertTree := (.conflictDup 4 7 7 9)
theorem t190572_ok : checkTreeNode 12 85 14 [1,4,0,11,3,12,6,13,8,2,7] [] [] t190572 = true := by
  decide +kernel
def t190571 : CertTree := (.conflictDup 1 3 8 11)
theorem t190571_ok : checkTreeNode 12 85 14 [1,4,13,11,3,12,6,0,8,2,7] [] [] t190571 = true := by
  decide +kernel
def t190570 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190570_ok : checkTreeNode 12 85 14 [1,4,0,11,3,12,6,0,8,2,7] [13] [] t190570 = true := by
  decide +kernel
def t165314 : CertTree := (.conflictDup 1 3 8 10)
theorem t165314_ok : checkTreeNode 12 85 13 [1,4,10,0,3,8,0,6,12,2,7] [] [] t165314 = true := by
  decide +kernel
def t165313 : CertTree := (.branch false t190573 [(3,t190574),(8,t190575)])
theorem t165313_ok : checkTreeNode 12 85 13 [1,4,10,0,3,8,12,6,0,2,7] [] [] t165313 = true := by
  dsimp only [t165313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190573_ok,t190574_ok,t190575_ok]
  decide +kernel
def t165312 : CertTree := (.conflictDup 0 3 3 5)
theorem t165312_ok : checkTreeNode 12 85 13 [1,4,10,12,3,8,0,6,0,2,7] [] [] t165312 = true := by
  decide +kernel
def t165311 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165311_ok : checkTreeNode 12 85 13 [1,4,10,0,3,8,0,6,0,2,7] [12] [] t165311 = true := by
  decide +kernel
def t165310 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t165310_ok : checkTreeNode 12 85 13 [1,4,0,11,3,0,6,12,8,2,7] [] [] t165310 = true := by
  decide +kernel
def t165309 : CertTree := (.branch false t190570 [(2,t190571),(7,t190572)])
theorem t165309_ok : checkTreeNode 12 85 13 [1,4,0,11,3,12,6,0,8,2,7] [] [] t165309 = true := by
  dsimp only [t165309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190570_ok,t190571_ok,t190572_ok]
  decide +kernel
def t165308 : CertTree := (.conflictDup 0 3 8 11)
theorem t165308_ok : checkTreeNode 12 85 13 [1,4,12,11,3,0,6,0,8,2,7] [] [] t165308 = true := by
  decide +kernel
def t165307 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165307_ok : checkTreeNode 12 85 13 [1,4,0,11,3,0,6,0,8,2,7] [12] [] t165307 = true := by
  decide +kernel
def t164500 : CertTree := (.conflictDup 3 5 8 11)
theorem t164500_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,8,5,12,2,7] [] [] t164500 = true := by
  decide +kernel
def t164499 : CertTree := (.conflictDup 0 3 4 6)
theorem t164499_ok : checkTreeNode 12 85 13 [1,3,12,11,10,6,8,5,0,2,7] [] [] t164499 = true := by
  decide +kernel
def t164498 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164498_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,8,5,0,2,7] [12] [] t164498 = true := by
  decide +kernel
def t164497 : CertTree := (.conflictDup 3 5 8 11)
theorem t164497_ok : checkTreeNode 12 85 13 [1,3,0,10,11,6,8,5,12,2,7] [] [] t164497 = true := by
  decide +kernel
def t164496 : CertTree := (.conflictDup 1 4 4 7)
theorem t164496_ok : checkTreeNode 12 85 13 [1,3,12,10,11,6,8,5,0,2,7] [] [] t164496 = true := by
  decide +kernel
def t164495 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164495_ok : checkTreeNode 12 85 13 [1,3,0,10,11,6,8,5,0,2,7] [12] [] t164495 = true := by
  decide +kernel
def t164494 : CertTree := (.conflictDup 5 8 8 11)
theorem t164494_ok : checkTreeNode 12 85 13 [1,3,0,11,8,6,10,5,12,2,7] [] [] t164494 = true := by
  decide +kernel
def t164493 : CertTree := (.conflictDup 1 3 6 8)
theorem t164493_ok : checkTreeNode 12 85 13 [1,3,12,11,8,6,10,5,0,2,7] [] [] t164493 = true := by
  decide +kernel
def t164492 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164492_ok : checkTreeNode 12 85 13 [1,3,0,11,8,6,10,5,0,2,7] [12] [] t164492 = true := by
  decide +kernel
def t164491 : CertTree := (.conflictDup 4 6 8 10)
theorem t164491_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,11,5,12,2,7] [] [] t164491 = true := by
  decide +kernel
def t164490 : CertTree := (.conflictDup 0 3 6 8)
theorem t164490_ok : checkTreeNode 12 85 13 [1,3,12,10,8,6,11,5,0,2,7] [] [] t164490 = true := by
  decide +kernel
def t164489 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164489_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,11,5,0,2,7] [12] [] t164489 = true := by
  decide +kernel
def t164488 : CertTree := (.conflictDup 5 8 8 11)
theorem t164488_ok : checkTreeNode 12 85 13 [1,3,0,8,11,6,10,5,12,2,7] [] [] t164488 = true := by
  decide +kernel
def t164487 : CertTree := (.conflictDup 1 3 6 8)
theorem t164487_ok : checkTreeNode 12 85 13 [1,3,12,8,11,6,10,5,0,2,7] [] [] t164487 = true := by
  decide +kernel
def t164486 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164486_ok : checkTreeNode 12 85 13 [1,3,0,8,11,6,10,5,0,2,7] [12] [] t164486 = true := by
  decide +kernel
def t128695 : CertTree := (.conflictDup 4 6 8 10)
theorem t128695_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,8,6,11,2,7] [] [] t128695 = true := by
  decide +kernel
def t128694 : CertTree := (.conflictDup 3 5 6 8)
theorem t128694_ok : checkTreeNode 12 85 12 [1,4,0,11,3,10,8,6,0,2,7] [] [] t128694 = true := by
  decide +kernel
def t128693 : CertTree := (.dual 9997 [(1034,p 0xb96940a49c68a41852082902),(345,p 0x5ca4a02908)] [])
theorem t128693_ok : checkTreeNode 12 85 12 [1,4,11,0,3,10,8,6,0,2,7] [] [] t128693 = true := by
  decide +kernel
def t128692 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128692_ok : checkTreeNode 12 85 12 [1,4,0,0,3,10,8,6,0,2,7] [11] [] t128692 = true := by
  decide +kernel
def t128691 : CertTree := (.branch false t165311 [(3,t165312),(6,t165313),(8,t165314)])
theorem t128691_ok : checkTreeNode 12 85 12 [1,4,10,0,3,8,0,6,0,2,7] [] [] t128691 = true := by
  dsimp only [t128691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165311_ok,t165312_ok,t165313_ok,t165314_ok]
  decide +kernel
def t128690 : CertTree := (.conflictDup 6 8 8 11)
theorem t128690_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,6,11,8,2,7] [] [] t128690 = true := by
  decide +kernel
def t128689 : CertTree := (.conflictDup 5 7 8 11)
theorem t128689_ok : checkTreeNode 12 85 12 [1,4,0,0,3,11,6,0,8,2,7] [] [] t128689 = true := by
  decide +kernel
def t128688 : CertTree := (.branch false t165307 [(2,t165308),(5,t165309),(7,t165310)])
theorem t128688_ok : checkTreeNode 12 85 12 [1,4,0,11,3,0,6,0,8,2,7] [] [] t128688 = true := by
  dsimp only [t128688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165307_ok,t165308_ok,t165309_ok,t165310_ok]
  decide +kernel
def t128687 : CertTree := (.dual 10003 [(667,p 0x2e5a0e44731468a41852082902),(2000,p 0x22420e3c63142908)] [])
theorem t128687_ok : checkTreeNode 12 85 12 [1,4,11,0,3,0,6,0,8,2,7] [] [] t128687 = true := by
  decide +kernel
def t128686 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t128686_ok : checkTreeNode 12 85 12 [1,4,0,0,3,0,6,0,8,2,7] [11] [] t128686 = true := by
  decide +kernel
def t127454 : CertTree := (.conflictDup 6 8 8 10)
theorem t127454_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,8,5,11,2,7] [] [] t127454 = true := by
  decide +kernel
def t127453 : CertTree := (.branch false t164498 [(2,t164499),(8,t164500)])
theorem t127453_ok : checkTreeNode 12 85 12 [1,3,0,11,10,6,8,5,0,2,7] [] [] t127453 = true := by
  dsimp only [t127453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164498_ok,t164499_ok,t164500_ok]
  decide +kernel
def t127452 : CertTree := (.conflictDup 1 3 5 7)
theorem t127452_ok : checkTreeNode 12 85 12 [1,3,11,0,10,6,8,5,0,2,7] [] [] t127452 = true := by
  decide +kernel
def t127451 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127451_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,8,5,0,2,7] [11] [] t127451 = true := by
  decide +kernel
def t127450 : CertTree := (.conflictDup 6 8 8 10)
theorem t127450_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,8,5,11,2,7] [] [] t127450 = true := by
  decide +kernel
def t127449 : CertTree := (.branch false t164495 [(2,t164496),(8,t164497)])
theorem t127449_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,8,5,0,2,7] [] [] t127449 = true := by
  dsimp only [t127449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164495_ok,t164496_ok,t164497_ok]
  decide +kernel
def t127448 : CertTree := (.conflictDup 1 3 5 7)
theorem t127448_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,8,5,0,2,7] [] [] t127448 = true := by
  decide +kernel
def t127447 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127447_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,8,5,0,2,7] [11] [] t127447 = true := by
  decide +kernel
def t127446 : CertTree := (.conflictDup 5 7 7 9)
theorem t127446_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,10,5,11,2,7] [] [] t127446 = true := by
  decide +kernel
def t127445 : CertTree := (.branch false t164492 [(2,t164493),(8,t164494)])
theorem t127445_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,10,5,0,2,7] [] [] t127445 = true := by
  dsimp only [t127445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164492_ok,t164493_ok,t164494_ok]
  decide +kernel
def t127444 : CertTree := (.conflictDup 0 3 6 8)
theorem t127444_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,10,5,0,2,7] [] [] t127444 = true := by
  decide +kernel
def t127443 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127443_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,10,5,0,2,7] [11] [] t127443 = true := by
  decide +kernel
def t127442 : CertTree := (.conflictDup 3 5 7 10)
theorem t127442_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,0,5,11,2,7] [] [] t127442 = true := by
  decide +kernel
def t127441 : CertTree := (.branch false t164489 [(2,t164490),(8,t164491)])
theorem t127441_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,11,5,0,2,7] [] [] t127441 = true := by
  dsimp only [t127441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164489_ok,t164490_ok,t164491_ok]
  decide +kernel
def t127440 : CertTree := (.conflictDup 1 3 4 6)
theorem t127440_ok : checkTreeNode 12 85 12 [1,3,11,10,8,6,0,5,0,2,7] [] [] t127440 = true := by
  decide +kernel
def t127439 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127439_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,0,5,0,2,7] [11] [] t127439 = true := by
  decide +kernel
def t127438 : CertTree := (.conflictDup 5 7 7 9)
theorem t127438_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,5,11,2,7] [] [] t127438 = true := by
  decide +kernel
def t127437 : CertTree := (.branch false t164486 [(2,t164487),(8,t164488)])
theorem t127437_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,10,5,0,2,7] [] [] t127437 = true := by
  dsimp only [t127437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164486_ok,t164487_ok,t164488_ok]
  decide +kernel
def t127436 : CertTree := (.conflictDup 0 3 6 8)
theorem t127436_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,10,5,0,2,7] [] [] t127436 = true := by
  decide +kernel
def t127435 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127435_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,5,0,2,7] [11] [] t127435 = true := by
  decide +kernel
def t127434 : CertTree := (.conflictDup 3 5 7 10)
theorem t127434_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,5,11,2,7] [] [] t127434 = true := by
  decide +kernel
def t127433 : CertTree := (.conflictDup 4 6 6 8)
theorem t127433_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,11,5,0,2,7] [] [] t127433 = true := by
  decide +kernel
def t127432 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t127432_ok : checkTreeNode 12 85 12 [1,3,11,8,10,6,0,5,0,2,7] [] [] t127432 = true := by
  decide +kernel
def t127431 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127431_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,5,0,2,7] [11] [] t127431 = true := by
  decide +kernel
def t91298 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91298_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,8,6,10,2,7] [] [] t91298 = true := by
  decide +kernel
def t91297 : CertTree := (.branch false t128692 [(2,t128693),(3,t128694),(8,t128695)])
theorem t91297_ok : checkTreeNode 12 85 11 [1,4,0,0,3,10,8,6,0,2,7] [] [] t91297 = true := by
  dsimp only [t91297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128692_ok,t128693_ok,t128694_ok,t128695_ok]
  decide +kernel
def t91296 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91296_ok : checkTreeNode 12 85 11 [1,4,0,10,3,0,8,6,0,2,7] [] [] t91296 = true := by
  decide +kernel
def t91295 : CertTree := (.conflictDup 1 3 6 8)
theorem t91295_ok : checkTreeNode 12 85 11 [1,4,10,0,3,0,8,6,0,2,7] [] [] t91295 = true := by
  decide +kernel
def t91294 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91294_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,8,6,0,2,7] [10] [] t91294 = true := by
  decide +kernel
def t91293 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t91293_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,0,6,10,2,7] [] [] t91293 = true := by
  decide +kernel
def t91292 : CertTree := (.dual 10002 [(682,p 0x5cb4a05a4e292614929134618830c2),(227,p 0xb94940b1c318818c2),(1136,p 0x18c6)] [])
theorem t91292_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,10,6,0,2,7] [] [] t91292 = true := by
  decide +kernel
def t91291 : CertTree := (.dual 10004 [(312,p 0x5cb4a0b94730939441c834618830c2),(626,p 0x5cb4a0a90730839439c834518828c2),(625,p 0x5252)] [])
theorem t91291_ok : checkTreeNode 12 85 11 [1,4,0,10,3,8,0,6,0,2,7] [] [] t91291 = true := by
  decide +kernel
def t91290 : CertTree := (.advance 4 6 t128691)
theorem t91290_ok : checkTreeNode 12 85 11 [1,4,10,0,3,8,0,6,0,2,7] [] [] t91290 = true := by
  dsimp only [t91290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128691_ok]
  decide +kernel
def t91289 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91289_ok : checkTreeNode 12 85 11 [1,4,0,0,3,8,0,6,0,2,7] [10] [] t91289 = true := by
  decide +kernel
def t91288 : CertTree := (.branch false t128686 [(2,t128687),(3,t128688),(5,t128689),(7,t128690)])
theorem t91288_ok : checkTreeNode 12 85 11 [1,4,0,0,3,0,6,0,8,2,7] [] [] t91288 = true := by
  dsimp only [t91288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128686_ok,t128687_ok,t128688_ok,t128689_ok,t128690_ok]
  decide +kernel
def t90415 : CertTree := (.conflictDup 5 8 8 11)
theorem t90415_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,5,10,2,7] [] [] t90415 = true := by
  decide +kernel
def t90414 : CertTree := (.branch false t127451 [(2,t127452),(3,t127453),(8,t127454)])
theorem t90414_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,8,5,0,2,7] [] [] t90414 = true := by
  dsimp only [t90414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127451_ok,t127452_ok,t127453_ok,t127454_ok]
  decide +kernel
def t90413 : CertTree := (.branch false t127447 [(2,t127448),(4,t127449),(8,t127450)])
theorem t90413_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,8,5,0,2,7] [] [] t90413 = true := by
  dsimp only [t90413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127447_ok,t127448_ok,t127449_ok,t127450_ok]
  decide +kernel
def t90412 : CertTree := (.conflictDup 1 3 6 8)
theorem t90412_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,8,5,0,2,7] [] [] t90412 = true := by
  decide +kernel
def t90411 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90411_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,5,0,2,7] [10] [] t90411 = true := by
  decide +kernel
def t90410 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t90410_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,5,10,2,7] [] [] t90410 = true := by
  decide +kernel
def t90409 : CertTree := (.branch false t127443 [(2,t127444),(3,t127445),(8,t127446)])
theorem t90409_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,10,5,0,2,7] [] [] t90409 = true := by
  dsimp only [t90409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127443_ok,t127444_ok,t127445_ok,t127446_ok]
  decide +kernel
def t90408 : CertTree := (.branch false t127439 [(2,t127440),(6,t127441),(8,t127442)])
theorem t90408_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,0,5,0,2,7] [] [] t90408 = true := by
  dsimp only [t90408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127439_ok,t127440_ok,t127441_ok,t127442_ok]
  decide +kernel
def t90407 : CertTree := (.conflictDup 0 3 4 6)
theorem t90407_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,0,5,0,2,7] [] [] t90407 = true := by
  decide +kernel
def t90406 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90406_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,5,0,2,7] [10] [] t90406 = true := by
  decide +kernel
def t90405 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t90405_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,5,10,2,7] [] [] t90405 = true := by
  decide +kernel
def t90404 : CertTree := (.branch false t127435 [(2,t127436),(4,t127437),(8,t127438)])
theorem t90404_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,5,0,2,7] [] [] t90404 = true := by
  dsimp only [t90404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127435_ok,t127436_ok,t127437_ok,t127438_ok]
  decide +kernel
def t90403 : CertTree := (.branch false t127431 [(2,t127432),(6,t127433),(8,t127434)])
theorem t90403_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,5,0,2,7] [] [] t90403 = true := by
  dsimp only [t90403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127431_ok,t127432_ok,t127433_ok,t127434_ok]
  decide +kernel
def t90402 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t90402_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,5,0,2,7] [] [] t90402 = true := by
  decide +kernel
def t90401 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90401_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,5,0,2,7] [10] [] t90401 = true := by
  decide +kernel
def t54958 : CertTree := (.branch false t91294 [(2,t91295),(3,t91296),(5,t91297),(8,t91298)])
theorem t54958_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,8,6,0,2,7] [] [] t54958 = true := by
  dsimp only [t54958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91294_ok,t91295_ok,t91296_ok,t91297_ok,t91298_ok]
  decide +kernel
def t54957 : CertTree := (.branch false t91289 [(2,t91290),(3,t91291),(6,t91292),(8,t91293)])
theorem t54957_ok : checkTreeNode 12 85 10 [1,4,0,0,3,8,0,6,0,2,7] [] [] t54957 = true := by
  dsimp only [t54957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91289_ok,t91290_ok,t91291_ok,t91292_ok,t91293_ok]
  decide +kernel
def t54956 : CertTree := (.advance 8 10 t91288)
theorem t54956_ok : checkTreeNode 12 85 10 [1,4,0,0,3,0,6,0,8,2,7] [] [] t54956 = true := by
  dsimp only [t54956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91288_ok]
  decide +kernel
def t54407 : CertTree := (.branch false t90411 [(2,t90412),(3,t90413),(4,t90414),(8,t90415)])
theorem t54407_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,8,5,0,2,7] [] [] t54407 = true := by
  dsimp only [t54407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90411_ok,t90412_ok,t90413_ok,t90414_ok,t90415_ok]
  decide +kernel
def t54406 : CertTree := (.branch false t90406 [(2,t90407),(3,t90408),(6,t90409),(8,t90410)])
theorem t54406_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,5,0,2,7] [] [] t54406 = true := by
  dsimp only [t54406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90406_ok,t90407_ok,t90408_ok,t90409_ok,t90410_ok]
  decide +kernel
def t54405 : CertTree := (.branch false t90401 [(2,t90402),(4,t90403),(6,t90404),(8,t90405)])
theorem t54405_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,5,0,2,7] [] [] t54405 = true := by
  dsimp only [t54405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90401_ok,t90402_ok,t90403_ok,t90404_ok,t90405_ok]
  decide +kernel
def t54404 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t54404_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,0,5,9,2,8] [] [] t54404 = true := by
  decide +kernel
def t54403 : CertTree := (.dual 9997 [(526,p 0x5cb4a05a4e29261492913c618830c2),(351,p 0xb94940b1c318818c2),(702,p 0x14948b1c318818c2)] [])
theorem t54403_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,9,5,0,2,8] [] [] t54403 = true := by
  decide +kernel
def t54402 : CertTree := (.dual 10002 [(250,p 0x5cb4a0b96730a39441c834618830c2),(167,p 0x5cb4a0a92730839441c834618830c2),(833,p 0x2e5a5044839839ca24418820c2)] [])
theorem t54402_ok : checkTreeNode 12 85 10 [1,3,0,9,7,6,0,5,0,2,8] [] [] t54402 = true := by
  decide +kernel
def t54401 : CertTree := (.conflictDup 0 3 4 6)
theorem t54401_ok : checkTreeNode 12 85 10 [1,3,9,0,7,6,0,5,0,2,8] [] [] t54401 = true := by
  decide +kernel
def t54400 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t54400_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,0,5,0,2,8] [9] [] t54400 = true := by
  decide +kernel
def t29334 : CertTree := (.dual 4 [(1,p 0x2678c628d24318818c2)] [])
theorem t29334_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,6,8,2,7] [] [] t29334 = true := by
  decide +kernel
def t29333 : CertTree := (.advance 9 11 t54958)
theorem t29333_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,8,6,0,2,7] [] [] t29333 = true := by
  dsimp only [t29333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54958_ok]
  decide +kernel
def t29332 : CertTree := (.advance 9 11 t54957)
theorem t29332_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,0,6,0,2,7] [] [] t29332 = true := by
  dsimp only [t29332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54957_ok]
  decide +kernel
def t29331 : CertTree := (.dual 16 [(1,p 0xb96941544831439882c518828c2),(1,p 0xb96941544731431882c418820c2),(2,p 0x318c)] [])
theorem t29331_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,0,6,0,2,7] [] [] t29331 = true := by
  decide +kernel
def t29330 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x94a479a318a)] [])
theorem t29330_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,0,6,0,2,7] [] [] t29330 = true := by
  decide +kernel
def t29329 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t29329_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,0,6,0,2,7] [8] [] t29329 = true := by
  decide +kernel
def t29328 : CertTree := (.advance 9 11 t54956)
theorem t29328_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,0,8,2,7] [] [] t29328 = true := by
  dsimp only [t29328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54956_ok]
  decide +kernel
def t29327 : CertTree := (.dual 10000 [(833,p 0xb96940b49c890628f2c518828c2),(278,p 0x5ca4a078e628b1c318818c2),(556,p 0xa4a478e628b1c318818c2)] [])
theorem t29327_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,8,0,2,7] [] [] t29327 = true := by
  decide +kernel
def t29326 : CertTree := (.dual 9998 [(444,p 0xbae5a0e2d061482913c718838c2),(223,p 0x5d5210710830d1c318818c2),(889,p 0x2e890838b1c318818c2)] [])
theorem t29326_ok : checkTreeNode 12 85 9 [1,4,0,0,3,8,6,0,0,2,7] [] [] t29326 = true := by
  decide +kernel
def t29325 : CertTree := (.dual 40 [(2,p 0xbae5a0e4c8314398834518828c2),(2,p 0xbae520e448314398834518828c2),(1,p 0x29291a318a)] [])
theorem t29325_ok : checkTreeNode 12 85 9 [1,4,0,8,3,0,6,0,0,2,7] [] [] t29325 = true := by
  decide +kernel
def t29324 : CertTree := (.dual 10001 [(370,p 0xbae5a0e44831478a41852082902),(371,p 0xbae520e44831468a41852082902),(740,p 0xba2420e3c63142908),(741,p 0xaa2420e3c63142908)] [])
theorem t29324_ok : checkTreeNode 12 85 9 [1,4,8,0,3,0,6,0,0,2,7] [] [] t29324 = true := by
  decide +kernel
def t29323 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t29323_ok : checkTreeNode 12 85 9 [1,4,0,0,3,0,6,0,0,2,7] [8] [] t29323 = true := by
  decide +kernel
def t29042 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t29042_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,5,8,2,7] [] [] t29042 = true := by
  decide +kernel
def t29041 : CertTree := (.advance 9 11 t54407)
theorem t29041_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,8,5,0,2,7] [] [] t29041 = true := by
  dsimp only [t29041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54407_ok]
  decide +kernel
def t29040 : CertTree := (.advance 9 11 t54406)
theorem t29040_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,0,5,0,2,7] [] [] t29040 = true := by
  dsimp only [t29040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54406_ok]
  decide +kernel
def t29039 : CertTree := (.advance 9 11 t54405)
theorem t29039_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,0,5,0,2,7] [] [] t29039 = true := by
  dsimp only [t29039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54405_ok]
  decide +kernel
def t29038 : CertTree := (.dual 5 [(1,p 0xb94941120e61a58841842082102),(1,p 0x739c294a),(1,p 0x294a)] [])
theorem t29038_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,0,5,0,2,7] [] [] t29038 = true := by
  decide +kernel
def t29037 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t29037_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,5,0,2,7] [8] [] t29037 = true := by
  decide +kernel
def t29036 : CertTree := (.branch false t54400 [(2,t54401),(3,t54402),(6,t54403),(8,t54404)])
theorem t29036_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,5,0,2,8] [] [] t29036 = true := by
  dsimp only [t29036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54400_ok,t54401_ok,t54402_ok,t54403_ok,t54404_ok]
  decide +kernel
def t29035 : CertTree := (.conflictDup 4 6 7 9)
theorem t29035_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,5,8,2,0] [] [] t29035 = true := by
  decide +kernel
def t29034 : CertTree := (.conflictDup 4 6 6 8)
theorem t29034_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,8,5,0,2,0] [] [] t29034 = true := by
  decide +kernel
def t29033 : CertTree := (.dual 10003 [(455,p 0x172d6a2e5a5054839841ca2c518820c2),(454,p 0x172d6a2e5a504c839841ca2c518820c2),(455,p 0x172d6a2e5a504c839841ca24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t29033_ok : checkTreeNode 12 85 9 [1,3,0,8,7,6,0,5,0,2,0] [] [] t29033 = true := by
  decide +kernel
def t29032 : CertTree := (.dual 10003 [(455,p 0x2e5ad45cb4a0a90730839468a41852082102),(454,p 0x2e5ad45cb4a0990730839468a41852082102),(455,p 0x2e5ad45cb4a0990730839468841842082102),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t29032_ok : checkTreeNode 12 85 9 [1,3,8,0,7,6,0,5,0,2,0] [] [] t29032 = true := by
  decide +kernel
def t29031 : CertTree := (.dual 48 [(2,p 0x5cb5a8b96941724e610728f34518828c2),(1,p 0x5cb5a8b96941320e60e728d2c418820c2),(2,p 0x5cb5a8b96941120e60e728d24418820c2),(3,p 0xb96b50b4a488e730b1c318818c2),(1,p 0xb96b50739c2108),(15,p 0x5ad6)] [])
theorem t29031_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,5,0,2,0] [8] [] t29031 = true := by
  decide +kernel
def t14913 : CertTree := (.branch false t29329 [(2,t29330),(3,t29331),(5,t29332),(6,t29333),(8,t29334)])
theorem t14913_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,6,0,2,7] [] [] t14913 = true := by
  dsimp only [t14913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29329_ok,t29330_ok,t29331_ok,t29332_ok,t29333_ok,t29334_ok]
  decide +kernel
def t14912 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t14912_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,6,7,2,0] [] [] t14912 = true := by
  decide +kernel
def t14911 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14911_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,7,6,0,2,0] [] [] t14911 = true := by
  decide +kernel
def t14910 : CertTree := (.dual 10003 [(353,p 0x5cb5a8b9694172ce614728f34618830c2),(471,p 0x5cb5a8b96941320e610728d34518828c2),(352,p 0x5cb5a8b9494111ce60e728b1c318818c2)] [])
theorem t14910_ok : checkTreeNode 12 85 8 [1,4,0,0,3,7,0,6,0,2,0] [] [] t14910 = true := by
  decide +kernel
def t14909 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941544831431882c518820c2),(454,p 0x5cb5a8b96941344831431882c518820c2),(455,p 0x5cb5a8b969413448314318824418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t14909_ok : checkTreeNode 12 85 8 [1,4,0,7,3,0,0,6,0,2,0] [] [] t14909 = true := by
  decide +kernel
def t14908 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941544831468a41852082902),(417,p 0x5cb5a8b96941544831468841842082102),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14908_ok : checkTreeNode 12 85 8 [1,4,7,0,3,0,0,6,0,2,0] [] [] t14908 = true := by
  decide +kernel
def t14907 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e990628f34518828c2),(1,p 0xb96b5172d282688e628d2c418820c2),(2,p 0xb96b5172d282288e628d24418820c2),(3,p 0x2e5ad42d292278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t14907_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,0,6,0,2,0] [7] [] t14907 = true := by
  decide +kernel
def t14906 : CertTree := (.branch false t29323 [(2,t29324),(3,t29325),(5,t29326),(7,t29327),(8,t29328)])
theorem t14906_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,6,0,0,2,7] [] [] t14906 = true := by
  dsimp only [t14906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29323_ok,t29324_ok,t29325_ok,t29326_ok,t29327_ok,t29328_ok]
  decide +kernel
def t14905 : CertTree := (.dual 10003 [(725,p 0x5cb5a85ad25ca41c88e628f2c518828c2),(1014,p 0x5cb5a85ad254841c78e628b1c318818c2),(145,p 0x172d6a16b48842078c628b1c318818c2),(435,p 0xb96b5063182108)] [])
theorem t14905_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,6,0,7,2,0] [] [] t14905 = true := by
  decide +kernel
def t14904 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14904_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,6,7,0,2,0] [] [] t14904 = true := by
  decide +kernel
def t14903 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t14903_ok : checkTreeNode 12 85 8 [1,4,0,0,3,7,6,0,0,2,0] [] [] t14903 = true := by
  decide +kernel
def t14902 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t14902_ok : checkTreeNode 12 85 8 [1,4,0,7,3,0,6,0,0,2,0] [] [] t14902 = true := by
  decide +kernel
def t14901 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e4c831478c41852082902),(1,p 0x5cb5a8ba2420e3c63142908)] [])
theorem t14901_ok : checkTreeNode 12 85 8 [1,4,7,0,3,0,6,0,0,2,0] [] [] t14901 = true := by
  decide +kernel
def t14900 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f34518828c2),(1,p 0xb96b5175c941c88e628d2c418820c2),(2,p 0xb96b5175c841c88e628d24418820c2),(3,p 0xb96b51744841c78c628b1c318818c2),(1,p 0x172d6a1084063182108),(15,p 0x5ad6)] [])
theorem t14900_ok : checkTreeNode 12 85 8 [1,4,0,0,3,0,6,0,0,2,0] [7] [] t14900 = true := by
  decide +kernel
def t14899 : CertTree := (.conflictDup 4 6 9 11)
theorem t14899_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,0,0,0,2,7] [] [] t14899 = true := by
  decide +kernel
def t14898 : CertTree := (.conflictDup 4 6 8 10)
theorem t14898_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,0,0,7,2,0] [] [] t14898 = true := by
  decide +kernel
def t14897 : CertTree := (.dual 10003 [(353,p 0x5cb5a8b9694172ce614728f34618830c2),(471,p 0x5cb5a8b96941320e610728d34518828c2),(352,p 0x5cb5a8b9494111ce60e728b1c318818c2)] [])
theorem t14897_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,0,7,0,2,0] [] [] t14897 = true := by
  decide +kernel
def t14896 : CertTree := (.dual 9998 [(133,p 0x5cb5a8bae5a0e2d061482913c718838c2),(267,p 0x5cb5a8bae5a0e2d0614829134618830c2),(133,p 0x5cb5a8bae520e250610829134618830c2),(1067,p 0x172d6a2e890838b1c318818c2)] [])
theorem t14896_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,7,0,0,2,0] [] [] t14896 = true := by
  decide +kernel
def t14895 : CertTree := (.dual 10 [(1,p 0x5cb5a8baea90730839439c834518828c2),(1,p 0x5cb5a8aa239ce)] [])
theorem t14895_ok : checkTreeNode 12 85 8 [1,4,0,7,3,6,0,0,0,2,0] [] [] t14895 = true := by
  decide +kernel
def t14894 : CertTree := (.dual 9997 [(294,p 0x5cb5a8baeb94730a39488e41862083102),(294,p 0x5cb5a8baea92730939478c41862083102),(294,p 0x5cb5a8ba688e73073943108),(294,p 0x5cb5a8ba678e73073943108),(883,p 0x172d6a264210),(882,p 0x5ad6)] [])
theorem t14894_ok : checkTreeNode 12 85 8 [1,4,7,0,3,6,0,0,0,2,0] [] [] t14894 = true := by
  decide +kernel
def t14893 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t14893_ok : checkTreeNode 12 85 8 [1,4,0,0,3,6,0,0,0,2,0] [7] [] t14893 = true := by
  decide +kernel
def t14786 : CertTree := (.branch false t29037 [(2,t29038),(3,t29039),(4,t29040),(6,t29041),(8,t29042)])
theorem t14786_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,5,0,2,7] [] [] t14786 = true := by
  dsimp only [t14786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29037_ok,t29038_ok,t29039_ok,t29040_ok,t29041_ok,t29042_ok]
  decide +kernel
def t14785 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t14785_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,5,7,2,0] [] [] t14785 = true := by
  decide +kernel
def t14784 : CertTree := (.dual 10001 [(180,p 0x5cb5a8b96940b49c524c45134618830c2),(541,p 0x5cb5a8b96940a49c4a4c44f2c418820c2),(450,p 0x172d6a2e52503cd24418820c2),(451,p 0x5cb5a852523491c318818c2)] [])
theorem t14784_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,7,5,0,2,0] [] [] t14784 = true := by
  decide +kernel
def t14783 : CertTree := (.branch false t29031 [(2,t29032),(3,t29033),(6,t29034),(8,t29035),(10,t29036)])
theorem t14783_ok : checkTreeNode 12 85 8 [1,3,0,0,7,6,0,5,0,2,0] [] [] t14783 = true := by
  dsimp only [t14783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29031_ok,t29032_ok,t29033_ok,t29034_ok,t29035_ok,t29036_ok]
  decide +kernel
def t14782 : CertTree := (.dual 16 [(1,p 0x5cb5a8b96941724e622394834518828c2),(1,p 0x5cb5a8b96941120e61e314824418820c2)] [])
theorem t14782_ok : checkTreeNode 12 85 8 [1,3,0,7,0,6,0,5,0,2,0] [] [] t14782 = true := by
  decide +kernel
def t14781 : CertTree := (.dual 20 [(3,p 0x5cb5a8b96941120e61e68841842082102),(1,p 0x172d6a1494911ce61a2108),(1,p 0x2e5ad41ce7162108),(1,p 0xb96b50739c294a)] [])
theorem t14781_ok : checkTreeNode 12 85 8 [1,3,7,0,0,6,0,5,0,2,0] [] [] t14781 = true := by
  decide +kernel
def t14780 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t14780_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,5,0,2,0] [7] [] t14780 = true := by
  decide +kernel
def t6976 : CertTree := (.dual 10002 [(256,p 0xb96b50b5a4baa88e628f2c518828c2),(257,p 0xb96b50b5a4baa78e628f2c518828c2),(1453,p 0xb96b50b5a4aa278c628b1c318818c2),(342,p 0xb96b50b5a489e78c628b1c318818c2),(1111,p 0x2e5ad43c63182108),(171,p 0xb96b5063182108)] [])
theorem t6976_ok : checkTreeNode 12 85 7 [1,4,0,0,3,0,0,0,6,2,0] [] [] t6976 = true := by
  decide +kernel
def t6975 : CertTree := (.branch false t14907 [(2,t14908),(3,t14909),(5,t14910),(6,t14911),(8,t14912),(10,t14913)])
theorem t6975_ok : checkTreeNode 12 85 7 [1,4,0,0,3,0,0,6,0,2,0] [] [] t6975 = true := by
  dsimp only [t6975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14907_ok,t14908_ok,t14909_ok,t14910_ok,t14911_ok,t14912_ok,t14913_ok]
  decide +kernel
def t6974 : CertTree := (.branch false t14900 [(2,t14901),(3,t14902),(5,t14903),(7,t14904),(8,t14905),(10,t14906)])
theorem t6974_ok : checkTreeNode 12 85 7 [1,4,0,0,3,0,6,0,0,2,0] [] [] t6974 = true := by
  dsimp only [t6974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14900_ok,t14901_ok,t14902_ok,t14903_ok,t14904_ok,t14905_ok,t14906_ok]
  decide +kernel
def t6973 : CertTree := (.branch false t14893 [(2,t14894),(3,t14895),(6,t14896),(7,t14897),(8,t14898),(10,t14899)])
theorem t6973_ok : checkTreeNode 12 85 7 [1,4,0,0,3,6,0,0,0,2,0] [] [] t6973 = true := by
  dsimp only [t6973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14893_ok,t14894_ok,t14895_ok,t14896_ok,t14897_ok,t14898_ok,t14899_ok]
  decide +kernel
def t6972 : CertTree := (.dual 9998 [(345,p 0xb96b5175d7448314398834518828c2),(345,p 0xb96b5175d5448314398834518828c2),(344,p 0xb96b5175d544731439882c518828c2),(690,p 0x5cb5a8aa279a318a)] [])
theorem t6972_ok : checkTreeNode 12 85 7 [1,4,0,6,3,0,0,0,0,2,0] [] [] t6972 = true := by
  decide +kernel
def t6971 : CertTree := (.dual 10003 [(213,p 0xb96b5175d74c831478c41852082902),(532,p 0xb96b5175d544731468a41852082902),(1808,p 0xb96b51544f3463142108),(1064,p 0xb96b5113c63182108),(532,p 0x172d6a2239ce)] [])
theorem t6971_ok : checkTreeNode 12 85 7 [1,4,6,0,3,0,0,0,0,2,0] [] [] t6971 = true := by
  decide +kernel
def t6970 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t6970_ok : checkTreeNode 12 85 7 [1,4,0,0,3,0,0,0,0,2,0] [6] [] t6970 = true := by
  decide +kernel
def t6884 : CertTree := (.dual 4 [(1,p 0x133cd2c91c318818c2),(1,p 0x2279a59218c6),(1,p 0x89e6962108),(1,p 0x1e6962108)] [])
theorem t6884_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,0,6,2,5] [] [] t6884 = true := by
  decide +kernel
def t6878 : CertTree := (.dual 10000 [(3333,p 0x2e89e6962108),(6667,p 0x89e6962108)] [])
theorem t6878_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,0,0,0,2,5] [] [] t6878 = true := by
  decide +kernel
def t6877 : CertTree := (.dual 48 [(2,p 0x5d75d344f34518828c2),(1,p 0x5d74d13cd2c418820c2),(2,p 0x5d74513cd24418820c2),(3,p 0x5d144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t6877_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,0,0,2,5] [6] [] t6877 = true := by
  decide +kernel
def t6875 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t6875_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,5,6,2,0] [] [] t6875 = true := by
  decide +kernel
def t6874 : CertTree := (.dual 8 [(1,p 0xb96b5172d2814939144d2c418820c2),(1,p 0x172d6a1a59218c6)] [])
theorem t6874_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,6,5,0,2,0] [] [] t6874 = true := by
  decide +kernel
def t6873 : CertTree := (.branch false t14780 [(2,t14781),(3,t14782),(4,t14783),(6,t14784),(8,t14785),(10,t14786)])
theorem t6873_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,0,5,0,2,0] [] [] t6873 = true := by
  dsimp only [t6873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14780_ok,t14781_ok,t14782_ok,t14783_ok,t14784_ok,t14785_ok,t14786_ok]
  decide +kernel
end Pure12L85
