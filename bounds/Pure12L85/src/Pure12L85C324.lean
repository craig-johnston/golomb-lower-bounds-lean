import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205543 : CertTree := (.conflictDup 5 8 8 11)
theorem t205543_ok : checkTreeNode 12 85 15 [1,6,11,0,5,3,14,4,9,10,2] [] [] t205543 = true := by
  decide +kernel
def t205542 : CertTree := (.conflictDup 3 5 8 10)
theorem t205542_ok : checkTreeNode 12 85 15 [1,6,11,14,5,3,0,4,9,10,2] [] [] t205542 = true := by
  decide +kernel
def t205541 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t205541_ok : checkTreeNode 12 85 15 [1,6,11,0,5,3,0,4,9,10,2] [14] [] t205541 = true := by
  decide +kernel
def t195310 : CertTree := (.conflictDup 4 7 8 11)
theorem t195310_ok : checkTreeNode 12 85 14 [1,6,0,12,5,3,13,4,10,9,2] [] [] t195310 = true := by
  decide +kernel
def t195309 : CertTree := (.conflictDup 1 3 8 10)
theorem t195309_ok : checkTreeNode 12 85 14 [1,6,13,12,5,3,0,4,10,9,2] [] [] t195309 = true := by
  decide +kernel
def t195308 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195308_ok : checkTreeNode 12 85 14 [1,6,0,12,5,3,0,4,10,9,2] [13] [] t195308 = true := by
  decide +kernel
def t195307 : CertTree := (.conflictDup 4 7 8 10)
theorem t195307_ok : checkTreeNode 12 85 14 [1,6,0,10,5,3,13,4,12,9,2] [] [] t195307 = true := by
  decide +kernel
def t195306 : CertTree := (.conflictDup 2 4 8 11)
theorem t195306_ok : checkTreeNode 12 85 14 [1,6,13,10,5,3,0,4,12,9,2] [] [] t195306 = true := by
  decide +kernel
def t195305 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195305_ok : checkTreeNode 12 85 14 [1,6,0,10,5,3,0,4,12,9,2] [13] [] t195305 = true := by
  decide +kernel
def t195304 : CertTree := (.branch false t205541 [(3,t205542),(6,t205543)])
theorem t195304_ok : checkTreeNode 12 85 14 [1,6,11,0,5,3,0,4,9,10,2] [] [] t195304 = true := by
  dsimp only [t195304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205541_ok,t205542_ok,t205543_ok]
  decide +kernel
def t174378 : CertTree := (.conflictDup 3 6 7 10)
theorem t174378_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,0,4,5,12,2] [] [] t174378 = true := by
  decide +kernel
def t174377 : CertTree := (.conflictDup 3 6 6 9)
theorem t174377_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,12,4,5,0,2] [] [] t174377 = true := by
  decide +kernel
def t174376 : CertTree := (.conflictDup 1 3 3 5)
theorem t174376_ok : checkTreeNode 12 85 13 [1,6,12,10,8,3,0,4,5,0,2] [] [] t174376 = true := by
  decide +kernel
def t174375 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t174375_ok : checkTreeNode 12 85 13 [1,6,0,10,8,3,0,4,5,0,2] [12] [] t174375 = true := by
  decide +kernel
def t174374 : CertTree := (.conflictDup 0 3 8 10)
theorem t174374_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,0,4,5,12,2] [] [] t174374 = true := by
  decide +kernel
def t174373 : CertTree := (.conflictDup 1 3 6 8)
theorem t174373_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,12,4,5,0,2] [] [] t174373 = true := by
  decide +kernel
def t174372 : CertTree := (.dual 8 [(1,p 0x5cb5245a904c939841ca)] [])
theorem t174372_ok : checkTreeNode 12 85 13 [1,6,10,12,8,3,0,4,5,0,2] [] [] t174372 = true := by
  decide +kernel
def t174371 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t174371_ok : checkTreeNode 12 85 13 [1,6,10,0,8,3,0,4,5,0,2] [12] [] t174371 = true := by
  decide +kernel
def t174370 : CertTree := (.conflictDup 1 3 7 9)
theorem t174370_ok : checkTreeNode 12 85 13 [1,10,6,0,5,3,0,4,12,7,2] [] [] t174370 = true := by
  decide +kernel
def t174369 : CertTree := (.conflictDup 1 3 6 8)
theorem t174369_ok : checkTreeNode 12 85 13 [1,10,6,0,5,3,12,4,0,7,2] [] [] t174369 = true := by
  decide +kernel
def t174368 : CertTree := (.conflictDup 0 3 3 5)
theorem t174368_ok : checkTreeNode 12 85 13 [1,10,6,12,5,3,0,4,0,7,2] [] [] t174368 = true := by
  decide +kernel
def t174367 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174367_ok : checkTreeNode 12 85 13 [1,10,6,0,5,3,0,4,0,7,2] [12] [] t174367 = true := by
  decide +kernel
def t174366 : CertTree := (.conflictDup 5 8 8 10)
theorem t174366_ok : checkTreeNode 12 85 13 [1,6,0,0,5,3,12,4,10,9,2] [] [] t174366 = true := by
  decide +kernel
def t174365 : CertTree := (.branch false t195308 [(2,t195309),(6,t195310)])
theorem t174365_ok : checkTreeNode 12 85 13 [1,6,0,12,5,3,0,4,10,9,2] [] [] t174365 = true := by
  dsimp only [t174365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195308_ok,t195309_ok,t195310_ok]
  decide +kernel
def t174364 : CertTree := (.conflictDup 0 3 8 10)
theorem t174364_ok : checkTreeNode 12 85 13 [1,6,12,0,5,3,0,4,10,9,2] [] [] t174364 = true := by
  decide +kernel
def t174363 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t174363_ok : checkTreeNode 12 85 13 [1,6,0,0,5,3,0,4,10,9,2] [12] [] t174363 = true := by
  decide +kernel
def t174362 : CertTree := (.branch false t195305 [(2,t195306),(6,t195307)])
theorem t174362_ok : checkTreeNode 12 85 13 [1,6,0,10,5,3,0,4,12,9,2] [] [] t174362 = true := by
  dsimp only [t174362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195305_ok,t195306_ok,t195307_ok]
  decide +kernel
def t174361 : CertTree := (.conflictDup 3 5 5 7)
theorem t174361_ok : checkTreeNode 12 85 13 [1,6,0,10,5,3,12,4,0,9,2] [] [] t174361 = true := by
  decide +kernel
def t174360 : CertTree := (.conflictDup 1 3 3 6)
theorem t174360_ok : checkTreeNode 12 85 13 [1,6,12,10,5,3,0,4,0,9,2] [] [] t174360 = true := by
  decide +kernel
def t174359 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174359_ok : checkTreeNode 12 85 13 [1,6,0,10,5,3,0,4,0,9,2] [12] [] t174359 = true := by
  decide +kernel
def t174358 : CertTree := (.conflictDup 1 3 7 9)
theorem t174358_ok : checkTreeNode 12 85 13 [1,6,10,0,5,3,0,4,12,9,2] [] [] t174358 = true := by
  decide +kernel
def t174357 : CertTree := (.conflictDup 1 3 6 8)
theorem t174357_ok : checkTreeNode 12 85 13 [1,6,10,0,5,3,12,4,0,9,2] [] [] t174357 = true := by
  decide +kernel
def t174356 : CertTree := (.conflictDup 0 3 3 5)
theorem t174356_ok : checkTreeNode 12 85 13 [1,6,10,12,5,3,0,4,0,9,2] [] [] t174356 = true := by
  decide +kernel
def t174355 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174355_ok : checkTreeNode 12 85 13 [1,6,10,0,5,3,0,4,0,9,2] [12] [] t174355 = true := by
  decide +kernel
def t174354 : CertTree := (.advance 7 9 t195304)
theorem t174354_ok : checkTreeNode 12 85 13 [1,6,11,0,5,3,0,4,9,10,2] [] [] t174354 = true := by
  dsimp only [t174354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195304_ok]
  decide +kernel
def t174353 : CertTree := (.conflictDup 0 3 6 8)
theorem t174353_ok : checkTreeNode 12 85 13 [1,6,9,0,5,3,12,4,10,11,2] [] [] t174353 = true := by
  decide +kernel
def t174352 : CertTree := (.conflictDup 2 4 8 10)
theorem t174352_ok : checkTreeNode 12 85 13 [1,6,9,12,5,3,0,4,10,11,2] [] [] t174352 = true := by
  decide +kernel
def t174351 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t174351_ok : checkTreeNode 12 85 13 [1,6,9,0,5,3,0,4,10,11,2] [12] [] t174351 = true := by
  decide +kernel
def t140471 : CertTree := (.branch false t174375 [(2,t174376),(6,t174377),(9,t174378)])
theorem t140471_ok : checkTreeNode 12 85 12 [1,6,0,10,8,3,0,4,5,0,2] [] [] t140471 = true := by
  dsimp only [t140471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174375_ok,t174376_ok,t174377_ok,t174378_ok]
  decide +kernel
def t140470 : CertTree := (.branch false t174371 [(3,t174372),(6,t174373),(9,t174374)])
theorem t140470_ok : checkTreeNode 12 85 12 [1,6,10,0,8,3,0,4,5,0,2] [] [] t140470 = true := by
  dsimp only [t140470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174371_ok,t174372_ok,t174373_ok,t174374_ok]
  decide +kernel
def t140469 : CertTree := (.conflictDup 4 6 9 11)
theorem t140469_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,0,4,5,11,2] [] [] t140469 = true := by
  decide +kernel
def t140468 : CertTree := (.conflictDup 3 5 5 8)
theorem t140468_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,11,4,5,0,2] [] [] t140468 = true := by
  decide +kernel
def t140467 : CertTree := (.conflictDup 0 3 3 5)
theorem t140467_ok : checkTreeNode 12 85 12 [1,6,11,8,10,3,0,4,5,0,2] [] [] t140467 = true := by
  decide +kernel
def t140466 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t140466_ok : checkTreeNode 12 85 12 [1,6,0,8,10,3,0,4,5,0,2] [11] [] t140466 = true := by
  decide +kernel
def t140465 : CertTree := (.branch false t174367 [(3,t174368),(6,t174369),(8,t174370)])
theorem t140465_ok : checkTreeNode 12 85 12 [1,10,6,0,5,3,0,4,0,7,2] [] [] t140465 = true := by
  dsimp only [t140465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174367_ok,t174368_ok,t174369_ok,t174370_ok]
  decide +kernel
def t140464 : CertTree := (.branch false t174363 [(2,t174364),(3,t174365),(6,t174366)])
theorem t140464_ok : checkTreeNode 12 85 12 [1,6,0,0,5,3,0,4,10,9,2] [] [] t140464 = true := by
  dsimp only [t140464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174363_ok,t174364_ok,t174365_ok,t174366_ok]
  decide +kernel
def t140463 : CertTree := (.branch false t174359 [(2,t174360),(6,t174361),(8,t174362)])
theorem t140463_ok : checkTreeNode 12 85 12 [1,6,0,10,5,3,0,4,0,9,2] [] [] t140463 = true := by
  dsimp only [t140463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174359_ok,t174360_ok,t174361_ok,t174362_ok]
  decide +kernel
def t140462 : CertTree := (.branch false t174355 [(3,t174356),(6,t174357),(8,t174358)])
theorem t140462_ok : checkTreeNode 12 85 12 [1,6,10,0,5,3,0,4,0,9,2] [] [] t140462 = true := by
  dsimp only [t140462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174355_ok,t174356_ok,t174357_ok,t174358_ok]
  decide +kernel
def t140461 : CertTree := (.conflictDup 4 7 8 10)
theorem t140461_ok : checkTreeNode 12 85 12 [1,6,0,0,5,3,11,4,9,10,2] [] [] t140461 = true := by
  decide +kernel
def t140460 : CertTree := (.conflictDup 3 6 8 10)
theorem t140460_ok : checkTreeNode 12 85 12 [1,6,0,11,5,3,0,4,9,10,2] [] [] t140460 = true := by
  decide +kernel
def t140459 : CertTree := (.advance 9 11 t174354)
theorem t140459_ok : checkTreeNode 12 85 12 [1,6,11,0,5,3,0,4,9,10,2] [] [] t140459 = true := by
  dsimp only [t140459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174354_ok]
  decide +kernel
def t140458 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t140458_ok : checkTreeNode 12 85 12 [1,6,0,0,5,3,0,4,9,10,2] [11] [] t140458 = true := by
  decide +kernel
def t140457 : CertTree := (.conflictDup 7 9 9 11)
theorem t140457_ok : checkTreeNode 12 85 12 [1,6,10,0,5,3,0,4,9,11,2] [] [] t140457 = true := by
  decide +kernel
def t140456 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t140456_ok : checkTreeNode 12 85 12 [1,6,10,0,5,3,11,4,9,0,2] [] [] t140456 = true := by
  decide +kernel
def t140455 : CertTree := (.conflictDup 1 3 3 5)
theorem t140455_ok : checkTreeNode 12 85 12 [1,6,10,11,5,3,0,4,9,0,2] [] [] t140455 = true := by
  decide +kernel
def t140454 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140454_ok : checkTreeNode 12 85 12 [1,6,10,0,5,3,0,4,9,0,2] [11] [] t140454 = true := by
  decide +kernel
def t140453 : CertTree := (.conflictDup 1 3 7 9)
theorem t140453_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,0,4,11,10,2] [] [] t140453 = true := by
  decide +kernel
def t140452 : CertTree := (.conflictDup 1 3 6 8)
theorem t140452_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,11,4,0,10,2] [] [] t140452 = true := by
  decide +kernel
def t140451 : CertTree := (.conflictDup 0 3 3 5)
theorem t140451_ok : checkTreeNode 12 85 12 [1,6,9,11,5,3,0,4,0,10,2] [] [] t140451 = true := by
  decide +kernel
def t140450 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t140450_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,0,4,0,10,2] [11] [] t140450 = true := by
  decide +kernel
def t140449 : CertTree := (.branch false t174351 [(3,t174352),(6,t174353)])
theorem t140449_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,0,4,10,11,2] [] [] t140449 = true := by
  dsimp only [t140449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174351_ok,t174352_ok,t174353_ok]
  decide +kernel
def t140448 : CertTree := (.conflictDup 5 7 7 9)
theorem t140448_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,11,4,10,0,2] [] [] t140448 = true := by
  decide +kernel
def t140447 : CertTree := (.conflictDup 0 3 3 5)
theorem t140447_ok : checkTreeNode 12 85 12 [1,6,9,11,5,3,0,4,10,0,2] [] [] t140447 = true := by
  decide +kernel
def t140446 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140446_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,0,4,10,0,2] [11] [] t140446 = true := by
  decide +kernel
def t101605 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t101605_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,0,4,5,10,2] [] [] t101605 = true := by
  decide +kernel
def t101604 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t101604_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,10,4,5,0,2] [] [] t101604 = true := by
  decide +kernel
def t101603 : CertTree := (.advance 4 6 t140471)
theorem t101603_ok : checkTreeNode 12 85 11 [1,6,0,10,8,3,0,4,5,0,2] [] [] t101603 = true := by
  dsimp only [t101603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140471_ok]
  decide +kernel
def t101602 : CertTree := (.advance 4 6 t140470)
theorem t101602_ok : checkTreeNode 12 85 11 [1,6,10,0,8,3,0,4,5,0,2] [] [] t101602 = true := by
  dsimp only [t101602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140470_ok]
  decide +kernel
def t101601 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t101601_ok : checkTreeNode 12 85 11 [1,6,0,0,8,3,0,4,5,0,2] [10] [] t101601 = true := by
  decide +kernel
def t101600 : CertTree := (.dual 6 [(1,p 0x1324e61a314824418820c2)] [])
theorem t101600_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,0,4,5,10,2] [] [] t101600 = true := by
  decide +kernel
def t101599 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t101599_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,10,4,5,0,2] [] [] t101599 = true := by
  decide +kernel
def t101598 : CertTree := (.branch false t140466 [(2,t140467),(6,t140468),(9,t140469)])
theorem t101598_ok : checkTreeNode 12 85 11 [1,6,0,8,10,3,0,4,5,0,2] [] [] t101598 = true := by
  dsimp only [t101598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140466_ok,t140467_ok,t140468_ok,t140469_ok]
  decide +kernel
def t101597 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t101597_ok : checkTreeNode 12 85 11 [1,6,10,8,0,3,0,4,5,0,2] [] [] t101597 = true := by
  decide +kernel
def t101596 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t101596_ok : checkTreeNode 12 85 11 [1,6,0,8,0,3,0,4,5,0,2] [10] [] t101596 = true := by
  decide +kernel
def t101595 : CertTree := (.dual 10001 [(588,p 0x1320e610728d18830e1882),(588,p 0x1120e60e728d18830e1882),(589,p 0x1120e60e728d14830e1882)] [])
theorem t101595_ok : checkTreeNode 12 85 11 [1,0,6,0,5,3,0,4,10,7,2] [] [] t101595 = true := by
  decide +kernel
def t101594 : CertTree := (.dual 10004 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x172d2812938d18830e1882)] [])
theorem t101594_ok : checkTreeNode 12 85 11 [1,0,6,0,5,3,10,4,0,7,2] [] [] t101594 = true := by
  decide +kernel
def t101593 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101593_ok : checkTreeNode 12 85 11 [1,0,6,10,5,3,0,4,0,7,2] [] [] t101593 = true := by
  decide +kernel
def t101592 : CertTree := (.advance 0 2 t140465)
theorem t101592_ok : checkTreeNode 12 85 11 [1,10,6,0,5,3,0,4,0,7,2] [] [] t101592 = true := by
  dsimp only [t101592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140465_ok]
  decide +kernel
def t101591 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101591_ok : checkTreeNode 12 85 11 [1,0,6,0,5,3,0,4,0,7,2] [10] [] t101591 = true := by
  decide +kernel
def t101590 : CertTree := (.advance 9 11 t140464)
theorem t101590_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,0,4,10,9,2] [] [] t101590 = true := by
  dsimp only [t101590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140464_ok]
  decide +kernel
def t101589 : CertTree := (.dual 10006 [(270,p 0x5cb4a05a4e2d261692913c618830c2),(271,p 0x5cb4a05a4e2d2614929134618830c2),(1081,p 0x992940b1c318818c2)] [])
theorem t101589_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,10,4,0,9,2] [] [] t101589 = true := by
  decide +kernel
def t101588 : CertTree := (.advance 9 11 t140463)
theorem t101588_ok : checkTreeNode 12 85 11 [1,6,0,10,5,3,0,4,0,9,2] [] [] t101588 = true := by
  dsimp only [t101588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140463_ok]
  decide +kernel
def t101587 : CertTree := (.advance 9 11 t140462)
theorem t101587_ok : checkTreeNode 12 85 11 [1,6,10,0,5,3,0,4,0,9,2] [] [] t101587 = true := by
  dsimp only [t101587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140462_ok]
  decide +kernel
def t101586 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t101586_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,0,4,0,9,2] [10] [] t101586 = true := by
  decide +kernel
def t101585 : CertTree := (.branch false t140458 [(2,t140459),(3,t140460),(6,t140461)])
theorem t101585_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,0,4,9,10,2] [] [] t101585 = true := by
  dsimp only [t101585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140458_ok,t140459_ok,t140460_ok,t140461_ok]
  decide +kernel
def t101584 : CertTree := (.conflictDup 5 7 7 9)
theorem t101584_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,10,4,9,0,2] [] [] t101584 = true := by
  decide +kernel
def t101583 : CertTree := (.dual 84 [(1,p 0xb96a48b520b96730b39449c834618830c2),(6,p 0xb96a48b520992730939441c834618830c2)] [])
theorem t101583_ok : checkTreeNode 12 85 11 [1,6,0,10,5,3,0,4,9,0,2] [] [] t101583 = true := by
  decide +kernel
def t101582 : CertTree := (.branch false t140454 [(3,t140455),(6,t140456),(9,t140457)])
theorem t101582_ok : checkTreeNode 12 85 11 [1,6,10,0,5,3,0,4,9,0,2] [] [] t101582 = true := by
  dsimp only [t101582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140454_ok,t140455_ok,t140456_ok,t140457_ok]
  decide +kernel
def t101581 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t101581_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,0,4,9,0,2] [10] [] t101581 = true := by
  decide +kernel
def t101580 : CertTree := (.branch false t140450 [(3,t140451),(6,t140452),(8,t140453)])
theorem t101580_ok : checkTreeNode 12 85 11 [1,6,9,0,5,3,0,4,0,10,2] [] [] t101580 = true := by
  dsimp only [t101580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140450_ok,t140451_ok,t140452_ok,t140453_ok]
  decide +kernel
def t101579 : CertTree := (.branch false t140446 [(3,t140447),(6,t140448),(9,t140449)])
theorem t101579_ok : checkTreeNode 12 85 11 [1,6,9,0,5,3,0,4,10,0,2] [] [] t101579 = true := by
  dsimp only [t101579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140446_ok,t140447_ok,t140448_ok,t140449_ok]
  decide +kernel
def t101578 : CertTree := (.dual 10002 [(345,p 0xbae5a50292712930949488e41862083102),(1034,p 0x174c94a02908),(1724,p 0x174c94a02108),(1035,p 0x5c94a42108)] [])
theorem t101578_ok : checkTreeNode 12 85 11 [1,6,9,0,5,3,10,4,0,0,2] [] [] t101578 = true := by
  decide +kernel
def t101577 : CertTree := (.conflictDup 1 3 3 5)
theorem t101577_ok : checkTreeNode 12 85 11 [1,6,9,10,5,3,0,4,0,0,2] [] [] t101577 = true := by
  decide +kernel
def t101576 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t101576_ok : checkTreeNode 12 85 11 [1,6,9,0,5,3,0,4,0,0,2] [10] [] t101576 = true := by
  decide +kernel
def t63645 : CertTree := (.branch false t101601 [(2,t101602),(3,t101603),(6,t101604),(9,t101605)])
theorem t63645_ok : checkTreeNode 12 85 10 [1,6,0,0,8,3,0,4,5,0,2] [] [] t63645 = true := by
  dsimp only [t63645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101601_ok,t101602_ok,t101603_ok,t101604_ok,t101605_ok]
  decide +kernel
def t63644 : CertTree := (.branch false t101596 [(2,t101597),(4,t101598),(6,t101599),(9,t101600)])
theorem t63644_ok : checkTreeNode 12 85 10 [1,6,0,8,0,3,0,4,5,0,2] [] [] t63644 = true := by
  dsimp only [t63644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101596_ok,t101597_ok,t101598_ok,t101599_ok,t101600_ok]
  decide +kernel
def t63643 : CertTree := (.branch false t101591 [(1,t101592),(3,t101593),(6,t101594),(8,t101595)])
theorem t63643_ok : checkTreeNode 12 85 10 [1,0,6,0,5,3,0,4,0,7,2] [] [] t63643 = true := by
  dsimp only [t63643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101591_ok,t101592_ok,t101593_ok,t101594_ok,t101595_ok]
  decide +kernel
def t63642 : CertTree := (.branch false t101586 [(2,t101587),(3,t101588),(6,t101589),(8,t101590)])
theorem t63642_ok : checkTreeNode 12 85 10 [1,6,0,0,5,3,0,4,0,9,2] [] [] t63642 = true := by
  dsimp only [t63642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101586_ok,t101587_ok,t101588_ok,t101589_ok,t101590_ok]
  decide +kernel
def t63641 : CertTree := (.branch false t101581 [(2,t101582),(3,t101583),(6,t101584),(9,t101585)])
theorem t63641_ok : checkTreeNode 12 85 10 [1,6,0,0,5,3,0,4,9,0,2] [] [] t63641 = true := by
  dsimp only [t63641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101581_ok,t101582_ok,t101583_ok,t101584_ok,t101585_ok]
  decide +kernel
def t63640 : CertTree := (.dual 40 [(1,p 0x175cb4a0524e25261292913c618830c2),(7,p 0x2eb92940d1c318818c2),(2,p 0xb92948b1c318818c2)] [])
theorem t63640_ok : checkTreeNode 12 85 10 [1,6,0,0,5,3,9,4,0,0,2] [] [] t63640 = true := by
  decide +kernel
def t63639 : CertTree := (.dual 9999 [(667,p 0x175cb4a0b92730939441c834618830c2),(166,p 0x175cb4a0990730839439c834618830c2)] [])
theorem t63639_ok : checkTreeNode 12 85 10 [1,6,0,9,5,3,0,4,0,0,2] [] [] t63639 = true := by
  decide +kernel
def t63638 : CertTree := (.branch false t101576 [(3,t101577),(6,t101578),(8,t101579),(9,t101580)])
theorem t63638_ok : checkTreeNode 12 85 10 [1,6,9,0,5,3,0,4,0,0,2] [] [] t63638 = true := by
  dsimp only [t63638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101576_ok,t101577_ok,t101578_ok,t101579_ok,t101580_ok]
  decide +kernel
def t63637 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t63637_ok : checkTreeNode 12 85 10 [1,6,0,0,5,3,0,4,0,0,2] [9] [] t63637 = true := by
  decide +kernel
def t33972 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t33972_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,0,4,5,8,2] [] [] t33972 = true := by
  decide +kernel
def t33971 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t33971_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,8,4,5,0,2] [] [] t33971 = true := by
  decide +kernel
def t33970 : CertTree := (.advance 7 9 t63645)
theorem t33970_ok : checkTreeNode 12 85 9 [1,6,0,0,8,3,0,4,5,0,2] [] [] t33970 = true := by
  dsimp only [t33970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63645_ok]
  decide +kernel
def t33969 : CertTree := (.advance 7 9 t63644)
theorem t33969_ok : checkTreeNode 12 85 9 [1,6,0,8,0,3,0,4,5,0,2] [] [] t33969 = true := by
  dsimp only [t33969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63644_ok]
  decide +kernel
def t33968 : CertTree := (.dual 10002 [(1250,p 0x172d4916a41324e61e68a41842082102),(417,p 0x5cb5245a904473986962106),(1250,p 0x294a)] [])
theorem t33968_ok : checkTreeNode 12 85 9 [1,6,8,0,0,3,0,4,5,0,2] [] [] t33968 = true := by
  decide +kernel
def t33967 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t33967_ok : checkTreeNode 12 85 9 [1,6,0,0,0,3,0,4,5,0,2] [8] [] t33967 = true := by
  decide +kernel
def t33966 : CertTree := (.advance 9 11 t63643)
theorem t33966_ok : checkTreeNode 12 85 9 [1,0,6,0,5,3,0,4,0,7,2] [] [] t33966 = true := by
  dsimp only [t33966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63643_ok]
  decide +kernel
def t33965 : CertTree := (.branch false t63637 [(2,t63638),(3,t63639),(6,t63640),(8,t63641),(9,t63642)])
theorem t33965_ok : checkTreeNode 12 85 9 [1,6,0,0,5,3,0,4,0,0,2] [] [] t33965 = true := by
  dsimp only [t33965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63637_ok,t63638_ok,t63639_ok,t63640_ok,t63641_ok,t63642_ok]
  decide +kernel
def t17116 : CertTree := (.branch false t33967 [(2,t33968),(3,t33969),(4,t33970),(6,t33971),(9,t33972)])
theorem t17116_ok : checkTreeNode 12 85 8 [1,6,0,0,0,3,0,4,5,0,2] [] [] t17116 = true := by
  dsimp only [t17116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33967_ok,t33968_ok,t33969_ok,t33970_ok,t33971_ok,t33972_ok]
  decide +kernel
def t17115 : CertTree := (.dual 10007 [(132,p 0x2e59cc2ce52279a3082),(789,p 0x2239cc1ce51a48e1882),(1053,p 0x1e39cc1ce51a48e1882),(658,p 0xf1ce61238a1082)] [])
theorem t17115_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,4,6,7,2] [] [] t17115 = true := by
  decide +kernel
def t17114 : CertTree := (.conflictDup 5 7 7 9)
theorem t17114_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,7,4,6,0,2] [] [] t17114 = true := by
  decide +kernel
def t17113 : CertTree := (.dual 10004 [(108,p 0x172d4916a4172ce614728939069a3082),(1021,p 0xb96a48b52099273083946922082),(538,p 0xb96a48a52038a1082)] [])
theorem t17113_ok : checkTreeNode 12 85 8 [1,0,0,7,5,3,0,4,6,0,2] [] [] t17113 = true := by
  decide +kernel
def t17112 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t17112_ok : checkTreeNode 12 85 8 [1,0,7,0,5,3,0,4,6,0,2] [] [] t17112 = true := by
  decide +kernel
def t17111 : CertTree := (.conflictDup 0 2 4 6)
theorem t17111_ok : checkTreeNode 12 85 8 [1,7,0,0,5,3,0,4,6,0,2] [] [] t17111 = true := by
  decide +kernel
def t17110 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17110_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,4,6,0,2] [7] [] t17110 = true := by
  decide +kernel
def t17109 : CertTree := (.advance 4 6 t33966)
theorem t17109_ok : checkTreeNode 12 85 8 [1,0,6,0,5,3,0,4,0,7,2] [] [] t17109 = true := by
  dsimp only [t17109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33966_ok]
  decide +kernel
def t17108 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t17108_ok : checkTreeNode 12 85 8 [1,0,6,0,5,3,0,4,7,0,2] [] [] t17108 = true := by
  decide +kernel
def t17107 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17107_ok : checkTreeNode 12 85 8 [1,0,6,0,5,3,7,4,0,0,2] [] [] t17107 = true := by
  decide +kernel
def t17106 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17106_ok : checkTreeNode 12 85 8 [1,0,6,7,5,3,0,4,0,0,2] [] [] t17106 = true := by
  decide +kernel
def t17105 : CertTree := (.conflictDup 0 2 4 6)
theorem t17105_ok : checkTreeNode 12 85 8 [1,7,6,0,5,3,0,4,0,0,2] [] [] t17105 = true := by
  decide +kernel
def t17104 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17104_ok : checkTreeNode 12 85 8 [1,0,6,0,5,3,0,4,0,0,2] [7] [] t17104 = true := by
  decide +kernel
def t17103 : CertTree := (.advance 4 6 t33965)
theorem t17103_ok : checkTreeNode 12 85 8 [1,6,0,0,5,3,0,4,0,0,2] [] [] t17103 = true := by
  dsimp only [t17103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33965_ok]
  decide +kernel
def t7978 : CertTree := (.dual 10001 [(234,p 0x5cb39879e6922082),(351,p 0x54739879a5922082),(351,p 0x4c739879a58e1882),(204,p 0x4c739879a48e1882),(410,p 0x3c739869648e1882),(146,p 0x3c739869648a1082),(29,p 0x3c739869638a1082),(1140,p 0x739c59238a1082)] [])
theorem t7978_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,4,5,6,2] [] [] t7978 = true := by
  decide +kernel
def t7977 : CertTree := (.conflictDup 5 7 7 9)
theorem t7977_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,6,4,5,0,2] [] [] t7977 = true := by
  decide +kernel
def t7976 : CertTree := (.conflictDup 4 6 7 9)
theorem t7976_ok : checkTreeNode 12 85 7 [1,0,0,0,6,3,0,4,5,0,2] [] [] t7976 = true := by
  decide +kernel
def t7975 : CertTree := (.dual 10003 [(1429,p 0x2e5a922d482649cc3c62905922082),(714,p 0x5a9418a50a1082)] [])
theorem t7975_ok : checkTreeNode 12 85 7 [1,0,0,6,0,3,0,4,5,0,2] [] [] t7975 = true := by
  decide +kernel
def t7974 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t7974_ok : checkTreeNode 12 85 7 [1,0,6,0,0,3,0,4,5,0,2] [] [] t7974 = true := by
  decide +kernel
def t7973 : CertTree := (.advance 0 2 t17116)
theorem t7973_ok : checkTreeNode 12 85 7 [1,6,0,0,0,3,0,4,5,0,2] [] [] t7973 = true := by
  dsimp only [t7973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17116_ok]
  decide +kernel
def t7972 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939889e6962882),(1,p 0x5cb5245a904c839879a5922082),(2,p 0x5cb5245a9044839879a4922082),(3,p 0x2e5a9244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t7972_ok : checkTreeNode 12 85 7 [1,0,0,0,0,3,0,4,5,0,2] [6] [] t7972 = true := by
  decide +kernel
def t7971 : CertTree := (.conflictDup 4 6 9 11)
theorem t7971_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,0,4,0,6,2] [] [] t7971 = true := by
  decide +kernel
def t7970 : CertTree := (.branch false t17110 [(1,t17111),(2,t17112),(3,t17113),(6,t17114),(9,t17115)])
theorem t7970_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,0,4,6,0,2] [] [] t7970 = true := by
  dsimp only [t7970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17110_ok,t17111_ok,t17112_ok,t17113_ok,t17114_ok,t17115_ok]
  decide +kernel
def t7969 : CertTree := (.dual 9998 [(294,p 0x2eb96940b49c524c29252279a3082),(294,p 0x2eb96940a49c4a4c25251e69a3082),(588,p 0x5d725281a38e1882),(883,p 0x5c94a438a1082),(882,p 0x5294)] [])
theorem t7969_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,6,4,0,0,2] [] [] t7969 = true := by
  decide +kernel
def t7968 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7968_ok : checkTreeNode 12 85 7 [1,0,0,6,5,3,0,4,0,0,2] [] [] t7968 = true := by
  decide +kernel
def t7967 : CertTree := (.branch false t17104 [(1,t17105),(3,t17106),(6,t17107),(8,t17108),(9,t17109)])
theorem t7967_ok : checkTreeNode 12 85 7 [1,0,6,0,5,3,0,4,0,0,2] [] [] t7967 = true := by
  dsimp only [t7967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17104_ok,t17105_ok,t17106_ok,t17107_ok,t17108_ok,t17109_ok]
  decide +kernel
def t7966 : CertTree := (.advance 0 2 t17103)
theorem t7966_ok : checkTreeNode 12 85 7 [1,6,0,0,5,3,0,4,0,0,2] [] [] t7966 = true := by
  dsimp only [t7966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17103_ok]
  decide +kernel
def t7965 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t7965_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,0,4,0,0,2] [6] [] t7965 = true := by
  decide +kernel
def t3049 : CertTree := (.branch false t7972 [(1,t7973),(2,t7974),(3,t7975),(4,t7976),(6,t7977),(9,t7978)])
theorem t3049_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,4,5,0,2] [] [] t3049 = true := by
  dsimp only [t3049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7972_ok,t7973_ok,t7974_ok,t7975_ok,t7976_ok,t7977_ok,t7978_ok]
  decide +kernel
def t3048 : CertTree := (.dual 9998 [(375,p 0x5d72d2816938b4989a279a3082),(312,p 0x5d72d2816938b49889e6922082),(250,p 0x5cb4a469638e1882),(438,p 0x5c94a459238e1882),(187,p 0x1725291238e1882),(438,p 0x5a9410840a1082)] [])
theorem t3048_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,5,4,0,0,2] [] [] t3048 = true := by
  decide +kernel
def t3047 : CertTree := (.branch false t7965 [(1,t7966),(2,t7967),(3,t7968),(6,t7969),(8,t7970),(9,t7971)])
theorem t3047_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,0,4,0,0,2] [] [] t3047 = true := by
  dsimp only [t3047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7965_ok,t7966_ok,t7967_ok,t7968_ok,t7969_ok,t7970_ok,t7971_ok]
  decide +kernel
end Pure12L85
