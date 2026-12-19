import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209455 : CertTree := (.conflictDup 5 8 8 11)
theorem t209455_ok : checkTreeNode 12 85 16 [1,9,13,12,5,3,11,7,15,4,2] [] [] t209455 = true := by
  decide +kernel
def t209454 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209454_ok : checkTreeNode 12 85 16 [1,9,13,12,5,3,11,7,0,4,2] [15] [] t209454 = true := by
  decide +kernel
def t209453 : CertTree := (.conflictDup 3 6 8 11)
theorem t209453_ok : checkTreeNode 12 85 16 [1,9,7,13,5,3,11,12,15,4,2] [] [] t209453 = true := by
  decide +kernel
def t209452 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209452_ok : checkTreeNode 12 85 16 [1,9,7,13,5,3,11,12,0,4,2] [15] [] t209452 = true := by
  decide +kernel
def t205577 : CertTree := (.branch false t209454 [(8,t209455)])
theorem t205577_ok : checkTreeNode 12 85 15 [1,9,13,12,5,3,11,7,0,4,2] [] [] t205577 = true := by
  dsimp only [t205577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209454_ok,t209455_ok]
  decide +kernel
def t205576 : CertTree := (.conflictDup 5 7 8 10)
theorem t205576_ok : checkTreeNode 12 85 15 [1,10,0,7,5,3,14,9,13,4,2] [] [] t205576 = true := by
  decide +kernel
def t205575 : CertTree := (.conflictDup 2 5 7 10)
theorem t205575_ok : checkTreeNode 12 85 15 [1,10,14,7,5,3,0,9,13,4,2] [] [] t205575 = true := by
  decide +kernel
def t205574 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205574_ok : checkTreeNode 12 85 15 [1,10,0,7,5,3,0,9,13,4,2] [14] [] t205574 = true := by
  decide +kernel
def t205573 : CertTree := (.conflictDup 1 3 5 7)
theorem t205573_ok : checkTreeNode 12 85 15 [1,10,7,0,5,3,14,12,9,4,2] [] [] t205573 = true := by
  decide +kernel
def t205572 : CertTree := (.conflictDup 2 4 7 9)
theorem t205572_ok : checkTreeNode 12 85 15 [1,10,7,14,5,3,0,12,9,4,2] [] [] t205572 = true := by
  decide +kernel
def t205571 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t205571_ok : checkTreeNode 12 85 15 [1,10,7,0,5,3,0,12,9,4,2] [14] [] t205571 = true := by
  decide +kernel
def t205570 : CertTree := (.branch false t209452 [(8,t209453)])
theorem t205570_ok : checkTreeNode 12 85 15 [1,9,7,13,5,3,11,12,0,4,2] [] [] t205570 = true := by
  dsimp only [t205570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209452_ok,t209453_ok]
  decide +kernel
def t195386 : CertTree := (.conflictDup 5 7 8 10)
theorem t195386_ok : checkTreeNode 12 85 14 [1,10,0,9,5,3,13,7,12,4,2] [] [] t195386 = true := by
  decide +kernel
def t195385 : CertTree := (.conflictDup 1 3 7 10)
theorem t195385_ok : checkTreeNode 12 85 14 [1,10,13,9,5,3,0,7,12,4,2] [] [] t195385 = true := by
  decide +kernel
def t195384 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195384_ok : checkTreeNode 12 85 14 [1,10,0,9,5,3,0,7,12,4,2] [13] [] t195384 = true := by
  decide +kernel
def t195383 : CertTree := (.conflictDup 3 6 8 10)
theorem t195383_ok : checkTreeNode 12 85 14 [1,10,12,9,5,3,0,7,13,4,2] [] [] t195383 = true := by
  decide +kernel
def t195382 : CertTree := (.conflictDup 0 3 5 8)
theorem t195382_ok : checkTreeNode 12 85 14 [1,10,12,9,5,3,13,7,0,4,2] [] [] t195382 = true := by
  decide +kernel
def t195381 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195381_ok : checkTreeNode 12 85 14 [1,10,12,9,5,3,0,7,0,4,2] [13] [] t195381 = true := by
  decide +kernel
def t195380 : CertTree := (.conflictDup 4 7 8 11)
theorem t195380_ok : checkTreeNode 12 85 14 [1,9,0,12,5,3,11,7,13,4,2] [] [] t195380 = true := by
  decide +kernel
def t195379 : CertTree := (.advance 5 7 t205577)
theorem t195379_ok : checkTreeNode 12 85 14 [1,9,13,12,5,3,11,7,0,4,2] [] [] t195379 = true := by
  dsimp only [t195379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205577_ok]
  decide +kernel
def t195378 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195378_ok : checkTreeNode 12 85 14 [1,9,0,12,5,3,11,7,0,4,2] [13] [] t195378 = true := by
  decide +kernel
def t195377 : CertTree := (.conflictDup 3 6 8 11)
theorem t195377_ok : checkTreeNode 12 85 14 [1,9,12,11,5,3,0,7,13,4,2] [] [] t195377 = true := by
  decide +kernel
def t195376 : CertTree := (.conflictDup 2 4 5 8)
theorem t195376_ok : checkTreeNode 12 85 14 [1,9,12,11,5,3,13,7,0,4,2] [] [] t195376 = true := by
  decide +kernel
def t195375 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195375_ok : checkTreeNode 12 85 14 [1,9,12,11,5,3,0,7,0,4,2] [13] [] t195375 = true := by
  decide +kernel
def t195374 : CertTree := (.conflictDup 5 7 8 10)
theorem t195374_ok : checkTreeNode 12 85 14 [1,9,11,0,5,3,13,7,12,4,2] [] [] t195374 = true := by
  decide +kernel
def t195373 : CertTree := (.conflictDup 3 5 8 11)
theorem t195373_ok : checkTreeNode 12 85 14 [1,9,11,13,5,3,0,7,12,4,2] [] [] t195373 = true := by
  decide +kernel
def t195372 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195372_ok : checkTreeNode 12 85 14 [1,9,11,0,5,3,0,7,12,4,2] [13] [] t195372 = true := by
  decide +kernel
def t195371 : CertTree := (.branch false t205574 [(2,t205575),(6,t205576)])
theorem t195371_ok : checkTreeNode 12 85 14 [1,10,0,7,5,3,0,9,13,4,2] [] [] t195371 = true := by
  dsimp only [t195371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205574_ok,t205575_ok,t205576_ok]
  decide +kernel
def t195370 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t195370_ok : checkTreeNode 12 85 14 [1,10,0,7,5,3,13,9,0,4,2] [] [] t195370 = true := by
  decide +kernel
def t195369 : CertTree := (.dual 7 [(1,p 0x5cb4a0890730839439c8)] [])
theorem t195369_ok : checkTreeNode 12 85 14 [1,10,13,7,5,3,0,9,0,4,2] [] [] t195369 = true := by
  decide +kernel
def t195368 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195368_ok : checkTreeNode 12 85 14 [1,10,0,7,5,3,0,9,0,4,2] [13] [] t195368 = true := by
  decide +kernel
def t195367 : CertTree := (.branch false t205571 [(3,t205572),(6,t205573)])
theorem t195367_ok : checkTreeNode 12 85 14 [1,10,7,0,5,3,0,12,9,4,2] [] [] t195367 = true := by
  dsimp only [t195367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205571_ok,t205572_ok,t205573_ok]
  decide +kernel
def t195366 : CertTree := (.conflictDup 1 3 8 10)
theorem t195366_ok : checkTreeNode 12 85 14 [1,10,7,0,5,3,12,9,13,4,2] [] [] t195366 = true := by
  decide +kernel
def t195365 : CertTree := (.conflictDup 3 6 6 8)
theorem t195365_ok : checkTreeNode 12 85 14 [1,10,7,13,5,3,12,9,0,4,2] [] [] t195365 = true := by
  decide +kernel
def t195364 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195364_ok : checkTreeNode 12 85 14 [1,10,7,0,5,3,12,9,0,4,2] [13] [] t195364 = true := by
  decide +kernel
def t195363 : CertTree := (.conflictDup 0 3 8 10)
theorem t195363_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,12,11,13,4,2] [] [] t195363 = true := by
  decide +kernel
def t195362 : CertTree := (.conflictDup 2 4 4 7)
theorem t195362_ok : checkTreeNode 12 85 14 [1,9,7,13,5,3,12,11,0,4,2] [] [] t195362 = true := by
  decide +kernel
def t195361 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195361_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,12,11,0,4,2] [13] [] t195361 = true := by
  decide +kernel
def t195360 : CertTree := (.conflictDup 4 7 8 11)
theorem t195360_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,11,12,13,4,2] [] [] t195360 = true := by
  decide +kernel
def t195359 : CertTree := (.advance 5 7 t205570)
theorem t195359_ok : checkTreeNode 12 85 14 [1,9,7,13,5,3,11,12,0,4,2] [] [] t195359 = true := by
  dsimp only [t195359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205570_ok]
  decide +kernel
def t195358 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195358_ok : checkTreeNode 12 85 14 [1,9,7,0,5,3,11,12,0,4,2] [13] [] t195358 = true := by
  decide +kernel
def t174568 : CertTree := (.branch false t195384 [(2,t195385),(6,t195386)])
theorem t174568_ok : checkTreeNode 12 85 13 [1,10,0,9,5,3,0,7,12,4,2] [] [] t174568 = true := by
  dsimp only [t174568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195384_ok,t195385_ok,t195386_ok]
  decide +kernel
def t174567 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t174567_ok : checkTreeNode 12 85 13 [1,10,0,9,5,3,12,7,0,4,2] [] [] t174567 = true := by
  decide +kernel
def t174566 : CertTree := (.branch false t195381 [(6,t195382),(8,t195383)])
theorem t174566_ok : checkTreeNode 12 85 13 [1,10,12,9,5,3,0,7,0,4,2] [] [] t174566 = true := by
  dsimp only [t174566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195381_ok,t195382_ok,t195383_ok]
  decide +kernel
def t174565 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174565_ok : checkTreeNode 12 85 13 [1,10,0,9,5,3,0,7,0,4,2] [12] [] t174565 = true := by
  decide +kernel
def t174564 : CertTree := (.conflictDup 1 3 7 9)
theorem t174564_ok : checkTreeNode 12 85 13 [1,10,9,0,5,3,0,7,12,4,2] [] [] t174564 = true := by
  decide +kernel
def t174563 : CertTree := (.conflictDup 1 3 6 8)
theorem t174563_ok : checkTreeNode 12 85 13 [1,10,9,0,5,3,12,7,0,4,2] [] [] t174563 = true := by
  decide +kernel
def t174562 : CertTree := (.conflictDup 0 3 3 6)
theorem t174562_ok : checkTreeNode 12 85 13 [1,10,9,12,5,3,0,7,0,4,2] [] [] t174562 = true := by
  decide +kernel
def t174561 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174561_ok : checkTreeNode 12 85 13 [1,10,9,0,5,3,0,7,0,4,2] [12] [] t174561 = true := by
  decide +kernel
def t174560 : CertTree := (.conflictDup 5 7 8 10)
theorem t174560_ok : checkTreeNode 12 85 13 [1,9,0,0,5,3,12,7,11,4,2] [] [] t174560 = true := by
  decide +kernel
def t174559 : CertTree := (.conflictDup 3 5 8 11)
theorem t174559_ok : checkTreeNode 12 85 13 [1,9,0,12,5,3,0,7,11,4,2] [] [] t174559 = true := by
  decide +kernel
def t174558 : CertTree := (.conflictDup 0 3 7 10)
theorem t174558_ok : checkTreeNode 12 85 13 [1,9,12,0,5,3,0,7,11,4,2] [] [] t174558 = true := by
  decide +kernel
def t174557 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t174557_ok : checkTreeNode 12 85 13 [1,9,0,0,5,3,0,7,11,4,2] [12] [] t174557 = true := by
  decide +kernel
def t174556 : CertTree := (.conflictDup 6 8 8 11)
theorem t174556_ok : checkTreeNode 12 85 13 [1,9,0,0,5,3,11,7,12,4,2] [] [] t174556 = true := by
  decide +kernel
def t174555 : CertTree := (.branch false t195378 [(2,t195379),(8,t195380)])
theorem t174555_ok : checkTreeNode 12 85 13 [1,9,0,12,5,3,11,7,0,4,2] [] [] t174555 = true := by
  dsimp only [t174555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195378_ok,t195379_ok,t195380_ok]
  decide +kernel
def t174554 : CertTree := (.conflictDup 1 3 5 8)
theorem t174554_ok : checkTreeNode 12 85 13 [1,9,12,0,5,3,11,7,0,4,2] [] [] t174554 = true := by
  decide +kernel
def t174553 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174553_ok : checkTreeNode 12 85 13 [1,9,0,0,5,3,11,7,0,4,2] [12] [] t174553 = true := by
  decide +kernel
def t174552 : CertTree := (.conflictDup 3 5 8 10)
theorem t174552_ok : checkTreeNode 12 85 13 [1,9,0,11,5,3,0,7,12,4,2] [] [] t174552 = true := by
  decide +kernel
def t174551 : CertTree := (.conflictDup 3 6 6 8)
theorem t174551_ok : checkTreeNode 12 85 13 [1,9,0,11,5,3,12,7,0,4,2] [] [] t174551 = true := by
  decide +kernel
def t174550 : CertTree := (.branch false t195375 [(6,t195376),(8,t195377)])
theorem t174550_ok : checkTreeNode 12 85 13 [1,9,12,11,5,3,0,7,0,4,2] [] [] t174550 = true := by
  dsimp only [t174550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195375_ok,t195376_ok,t195377_ok]
  decide +kernel
def t174549 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t174549_ok : checkTreeNode 12 85 13 [1,9,0,11,5,3,0,7,0,4,2] [12] [] t174549 = true := by
  decide +kernel
def t174548 : CertTree := (.branch false t195372 [(3,t195373),(6,t195374)])
theorem t174548_ok : checkTreeNode 12 85 13 [1,9,11,0,5,3,0,7,12,4,2] [] [] t174548 = true := by
  dsimp only [t174548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195372_ok,t195373_ok,t195374_ok]
  decide +kernel
def t174547 : CertTree := (.conflictDup 1 3 4 7)
theorem t174547_ok : checkTreeNode 12 85 13 [1,9,11,0,5,3,12,7,0,4,2] [] [] t174547 = true := by
  decide +kernel
def t174546 : CertTree := (.conflictDup 1 3 3 6)
theorem t174546_ok : checkTreeNode 12 85 13 [1,9,11,12,5,3,0,7,0,4,2] [] [] t174546 = true := by
  decide +kernel
def t174545 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174545_ok : checkTreeNode 12 85 13 [1,9,11,0,5,3,0,7,0,4,2] [12] [] t174545 = true := by
  decide +kernel
def t174544 : CertTree := (.branch false t195368 [(2,t195369),(6,t195370),(8,t195371)])
theorem t174544_ok : checkTreeNode 12 85 13 [1,10,0,7,5,3,0,9,0,4,2] [] [] t174544 = true := by
  dsimp only [t174544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195368_ok,t195369_ok,t195370_ok,t195371_ok]
  decide +kernel
def t174543 : CertTree := (.advance 8 10 t195367)
theorem t174543_ok : checkTreeNode 12 85 13 [1,10,7,0,5,3,0,12,9,4,2] [] [] t174543 = true := by
  dsimp only [t174543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195367_ok]
  decide +kernel
def t174542 : CertTree := (.conflictDup 5 7 8 11)
theorem t174542_ok : checkTreeNode 12 85 13 [1,10,7,0,5,3,12,0,9,4,2] [] [] t174542 = true := by
  decide +kernel
def t174541 : CertTree := (.conflictDup 1 3 3 5)
theorem t174541_ok : checkTreeNode 12 85 13 [1,10,7,12,5,3,0,0,9,4,2] [] [] t174541 = true := by
  decide +kernel
def t174540 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t174540_ok : checkTreeNode 12 85 13 [1,10,7,0,5,3,0,0,9,4,2] [12] [] t174540 = true := by
  decide +kernel
def t174539 : CertTree := (.conflictDup 0 3 8 11)
theorem t174539_ok : checkTreeNode 12 85 13 [1,10,7,0,5,3,0,9,12,4,2] [] [] t174539 = true := by
  decide +kernel
def t174538 : CertTree := (.branch false t195364 [(3,t195365),(8,t195366)])
theorem t174538_ok : checkTreeNode 12 85 13 [1,10,7,0,5,3,12,9,0,4,2] [] [] t174538 = true := by
  dsimp only [t174538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195364_ok,t195365_ok,t195366_ok]
  decide +kernel
def t174537 : CertTree := (.conflictDup 1 3 3 5)
theorem t174537_ok : checkTreeNode 12 85 13 [1,10,7,12,5,3,0,9,0,4,2] [] [] t174537 = true := by
  decide +kernel
def t174536 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174536_ok : checkTreeNode 12 85 13 [1,10,7,0,5,3,0,9,0,4,2] [12] [] t174536 = true := by
  decide +kernel
def t174535 : CertTree := (.conflictDup 1 3 8 10)
theorem t174535_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,0,11,12,4,2] [] [] t174535 = true := by
  decide +kernel
def t174534 : CertTree := (.branch false t195361 [(3,t195362),(8,t195363)])
theorem t174534_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,12,11,0,4,2] [] [] t174534 = true := by
  dsimp only [t174534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195361_ok,t195362_ok,t195363_ok]
  decide +kernel
def t174533 : CertTree := (.conflictDup 0 3 3 5)
theorem t174533_ok : checkTreeNode 12 85 13 [1,9,7,12,5,3,0,11,0,4,2] [] [] t174533 = true := by
  decide +kernel
def t174532 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174532_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,0,11,0,4,2] [12] [] t174532 = true := by
  decide +kernel
def t174531 : CertTree := (.conflictDup 1 3 8 10)
theorem t174531_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,11,0,12,4,2] [] [] t174531 = true := by
  decide +kernel
def t174530 : CertTree := (.branch false t195358 [(3,t195359),(8,t195360)])
theorem t174530_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,11,12,0,4,2] [] [] t174530 = true := by
  dsimp only [t174530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195358_ok,t195359_ok,t195360_ok]
  decide +kernel
def t174529 : CertTree := (.conflictDup 2 4 4 7)
theorem t174529_ok : checkTreeNode 12 85 13 [1,9,7,12,5,3,11,0,0,4,2] [] [] t174529 = true := by
  decide +kernel
def t174528 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t174528_ok : checkTreeNode 12 85 13 [1,9,7,0,5,3,11,0,0,4,2] [12] [] t174528 = true := by
  decide +kernel
def t140812 : CertTree := (.branch false t174565 [(2,t174566),(6,t174567),(8,t174568)])
theorem t140812_ok : checkTreeNode 12 85 12 [1,10,0,9,5,3,0,7,0,4,2] [] [] t140812 = true := by
  dsimp only [t140812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174565_ok,t174566_ok,t174567_ok,t174568_ok]
  decide +kernel
def t140811 : CertTree := (.branch false t174561 [(3,t174562),(6,t174563),(8,t174564)])
theorem t140811_ok : checkTreeNode 12 85 12 [1,10,9,0,5,3,0,7,0,4,2] [] [] t140811 = true := by
  dsimp only [t140811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174561_ok,t174562_ok,t174563_ok,t174564_ok]
  decide +kernel
def t140810 : CertTree := (.branch false t174557 [(2,t174558),(3,t174559),(6,t174560)])
theorem t140810_ok : checkTreeNode 12 85 12 [1,9,0,0,5,3,0,7,11,4,2] [] [] t140810 = true := by
  dsimp only [t140810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174557_ok,t174558_ok,t174559_ok,t174560_ok]
  decide +kernel
def t140809 : CertTree := (.branch false t174553 [(2,t174554),(3,t174555),(8,t174556)])
theorem t140809_ok : checkTreeNode 12 85 12 [1,9,0,0,5,3,11,7,0,4,2] [] [] t140809 = true := by
  dsimp only [t140809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174553_ok,t174554_ok,t174555_ok,t174556_ok]
  decide +kernel
def t140808 : CertTree := (.branch false t174549 [(2,t174550),(6,t174551),(8,t174552)])
theorem t140808_ok : checkTreeNode 12 85 12 [1,9,0,11,5,3,0,7,0,4,2] [] [] t140808 = true := by
  dsimp only [t140808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174549_ok,t174550_ok,t174551_ok,t174552_ok]
  decide +kernel
def t140807 : CertTree := (.branch false t174545 [(3,t174546),(6,t174547),(8,t174548)])
theorem t140807_ok : checkTreeNode 12 85 12 [1,9,11,0,5,3,0,7,0,4,2] [] [] t140807 = true := by
  dsimp only [t140807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174545_ok,t174546_ok,t174547_ok,t174548_ok]
  decide +kernel
def t140806 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t140806_ok : checkTreeNode 12 85 12 [1,9,0,0,5,3,0,7,0,4,2] [11] [] t140806 = true := by
  decide +kernel
def t140805 : CertTree := (.advance 3 5 t174544)
theorem t140805_ok : checkTreeNode 12 85 12 [1,10,0,7,5,3,0,9,0,4,2] [] [] t140805 = true := by
  dsimp only [t140805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174544_ok]
  decide +kernel
def t140804 : CertTree := (.conflictDup 4 7 7 9)
theorem t140804_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,11,10,9,4,2] [] [] t140804 = true := by
  decide +kernel
def t140803 : CertTree := (.conflictDup 2 5 7 10)
theorem t140803_ok : checkTreeNode 12 85 12 [1,0,7,11,5,3,0,10,9,4,2] [] [] t140803 = true := by
  decide +kernel
def t140802 : CertTree := (.conflictDup 0 3 7 9)
theorem t140802_ok : checkTreeNode 12 85 12 [1,11,7,0,5,3,0,10,9,4,2] [] [] t140802 = true := by
  decide +kernel
def t140801 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t140801_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,0,10,9,4,2] [11] [] t140801 = true := by
  decide +kernel
def t140800 : CertTree := (.branch false t174540 [(3,t174541),(6,t174542),(7,t174543)])
theorem t140800_ok : checkTreeNode 12 85 12 [1,10,7,0,5,3,0,0,9,4,2] [] [] t140800 = true := by
  dsimp only [t140800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174540_ok,t174541_ok,t174542_ok,t174543_ok]
  decide +kernel
def t140799 : CertTree := (.conflictDup 5 7 8 10)
theorem t140799_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,11,9,10,4,2] [] [] t140799 = true := by
  decide +kernel
def t140798 : CertTree := (.conflictDup 3 5 8 11)
theorem t140798_ok : checkTreeNode 12 85 12 [1,0,7,11,5,3,0,9,10,4,2] [] [] t140798 = true := by
  decide +kernel
def t140797 : CertTree := (.conflictDup 0 3 7 9)
theorem t140797_ok : checkTreeNode 12 85 12 [1,11,7,0,5,3,0,9,10,4,2] [] [] t140797 = true := by
  decide +kernel
def t140796 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t140796_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,0,9,10,4,2] [11] [] t140796 = true := by
  decide +kernel
def t140795 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t140795_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,10,9,11,4,2] [] [] t140795 = true := by
  decide +kernel
def t140794 : CertTree := (.conflictDup 3 6 6 8)
theorem t140794_ok : checkTreeNode 12 85 12 [1,0,7,11,5,3,10,9,0,4,2] [] [] t140794 = true := by
  decide +kernel
def t140793 : CertTree := (.conflictDup 0 3 6 8)
theorem t140793_ok : checkTreeNode 12 85 12 [1,11,7,0,5,3,10,9,0,4,2] [] [] t140793 = true := by
  decide +kernel
def t140792 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t140792_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,10,9,0,4,2] [11] [] t140792 = true := by
  decide +kernel
def t140791 : CertTree := (.branch false t174536 [(3,t174537),(6,t174538),(8,t174539)])
theorem t140791_ok : checkTreeNode 12 85 12 [1,10,7,0,5,3,0,9,0,4,2] [] [] t140791 = true := by
  dsimp only [t140791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174536_ok,t174537_ok,t174538_ok,t174539_ok]
  decide +kernel
def t140790 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t140790_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,9,11,10,4,2] [] [] t140790 = true := by
  decide +kernel
def t140789 : CertTree := (.conflictDup 3 5 8 11)
theorem t140789_ok : checkTreeNode 12 85 12 [1,0,7,11,5,3,9,0,10,4,2] [] [] t140789 = true := by
  decide +kernel
def t140788 : CertTree := (.conflictDup 0 2 5 7)
theorem t140788_ok : checkTreeNode 12 85 12 [1,11,7,0,5,3,9,0,10,4,2] [] [] t140788 = true := by
  decide +kernel
def t140787 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t140787_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,9,0,10,4,2] [11] [] t140787 = true := by
  decide +kernel
def t140786 : CertTree := (.conflictDup 4 7 8 11)
theorem t140786_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,9,10,11,4,2] [] [] t140786 = true := by
  decide +kernel
def t140785 : CertTree := (.conflictDup 3 6 6 8)
theorem t140785_ok : checkTreeNode 12 85 12 [1,0,7,11,5,3,9,10,0,4,2] [] [] t140785 = true := by
  decide +kernel
def t140784 : CertTree := (.conflictDup 0 3 6 8)
theorem t140784_ok : checkTreeNode 12 85 12 [1,11,7,0,5,3,9,10,0,4,2] [] [] t140784 = true := by
  decide +kernel
def t140783 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t140783_ok : checkTreeNode 12 85 12 [1,0,7,0,5,3,9,10,0,4,2] [11] [] t140783 = true := by
  decide +kernel
def t140782 : CertTree := (.conflictDup 0 3 8 11)
theorem t140782_ok : checkTreeNode 12 85 12 [1,9,7,0,5,3,0,0,11,4,2] [] [] t140782 = true := by
  decide +kernel
def t140781 : CertTree := (.branch false t174532 [(3,t174533),(6,t174534),(8,t174535)])
theorem t140781_ok : checkTreeNode 12 85 12 [1,9,7,0,5,3,0,11,0,4,2] [] [] t140781 = true := by
  dsimp only [t140781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174532_ok,t174533_ok,t174534_ok,t174535_ok]
  decide +kernel
def t140780 : CertTree := (.branch false t174528 [(3,t174529),(7,t174530),(8,t174531)])
theorem t140780_ok : checkTreeNode 12 85 12 [1,9,7,0,5,3,11,0,0,4,2] [] [] t140780 = true := by
  dsimp only [t140780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174528_ok,t174529_ok,t174530_ok,t174531_ok]
  decide +kernel
def t140779 : CertTree := (.conflictDup 1 3 3 5)
theorem t140779_ok : checkTreeNode 12 85 12 [1,9,7,11,5,3,0,0,0,4,2] [] [] t140779 = true := by
  decide +kernel
def t140778 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t140778_ok : checkTreeNode 12 85 12 [1,9,7,0,5,3,0,0,0,4,2] [11] [] t140778 = true := by
  decide +kernel
def t101925 : CertTree := (.conflictDup 3 5 8 10)
theorem t101925_ok : checkTreeNode 12 85 11 [1,0,0,9,5,3,0,7,10,4,2] [] [] t101925 = true := by
  decide +kernel
def t101924 : CertTree := (.conflictDup 3 6 6 8)
theorem t101924_ok : checkTreeNode 12 85 11 [1,0,0,9,5,3,10,7,0,4,2] [] [] t101924 = true := by
  decide +kernel
def t101923 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101923_ok : checkTreeNode 12 85 11 [1,0,10,9,5,3,0,7,0,4,2] [] [] t101923 = true := by
  decide +kernel
def t101922 : CertTree := (.advance 0 2 t140812)
theorem t101922_ok : checkTreeNode 12 85 11 [1,10,0,9,5,3,0,7,0,4,2] [] [] t101922 = true := by
  dsimp only [t101922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140812_ok]
  decide +kernel
def t101921 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t101921_ok : checkTreeNode 12 85 11 [1,0,0,9,5,3,0,7,0,4,2] [10] [] t101921 = true := by
  decide +kernel
def t101920 : CertTree := (.dual 5 [(1,p 0x1120e60e728d14830e1882)] [])
theorem t101920_ok : checkTreeNode 12 85 11 [1,0,9,0,5,3,0,7,10,4,2] [] [] t101920 = true := by
  decide +kernel
def t101919 : CertTree := (.dual 10004 [(455,p 0x5cb4a05a4e2d2616929120831a3082),(454,p 0x172d2812938d18830e1882)] [])
theorem t101919_ok : checkTreeNode 12 85 11 [1,0,9,0,5,3,10,7,0,4,2] [] [] t101919 = true := by
  decide +kernel
def t101918 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101918_ok : checkTreeNode 12 85 11 [1,0,9,10,5,3,0,7,0,4,2] [] [] t101918 = true := by
  decide +kernel
def t101917 : CertTree := (.advance 0 2 t140811)
theorem t101917_ok : checkTreeNode 12 85 11 [1,10,9,0,5,3,0,7,0,4,2] [] [] t101917 = true := by
  dsimp only [t101917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140811_ok]
  decide +kernel
def t101916 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101916_ok : checkTreeNode 12 85 11 [1,0,9,0,5,3,0,7,0,4,2] [10] [] t101916 = true := by
  decide +kernel
def t101915 : CertTree := (.branch false t140806 [(2,t140807),(3,t140808),(6,t140809),(8,t140810)])
theorem t101915_ok : checkTreeNode 12 85 11 [1,9,0,0,5,3,0,7,0,4,2] [] [] t101915 = true := by
  dsimp only [t101915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140806_ok,t140807_ok,t140808_ok,t140809_ok,t140810_ok]
  decide +kernel
def t101914 : CertTree := (.dual 10007 [(455,p 0x172ce612728839079a3082),(2045,p 0x739c48a1082),(682,p 0x1ce70a1082)] [])
theorem t101914_ok : checkTreeNode 12 85 11 [1,0,0,7,5,3,0,9,10,4,2] [] [] t101914 = true := by
  decide +kernel
def t101913 : CertTree := (.dual 9998 [(294,p 0x2e5a502d2714930a49479a3082),(294,p 0x2e5a50292712930949469a3082),(588,p 0x5c94a038e1882),(883,p 0x94a438a1082)] [])
theorem t101913_ok : checkTreeNode 12 85 11 [1,0,0,7,5,3,10,9,0,4,2] [] [] t101913 = true := by
  decide +kernel
def t101912 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101912_ok : checkTreeNode 12 85 11 [1,0,10,7,5,3,0,9,0,4,2] [] [] t101912 = true := by
  decide +kernel
def t101911 : CertTree := (.advance 0 2 t140805)
theorem t101911_ok : checkTreeNode 12 85 11 [1,10,0,7,5,3,0,9,0,4,2] [] [] t101911 = true := by
  dsimp only [t101911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140805_ok]
  decide +kernel
def t101910 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t101910_ok : checkTreeNode 12 85 11 [1,0,0,7,5,3,0,9,0,4,2] [10] [] t101910 = true := by
  decide +kernel
def t101909 : CertTree := (.branch false t140801 [(1,t140802),(3,t140803),(6,t140804)])
theorem t101909_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,0,10,9,4,2] [] [] t101909 = true := by
  dsimp only [t101909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140801_ok,t140802_ok,t140803_ok,t140804_ok]
  decide +kernel
def t101908 : CertTree := (.conflictDup 5 7 8 10)
theorem t101908_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,10,0,9,4,2] [] [] t101908 = true := by
  decide +kernel
def t101907 : CertTree := (.conflictDup 3 5 8 11)
theorem t101907_ok : checkTreeNode 12 85 11 [1,0,7,10,5,3,0,0,9,4,2] [] [] t101907 = true := by
  decide +kernel
def t101906 : CertTree := (.advance 0 2 t140800)
theorem t101906_ok : checkTreeNode 12 85 11 [1,10,7,0,5,3,0,0,9,4,2] [] [] t101906 = true := by
  dsimp only [t101906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140800_ok]
  decide +kernel
def t101905 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t101905_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,0,0,9,4,2] [10] [] t101905 = true := by
  decide +kernel
def t101904 : CertTree := (.branch false t140796 [(1,t140797),(3,t140798),(6,t140799)])
theorem t101904_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,0,9,10,4,2] [] [] t101904 = true := by
  dsimp only [t101904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140796_ok,t140797_ok,t140798_ok,t140799_ok]
  decide +kernel
def t101903 : CertTree := (.branch false t140792 [(1,t140793),(3,t140794),(8,t140795)])
theorem t101903_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,10,9,0,4,2] [] [] t101903 = true := by
  dsimp only [t101903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140792_ok,t140793_ok,t140794_ok,t140795_ok]
  decide +kernel
def t101902 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101902_ok : checkTreeNode 12 85 11 [1,0,7,10,5,3,0,9,0,4,2] [] [] t101902 = true := by
  decide +kernel
def t101901 : CertTree := (.advance 0 2 t140791)
theorem t101901_ok : checkTreeNode 12 85 11 [1,10,7,0,5,3,0,9,0,4,2] [] [] t101901 = true := by
  dsimp only [t101901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140791_ok]
  decide +kernel
def t101900 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101900_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,0,9,0,4,2] [10] [] t101900 = true := by
  decide +kernel
def t101899 : CertTree := (.branch false t140787 [(1,t140788),(3,t140789),(7,t140790)])
theorem t101899_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,9,0,10,4,2] [] [] t101899 = true := by
  dsimp only [t101899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140787_ok,t140788_ok,t140789_ok,t140790_ok]
  decide +kernel
def t101898 : CertTree := (.branch false t140783 [(1,t140784),(3,t140785),(8,t140786)])
theorem t101898_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,9,10,0,4,2] [] [] t101898 = true := by
  dsimp only [t101898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140783_ok,t140784_ok,t140785_ok,t140786_ok]
  decide +kernel
def t101897 : CertTree := (.conflictDup 2 4 4 7)
theorem t101897_ok : checkTreeNode 12 85 11 [1,0,7,10,5,3,9,0,0,4,2] [] [] t101897 = true := by
  decide +kernel
def t101896 : CertTree := (.conflictDup 1 3 4 7)
theorem t101896_ok : checkTreeNode 12 85 11 [1,10,7,0,5,3,9,0,0,4,2] [] [] t101896 = true := by
  decide +kernel
def t101895 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t101895_ok : checkTreeNode 12 85 11 [1,0,7,0,5,3,9,0,0,4,2] [10] [] t101895 = true := by
  decide +kernel
def t101894 : CertTree := (.branch false t140778 [(3,t140779),(6,t140780),(7,t140781),(8,t140782)])
theorem t101894_ok : checkTreeNode 12 85 11 [1,9,7,0,5,3,0,0,0,4,2] [] [] t101894 = true := by
  dsimp only [t101894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140778_ok,t140779_ok,t140780_ok,t140781_ok,t140782_ok]
  decide +kernel
def t63947 : CertTree := (.dual 5 [(1,p 0x2241cc1ce51a58e1882)] [])
theorem t63947_ok : checkTreeNode 12 85 10 [1,0,0,0,5,3,0,7,9,4,2] [] [] t63947 = true := by
  decide +kernel
def t63946 : CertTree := (.dual 9999 [(597,p 0xb96940b49c5a4c2d252289a3082),(149,p 0x2e5a5025271a38e1882),(1194,p 0x38a1082)] [])
theorem t63946_ok : checkTreeNode 12 85 10 [1,0,0,0,5,3,9,7,0,4,2] [] [] t63946 = true := by
  decide +kernel
def t63945 : CertTree := (.branch false t101921 [(1,t101922),(2,t101923),(6,t101924),(8,t101925)])
theorem t63945_ok : checkTreeNode 12 85 10 [1,0,0,9,5,3,0,7,0,4,2] [] [] t63945 = true := by
  dsimp only [t63945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101921_ok,t101922_ok,t101923_ok,t101924_ok,t101925_ok]
  decide +kernel
def t63944 : CertTree := (.branch false t101916 [(1,t101917),(3,t101918),(6,t101919),(8,t101920)])
theorem t63944_ok : checkTreeNode 12 85 10 [1,0,9,0,5,3,0,7,0,4,2] [] [] t63944 = true := by
  dsimp only [t63944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101916_ok,t101917_ok,t101918_ok,t101919_ok,t101920_ok]
  decide +kernel
def t63943 : CertTree := (.advance 0 2 t101915)
theorem t63943_ok : checkTreeNode 12 85 10 [1,9,0,0,5,3,0,7,0,4,2] [] [] t63943 = true := by
  dsimp only [t63943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101915_ok]
  decide +kernel
def t63942 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t63942_ok : checkTreeNode 12 85 10 [1,0,0,0,5,3,0,7,0,4,2] [9] [] t63942 = true := by
  decide +kernel
def t63941 : CertTree := (.conflictDup 3 6 8 11)
theorem t63941_ok : checkTreeNode 12 85 10 [1,0,0,7,5,3,0,0,9,4,2] [] [] t63941 = true := by
  decide +kernel
def t63940 : CertTree := (.branch false t101910 [(1,t101911),(2,t101912),(6,t101913),(8,t101914)])
theorem t63940_ok : checkTreeNode 12 85 10 [1,0,0,7,5,3,0,9,0,4,2] [] [] t63940 = true := by
  dsimp only [t63940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101910_ok,t101911_ok,t101912_ok,t101913_ok,t101914_ok]
  decide +kernel
def t63939 : CertTree := (.conflictDup 3 5 5 7)
theorem t63939_ok : checkTreeNode 12 85 10 [1,0,0,7,5,3,9,0,0,4,2] [] [] t63939 = true := by
  decide +kernel
def t63938 : CertTree := (.dual 10002 [(357,p 0xbae890730839439c81ce3122082),(357,p 0x5d744839839ca1ce4122082),(715,p 0x2eba241cc1ce5122082),(357,p 0x2e9a239cc1ce50e1882)] [])
theorem t63938_ok : checkTreeNode 12 85 10 [1,0,9,7,5,3,0,0,0,4,2] [] [] t63938 = true := by
  decide +kernel
def t63937 : CertTree := (.dual 9999 [(588,p 0xbae890730839439c834618830c2),(2941,p 0x5513c739818c6),(589,p 0x264210),(2353,p 0x4210)] [])
theorem t63937_ok : checkTreeNode 12 85 10 [1,9,0,7,5,3,0,0,0,4,2] [] [] t63937 = true := by
  decide +kernel
def t63936 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t63936_ok : checkTreeNode 12 85 10 [1,0,0,7,5,3,0,0,0,4,2] [9] [] t63936 = true := by
  decide +kernel
def t63935 : CertTree := (.branch false t101905 [(1,t101906),(3,t101907),(6,t101908),(7,t101909)])
theorem t63935_ok : checkTreeNode 12 85 10 [1,0,7,0,5,3,0,0,9,4,2] [] [] t63935 = true := by
  dsimp only [t63935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101905_ok,t101906_ok,t101907_ok,t101908_ok,t101909_ok]
  decide +kernel
def t63934 : CertTree := (.branch false t101900 [(1,t101901),(3,t101902),(6,t101903),(8,t101904)])
theorem t63934_ok : checkTreeNode 12 85 10 [1,0,7,0,5,3,0,9,0,4,2] [] [] t63934 = true := by
  dsimp only [t63934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101900_ok,t101901_ok,t101902_ok,t101903_ok,t101904_ok]
  decide +kernel
def t63933 : CertTree := (.branch false t101895 [(1,t101896),(3,t101897),(7,t101898),(8,t101899)])
theorem t63933_ok : checkTreeNode 12 85 10 [1,0,7,0,5,3,9,0,0,4,2] [] [] t63933 = true := by
  dsimp only [t63933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101895_ok,t101896_ok,t101897_ok,t101898_ok,t101899_ok]
  decide +kernel
def t63932 : CertTree := (.dual 10002 [(357,p 0xbae890730839439c81ce3122082),(357,p 0x5d744839839ca1ce4122082),(715,p 0x2eba241cc1ce5122082),(357,p 0x2e9a239cc1ce50e1882)] [])
theorem t63932_ok : checkTreeNode 12 85 10 [1,0,7,9,5,3,0,0,0,4,2] [] [] t63932 = true := by
  decide +kernel
def t63931 : CertTree := (.advance 0 2 t101894)
theorem t63931_ok : checkTreeNode 12 85 10 [1,9,7,0,5,3,0,0,0,4,2] [] [] t63931 = true := by
  dsimp only [t63931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101894_ok]
  decide +kernel
def t63930 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t63930_ok : checkTreeNode 12 85 10 [1,0,7,0,5,3,0,0,0,4,2] [9] [] t63930 = true := by
  decide +kernel
def t34131 : CertTree := (.branch false t63942 [(1,t63943),(2,t63944),(3,t63945),(6,t63946),(8,t63947)])
theorem t34131_ok : checkTreeNode 12 85 9 [1,0,0,0,5,3,0,7,0,4,2] [] [] t34131 = true := by
  dsimp only [t34131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63942_ok,t63943_ok,t63944_ok,t63945_ok,t63946_ok,t63947_ok]
  decide +kernel
def t34130 : CertTree := (.branch false t63936 [(1,t63937),(2,t63938),(6,t63939),(7,t63940),(8,t63941)])
theorem t34130_ok : checkTreeNode 12 85 9 [1,0,0,7,5,3,0,0,0,4,2] [] [] t34130 = true := by
  dsimp only [t34130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63936_ok,t63937_ok,t63938_ok,t63939_ok,t63940_ok,t63941_ok]
  decide +kernel
def t34129 : CertTree := (.branch false t63930 [(1,t63931),(3,t63932),(6,t63933),(7,t63934),(8,t63935)])
theorem t34129_ok : checkTreeNode 12 85 9 [1,0,7,0,5,3,0,0,0,4,2] [] [] t34129 = true := by
  dsimp only [t34129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63930_ok,t63931_ok,t63932_ok,t63933_ok,t63934_ok,t63935_ok]
  decide +kernel
def t17220 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce51a58e1882),(1666,p 0x44f1ce61238a1082)] [])
theorem t17220_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,0,7,4,2] [] [] t17220 = true := by
  decide +kernel
def t17219 : CertTree := (.advance 4 6 t34131)
theorem t17219_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,7,0,4,2] [] [] t17219 = true := by
  dsimp only [t17219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34131_ok]
  decide +kernel
def t17218 : CertTree := (.dual 10005 [(417,p 0x175cb41c5a0c2d052279a3082),(277,p 0x5d121071a48e1882),(278,p 0x1721081638a1082),(2084,p 0x1321081238a1082),(1111,p 0x18c6)] [])
theorem t17218_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,7,0,0,4,2] [] [] t17218 = true := by
  decide +kernel
def t17217 : CertTree := (.advance 4 6 t34130)
theorem t17217_ok : checkTreeNode 12 85 8 [1,0,0,7,5,3,0,0,0,4,2] [] [] t17217 = true := by
  dsimp only [t17217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34130_ok]
  decide +kernel
def t17216 : CertTree := (.advance 4 6 t34129)
theorem t17216_ok : checkTreeNode 12 85 8 [1,0,7,0,5,3,0,0,0,4,2] [] [] t17216 = true := by
  dsimp only [t17216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34129_ok]
  decide +kernel
def t17215 : CertTree := (.conflictDup 0 2 4 6)
theorem t17215_ok : checkTreeNode 12 85 8 [1,7,0,0,5,3,0,0,0,4,2] [] [] t17215 = true := by
  decide +kernel
def t17214 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t17214_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,0,0,4,2] [7] [] t17214 = true := by
  decide +kernel
def t8031 : CertTree := (.branch false t17214 [(1,t17215),(2,t17216),(3,t17217),(6,t17218),(7,t17219),(8,t17220)])
theorem t8031_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,0,0,0,4,2] [] [] t8031 = true := by
  dsimp only [t8031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17214_ok,t17215_ok,t17216_ok,t17217_ok,t17218_ok,t17219_ok,t17220_ok]
  decide +kernel
def t3063 : CertTree := (.advance 9 11 t8031)
theorem t3063_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,0,0,0,4,2] [] [] t3063 = true := by
  dsimp only [t3063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8031_ok]
  decide +kernel
end Pure12L85
