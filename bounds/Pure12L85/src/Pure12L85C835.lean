import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211042 : CertTree := (.conflictDup 2 4 8 10)
theorem t211042_ok : checkTreeNode 12 85 18 [1,4,17,7,6,9,3,11,16,8,2] [] [] t211042 = true := by
  decide +kernel
def t211041 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211041_ok : checkTreeNode 12 85 18 [1,4,0,7,6,9,3,11,16,8,2] [17] [] t211041 = true := by
  decide +kernel
def t210633 : CertTree := (.branch false t211041 [(2,t211042)])
theorem t210633_ok : checkTreeNode 12 85 17 [1,4,0,7,6,9,3,11,16,8,2] [] [] t210633 = true := by
  dsimp only [t210633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211041_ok,t211042_ok]
  decide +kernel
def t210632 : CertTree := (.conflictDup 2 4 5 8)
theorem t210632_ok : checkTreeNode 12 85 17 [1,4,16,7,6,9,3,11,0,8,2] [] [] t210632 = true := by
  decide +kernel
def t210631 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210631_ok : checkTreeNode 12 85 17 [1,4,0,7,6,9,3,11,0,8,2] [16] [] t210631 = true := by
  decide +kernel
def t209475 : CertTree := (.conflictDup 5 8 8 10)
theorem t209475_ok : checkTreeNode 12 85 16 [1,4,0,7,6,11,3,9,15,8,2] [] [] t209475 = true := by
  decide +kernel
def t209474 : CertTree := (.conflictDup 0 3 4 7)
theorem t209474_ok : checkTreeNode 12 85 16 [1,4,15,7,6,11,3,9,0,8,2] [] [] t209474 = true := by
  decide +kernel
def t209473 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209473_ok : checkTreeNode 12 85 16 [1,4,0,7,6,11,3,9,0,8,2] [15] [] t209473 = true := by
  decide +kernel
def t209472 : CertTree := (.branch false t210631 [(2,t210632),(8,t210633)])
theorem t209472_ok : checkTreeNode 12 85 16 [1,4,0,7,6,9,3,11,0,8,2] [] [] t209472 = true := by
  dsimp only [t209472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210631_ok,t210632_ok,t210633_ok]
  decide +kernel
def t209471 : CertTree := (.conflictDup 4 6 8 11)
theorem t209471_ok : checkTreeNode 12 85 16 [1,4,12,6,14,10,3,8,15,7,2] [] [] t209471 = true := by
  decide +kernel
def t209470 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209470_ok : checkTreeNode 12 85 16 [1,4,12,6,14,10,3,8,0,7,2] [15] [] t209470 = true := by
  decide +kernel
def t205637 : CertTree := (.conflictDup 6 8 8 10)
theorem t205637_ok : checkTreeNode 12 85 15 [1,4,0,12,6,7,3,14,8,9,2] [] [] t205637 = true := by
  decide +kernel
def t205636 : CertTree := (.conflictDup 0 3 8 11)
theorem t205636_ok : checkTreeNode 12 85 15 [1,4,14,12,6,7,3,0,8,9,2] [] [] t205636 = true := by
  decide +kernel
def t205635 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205635_ok : checkTreeNode 12 85 15 [1,4,0,12,6,7,3,0,8,9,2] [14] [] t205635 = true := by
  decide +kernel
def t205634 : CertTree := (.conflictDup 3 7 7 11)
theorem t205634_ok : checkTreeNode 12 85 15 [1,4,0,7,6,14,3,9,11,8,2] [] [] t205634 = true := by
  decide +kernel
def t205633 : CertTree := (.conflictDup 2 4 8 11)
theorem t205633_ok : checkTreeNode 12 85 15 [1,4,14,7,6,0,3,9,11,8,2] [] [] t205633 = true := by
  decide +kernel
def t205632 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205632_ok : checkTreeNode 12 85 15 [1,4,0,7,6,0,3,9,11,8,2] [14] [] t205632 = true := by
  decide +kernel
def t205631 : CertTree := (.branch false t209473 [(2,t209474),(8,t209475)])
theorem t205631_ok : checkTreeNode 12 85 15 [1,4,0,7,6,11,3,9,0,8,2] [] [] t205631 = true := by
  dsimp only [t205631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209473_ok,t209474_ok,t209475_ok]
  decide +kernel
def t205630 : CertTree := (.conflictDup 3 7 7 9)
theorem t205630_ok : checkTreeNode 12 85 15 [1,4,0,7,6,9,3,14,11,8,2] [] [] t205630 = true := by
  decide +kernel
def t205629 : CertTree := (.conflictDup 2 4 8 11)
theorem t205629_ok : checkTreeNode 12 85 15 [1,4,14,7,6,9,3,0,11,8,2] [] [] t205629 = true := by
  decide +kernel
def t205628 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205628_ok : checkTreeNode 12 85 15 [1,4,0,7,6,9,3,0,11,8,2] [14] [] t205628 = true := by
  decide +kernel
def t205627 : CertTree := (.advance 4 6 t209472)
theorem t205627_ok : checkTreeNode 12 85 15 [1,4,0,7,6,9,3,11,0,8,2] [] [] t205627 = true := by
  dsimp only [t205627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209472_ok]
  decide +kernel
def t205626 : CertTree := (.conflictDup 5 7 8 10)
theorem t205626_ok : checkTreeNode 12 85 15 [1,4,7,0,6,14,3,13,9,8,2] [] [] t205626 = true := by
  decide +kernel
def t205625 : CertTree := (.conflictDup 0 5 7 11)
theorem t205625_ok : checkTreeNode 12 85 15 [1,4,7,14,6,0,3,13,9,8,2] [] [] t205625 = true := by
  decide +kernel
def t205624 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205624_ok : checkTreeNode 12 85 15 [1,4,7,0,6,0,3,13,9,8,2] [14] [] t205624 = true := by
  decide +kernel
def t205623 : CertTree := (.conflictDup 5 8 8 10)
theorem t205623_ok : checkTreeNode 12 85 15 [1,4,0,6,12,10,3,8,14,7,2] [] [] t205623 = true := by
  decide +kernel
def t205622 : CertTree := (.conflictDup 0 4 4 7)
theorem t205622_ok : checkTreeNode 12 85 15 [1,4,14,6,12,10,3,8,0,7,2] [] [] t205622 = true := by
  decide +kernel
def t205621 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205621_ok : checkTreeNode 12 85 15 [1,4,0,6,12,10,3,8,0,7,2] [14] [] t205621 = true := by
  decide +kernel
def t205620 : CertTree := (.conflictDup 0 4 8 11)
theorem t205620_ok : checkTreeNode 12 85 15 [1,4,12,6,0,10,3,8,14,7,2] [] [] t205620 = true := by
  decide +kernel
def t205619 : CertTree := (.branch false t209470 [(8,t209471)])
theorem t205619_ok : checkTreeNode 12 85 15 [1,4,12,6,14,10,3,8,0,7,2] [] [] t205619 = true := by
  dsimp only [t205619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209470_ok,t209471_ok]
  decide +kernel
def t205618 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205618_ok : checkTreeNode 12 85 15 [1,4,12,6,0,10,3,8,0,7,2] [14] [] t205618 = true := by
  decide +kernel
def t205617 : CertTree := (.conflictDup 4 7 8 11)
theorem t205617_ok : checkTreeNode 12 85 15 [1,4,0,6,12,8,3,10,14,7,2] [] [] t205617 = true := by
  decide +kernel
def t205616 : CertTree := (.conflictDup 2 4 4 6)
theorem t205616_ok : checkTreeNode 12 85 15 [1,4,14,6,12,8,3,10,0,7,2] [] [] t205616 = true := by
  decide +kernel
def t205615 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205615_ok : checkTreeNode 12 85 15 [1,4,0,6,12,8,3,10,0,7,2] [14] [] t205615 = true := by
  decide +kernel
def t205614 : CertTree := (.conflictDup 0 4 8 11)
theorem t205614_ok : checkTreeNode 12 85 15 [1,4,12,6,0,8,3,10,14,7,2] [] [] t205614 = true := by
  decide +kernel
def t205613 : CertTree := (.conflictDup 1 4 4 6)
theorem t205613_ok : checkTreeNode 12 85 15 [1,4,12,6,14,8,3,10,0,7,2] [] [] t205613 = true := by
  decide +kernel
def t205612 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t205612_ok : checkTreeNode 12 85 15 [1,4,12,6,0,8,3,10,0,7,2] [14] [] t205612 = true := by
  decide +kernel
def t205611 : CertTree := (.conflictDup 2 4 8 10)
theorem t205611_ok : checkTreeNode 12 85 15 [1,4,14,6,10,8,3,12,13,7,2] [] [] t205611 = true := by
  decide +kernel
def t205610 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205610_ok : checkTreeNode 12 85 15 [1,4,0,6,10,8,3,12,13,7,2] [14] [] t205610 = true := by
  decide +kernel
def t195482 : CertTree := (.branch false t205635 [(2,t205636),(7,t205637)])
theorem t195482_ok : checkTreeNode 12 85 14 [1,4,0,12,6,7,3,0,8,9,2] [] [] t195482 = true := by
  dsimp only [t195482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205635_ok,t205636_ok,t205637_ok]
  decide +kernel
def t195481 : CertTree := (.branch false t205632 [(2,t205633),(5,t205634)])
theorem t195481_ok : checkTreeNode 12 85 14 [1,4,0,7,6,0,3,9,11,8,2] [] [] t195481 = true := by
  dsimp only [t195481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205632_ok,t205633_ok,t205634_ok]
  decide +kernel
def t195480 : CertTree := (.advance 5 7 t205631)
theorem t195480_ok : checkTreeNode 12 85 14 [1,4,0,7,6,11,3,9,0,8,2] [] [] t195480 = true := by
  dsimp only [t195480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205631_ok]
  decide +kernel
def t195479 : CertTree := (.branch false t205628 [(2,t205629),(7,t205630)])
theorem t195479_ok : checkTreeNode 12 85 14 [1,4,0,7,6,9,3,0,11,8,2] [] [] t195479 = true := by
  dsimp only [t195479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205628_ok,t205629_ok,t205630_ok]
  decide +kernel
def t195478 : CertTree := (.advance 6 8 t205627)
theorem t195478_ok : checkTreeNode 12 85 14 [1,4,0,7,6,9,3,11,0,8,2] [] [] t195478 = true := by
  dsimp only [t195478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205627_ok]
  decide +kernel
def t195477 : CertTree := (.branch false t205624 [(3,t205625),(5,t205626)])
theorem t195477_ok : checkTreeNode 12 85 14 [1,4,7,0,6,0,3,13,9,8,2] [] [] t195477 = true := by
  dsimp only [t195477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205624_ok,t205625_ok,t205626_ok]
  decide +kernel
def t195476 : CertTree := (.conflictDup 4 6 8 11)
theorem t195476_ok : checkTreeNode 12 85 14 [1,4,7,0,6,13,3,0,9,8,2] [] [] t195476 = true := by
  decide +kernel
def t195475 : CertTree := (.conflictDup 3 5 8 11)
theorem t195475_ok : checkTreeNode 12 85 14 [1,4,7,13,6,0,3,0,9,8,2] [] [] t195475 = true := by
  decide +kernel
def t195474 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t195474_ok : checkTreeNode 12 85 14 [1,4,7,0,6,0,3,0,9,8,2] [13] [] t195474 = true := by
  decide +kernel
def t195473 : CertTree := (.branch false t205621 [(2,t205622),(8,t205623)])
theorem t195473_ok : checkTreeNode 12 85 14 [1,4,0,6,12,10,3,8,0,7,2] [] [] t195473 = true := by
  dsimp only [t195473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205621_ok,t205622_ok,t205623_ok]
  decide +kernel
def t195472 : CertTree := (.branch false t205618 [(4,t205619),(8,t205620)])
theorem t195472_ok : checkTreeNode 12 85 14 [1,4,12,6,0,10,3,8,0,7,2] [] [] t195472 = true := by
  dsimp only [t195472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205618_ok,t205619_ok,t205620_ok]
  decide +kernel
def t195471 : CertTree := (.conflictDup 3 6 7 11)
theorem t195471_ok : checkTreeNode 12 85 14 [1,4,0,6,10,13,3,8,12,7,2] [] [] t195471 = true := by
  decide +kernel
def t195470 : CertTree := (.conflictDup 2 4 8 10)
theorem t195470_ok : checkTreeNode 12 85 14 [1,4,13,6,10,0,3,8,12,7,2] [] [] t195470 = true := by
  decide +kernel
def t195469 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195469_ok : checkTreeNode 12 85 14 [1,4,0,6,10,0,3,8,12,7,2] [13] [] t195469 = true := by
  decide +kernel
def t195468 : CertTree := (.conflictDup 4 6 8 11)
theorem t195468_ok : checkTreeNode 12 85 14 [1,4,0,6,10,12,3,8,13,7,2] [] [] t195468 = true := by
  decide +kernel
def t195467 : CertTree := (.conflictDup 1 4 5 8)
theorem t195467_ok : checkTreeNode 12 85 14 [1,4,13,6,10,12,3,8,0,7,2] [] [] t195467 = true := by
  decide +kernel
def t195466 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195466_ok : checkTreeNode 12 85 14 [1,4,0,6,10,12,3,8,0,7,2] [13] [] t195466 = true := by
  decide +kernel
def t195465 : CertTree := (.conflictDup 1 4 8 10)
theorem t195465_ok : checkTreeNode 12 85 14 [1,4,10,6,12,0,3,8,13,7,2] [] [] t195465 = true := by
  decide +kernel
def t195464 : CertTree := (.conflictDup 2 4 5 7)
theorem t195464_ok : checkTreeNode 12 85 14 [1,4,10,6,12,13,3,8,0,7,2] [] [] t195464 = true := by
  decide +kernel
def t195463 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195463_ok : checkTreeNode 12 85 14 [1,4,10,6,12,0,3,8,0,7,2] [13] [] t195463 = true := by
  decide +kernel
def t195462 : CertTree := (.conflictDup 3 5 8 11)
theorem t195462_ok : checkTreeNode 12 85 14 [1,4,0,6,13,8,3,12,10,7,2] [] [] t195462 = true := by
  decide +kernel
def t195461 : CertTree := (.conflictDup 2 4 8 11)
theorem t195461_ok : checkTreeNode 12 85 14 [1,4,13,6,0,8,3,12,10,7,2] [] [] t195461 = true := by
  decide +kernel
def t195460 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195460_ok : checkTreeNode 12 85 14 [1,4,0,6,0,8,3,12,10,7,2] [13] [] t195460 = true := by
  decide +kernel
def t195459 : CertTree := (.conflictDup 4 7 7 9)
theorem t195459_ok : checkTreeNode 12 85 14 [1,4,0,6,12,8,3,13,10,7,2] [] [] t195459 = true := by
  decide +kernel
def t195458 : CertTree := (.conflictDup 2 4 8 11)
theorem t195458_ok : checkTreeNode 12 85 14 [1,4,13,6,12,8,3,0,10,7,2] [] [] t195458 = true := by
  decide +kernel
def t195457 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195457_ok : checkTreeNode 12 85 14 [1,4,0,6,12,8,3,0,10,7,2] [13] [] t195457 = true := by
  decide +kernel
def t195456 : CertTree := (.branch false t205615 [(2,t205616),(8,t205617)])
theorem t195456_ok : checkTreeNode 12 85 14 [1,4,0,6,12,8,3,10,0,7,2] [] [] t195456 = true := by
  dsimp only [t195456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205615_ok,t205616_ok,t205617_ok]
  decide +kernel
def t195455 : CertTree := (.branch false t205612 [(4,t205613),(8,t205614)])
theorem t195455_ok : checkTreeNode 12 85 14 [1,4,12,6,0,8,3,10,0,7,2] [] [] t195455 = true := by
  dsimp only [t195455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205612_ok,t205613_ok,t205614_ok]
  decide +kernel
def t195454 : CertTree := (.branch false t205610 [(2,t205611)])
theorem t195454_ok : checkTreeNode 12 85 14 [1,4,0,6,10,8,3,12,13,7,2] [] [] t195454 = true := by
  dsimp only [t195454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205610_ok,t205611_ok]
  decide +kernel
def t195453 : CertTree := (.conflictDup 1 4 5 8)
theorem t195453_ok : checkTreeNode 12 85 14 [1,4,13,6,10,8,3,12,0,7,2] [] [] t195453 = true := by
  decide +kernel
def t195452 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195452_ok : checkTreeNode 12 85 14 [1,4,0,6,10,8,3,12,0,7,2] [13] [] t195452 = true := by
  decide +kernel
def t174758 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(2,p 0x1218c6)] [])
theorem t174758_ok : checkTreeNode 12 85 13 [1,4,0,0,6,7,3,12,8,9,2] [] [] t174758 = true := by
  decide +kernel
def t174757 : CertTree := (.advance 4 6 t195482)
theorem t174757_ok : checkTreeNode 12 85 13 [1,4,0,12,6,7,3,0,8,9,2] [] [] t174757 = true := by
  dsimp only [t174757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195482_ok]
  decide +kernel
def t174756 : CertTree := (.conflictDup 0 3 8 10)
theorem t174756_ok : checkTreeNode 12 85 13 [1,4,12,0,6,7,3,0,8,9,2] [] [] t174756 = true := by
  decide +kernel
def t174755 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t174755_ok : checkTreeNode 12 85 13 [1,4,0,0,6,7,3,0,8,9,2] [12] [] t174755 = true := by
  decide +kernel
def t174754 : CertTree := (.conflictDup 3 7 7 10)
theorem t174754_ok : checkTreeNode 12 85 13 [1,4,0,7,6,12,3,11,9,8,2] [] [] t174754 = true := by
  decide +kernel
def t174753 : CertTree := (.conflictDup 2 4 8 11)
theorem t174753_ok : checkTreeNode 12 85 13 [1,4,12,7,6,0,3,11,9,8,2] [] [] t174753 = true := by
  decide +kernel
def t174752 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174752_ok : checkTreeNode 12 85 13 [1,4,0,7,6,0,3,11,9,8,2] [12] [] t174752 = true := by
  decide +kernel
def t174751 : CertTree := (.advance 3 5 t195481)
theorem t174751_ok : checkTreeNode 12 85 13 [1,4,0,7,6,0,3,9,11,8,2] [] [] t174751 = true := by
  dsimp only [t174751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195481_ok]
  decide +kernel
def t174750 : CertTree := (.advance 3 5 t195480)
theorem t174750_ok : checkTreeNode 12 85 13 [1,4,0,7,6,11,3,9,0,8,2] [] [] t174750 = true := by
  dsimp only [t174750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195480_ok]
  decide +kernel
def t174749 : CertTree := (.advance 3 5 t195479)
theorem t174749_ok : checkTreeNode 12 85 13 [1,4,0,7,6,9,3,0,11,8,2] [] [] t174749 = true := by
  dsimp only [t174749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195479_ok]
  decide +kernel
def t174748 : CertTree := (.advance 3 5 t195478)
theorem t174748_ok : checkTreeNode 12 85 13 [1,4,0,7,6,9,3,11,0,8,2] [] [] t174748 = true := by
  dsimp only [t174748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195478_ok]
  decide +kernel
def t174747 : CertTree := (.branch false t195474 [(3,t195475),(5,t195476),(7,t195477)])
theorem t174747_ok : checkTreeNode 12 85 13 [1,4,7,0,6,0,3,0,9,8,2] [] [] t174747 = true := by
  dsimp only [t174747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195474_ok,t195475_ok,t195476_ok,t195477_ok]
  decide +kernel
def t174746 : CertTree := (.conflictDup 5 7 8 10)
theorem t174746_ok : checkTreeNode 12 85 13 [1,4,0,6,10,12,3,11,8,7,2] [] [] t174746 = true := by
  decide +kernel
def t174745 : CertTree := (.conflictDup 0 3 8 11)
theorem t174745_ok : checkTreeNode 12 85 13 [1,4,12,6,10,0,3,11,8,7,2] [] [] t174745 = true := by
  decide +kernel
def t174744 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174744_ok : checkTreeNode 12 85 13 [1,4,0,6,10,0,3,11,8,7,2] [12] [] t174744 = true := by
  decide +kernel
def t174743 : CertTree := (.conflictDup 6 8 8 10)
theorem t174743_ok : checkTreeNode 12 85 13 [1,4,0,6,10,11,3,12,8,7,2] [] [] t174743 = true := by
  decide +kernel
def t174742 : CertTree := (.conflictDup 0 3 8 11)
theorem t174742_ok : checkTreeNode 12 85 13 [1,4,12,6,10,11,3,0,8,7,2] [] [] t174742 = true := by
  decide +kernel
def t174741 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t174741_ok : checkTreeNode 12 85 13 [1,4,0,6,10,11,3,0,8,7,2] [12] [] t174741 = true := by
  decide +kernel
def t174740 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174740_ok : checkTreeNode 12 85 13 [1,4,0,6,0,12,3,8,10,7,2] [] [] t174740 = true := by
  decide +kernel
def t174739 : CertTree := (.conflictDup 3 5 7 9)
theorem t174739_ok : checkTreeNode 12 85 13 [1,4,0,6,12,0,3,8,10,7,2] [] [] t174739 = true := by
  decide +kernel
def t174738 : CertTree := (.conflictDup 0 3 8 10)
theorem t174738_ok : checkTreeNode 12 85 13 [1,4,12,6,0,0,3,8,10,7,2] [] [] t174738 = true := by
  decide +kernel
def t174737 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t174737_ok : checkTreeNode 12 85 13 [1,4,0,6,0,0,3,8,10,7,2] [12] [] t174737 = true := by
  decide +kernel
def t174736 : CertTree := (.conflictDup 5 8 8 11)
theorem t174736_ok : checkTreeNode 12 85 13 [1,4,0,6,0,10,3,8,12,7,2] [] [] t174736 = true := by
  decide +kernel
def t174735 : CertTree := (.advance 5 7 t195473)
theorem t174735_ok : checkTreeNode 12 85 13 [1,4,0,6,12,10,3,8,0,7,2] [] [] t174735 = true := by
  dsimp only [t174735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195473_ok]
  decide +kernel
def t174734 : CertTree := (.advance 5 7 t195472)
theorem t174734_ok : checkTreeNode 12 85 13 [1,4,12,6,0,10,3,8,0,7,2] [] [] t174734 = true := by
  dsimp only [t174734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195472_ok]
  decide +kernel
def t174733 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174733_ok : checkTreeNode 12 85 13 [1,4,0,6,0,10,3,8,0,7,2] [12] [] t174733 = true := by
  decide +kernel
def t174732 : CertTree := (.branch false t195469 [(2,t195470),(5,t195471)])
theorem t174732_ok : checkTreeNode 12 85 13 [1,4,0,6,10,0,3,8,12,7,2] [] [] t174732 = true := by
  dsimp only [t174732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195469_ok,t195470_ok,t195471_ok]
  decide +kernel
def t174731 : CertTree := (.branch false t195466 [(2,t195467),(8,t195468)])
theorem t174731_ok : checkTreeNode 12 85 13 [1,4,0,6,10,12,3,8,0,7,2] [] [] t174731 = true := by
  dsimp only [t174731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195466_ok,t195467_ok,t195468_ok]
  decide +kernel
def t174730 : CertTree := (.conflictDup 1 3 3 5)
theorem t174730_ok : checkTreeNode 12 85 13 [1,4,12,6,10,0,3,8,0,7,2] [] [] t174730 = true := by
  decide +kernel
def t174729 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t174729_ok : checkTreeNode 12 85 13 [1,4,0,6,10,0,3,8,0,7,2] [12] [] t174729 = true := by
  decide +kernel
def t174728 : CertTree := (.conflictDup 0 4 8 11)
theorem t174728_ok : checkTreeNode 12 85 13 [1,4,10,6,0,0,3,8,12,7,2] [] [] t174728 = true := by
  decide +kernel
def t174727 : CertTree := (.conflictDup 0 3 5 7)
theorem t174727_ok : checkTreeNode 12 85 13 [1,4,10,6,0,12,3,8,0,7,2] [] [] t174727 = true := by
  decide +kernel
def t174726 : CertTree := (.branch false t195463 [(5,t195464),(8,t195465)])
theorem t174726_ok : checkTreeNode 12 85 13 [1,4,10,6,12,0,3,8,0,7,2] [] [] t174726 = true := by
  dsimp only [t174726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195463_ok,t195464_ok,t195465_ok]
  decide +kernel
def t174725 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t174725_ok : checkTreeNode 12 85 13 [1,4,10,6,0,0,3,8,0,7,2] [12] [] t174725 = true := by
  decide +kernel
def t174724 : CertTree := (.branch false t195460 [(2,t195461),(4,t195462)])
theorem t174724_ok : checkTreeNode 12 85 13 [1,4,0,6,0,8,3,12,10,7,2] [] [] t174724 = true := by
  dsimp only [t174724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195460_ok,t195461_ok,t195462_ok]
  decide +kernel
def t174723 : CertTree := (.branch false t195457 [(2,t195458),(7,t195459)])
theorem t174723_ok : checkTreeNode 12 85 13 [1,4,0,6,12,8,3,0,10,7,2] [] [] t174723 = true := by
  dsimp only [t174723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195457_ok,t195458_ok,t195459_ok]
  decide +kernel
def t174722 : CertTree := (.conflictDup 0 3 8 10)
theorem t174722_ok : checkTreeNode 12 85 13 [1,4,12,6,0,8,3,0,10,7,2] [] [] t174722 = true := by
  decide +kernel
def t174721 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174721_ok : checkTreeNode 12 85 13 [1,4,0,6,0,8,3,0,10,7,2] [12] [] t174721 = true := by
  decide +kernel
def t174720 : CertTree := (.conflictDup 5 8 8 11)
theorem t174720_ok : checkTreeNode 12 85 13 [1,4,0,6,0,8,3,10,12,7,2] [] [] t174720 = true := by
  decide +kernel
def t174719 : CertTree := (.advance 6 8 t195456)
theorem t174719_ok : checkTreeNode 12 85 13 [1,4,0,6,12,8,3,10,0,7,2] [] [] t174719 = true := by
  dsimp only [t174719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195456_ok]
  decide +kernel
def t174718 : CertTree := (.advance 6 8 t195455)
theorem t174718_ok : checkTreeNode 12 85 13 [1,4,12,6,0,8,3,10,0,7,2] [] [] t174718 = true := by
  dsimp only [t174718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195455_ok]
  decide +kernel
def t174717 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174717_ok : checkTreeNode 12 85 13 [1,4,0,6,0,8,3,10,0,7,2] [12] [] t174717 = true := by
  decide +kernel
def t174716 : CertTree := (.conflictDup 4 7 8 11)
theorem t174716_ok : checkTreeNode 12 85 13 [1,4,0,6,10,8,3,0,12,7,2] [] [] t174716 = true := by
  decide +kernel
def t174715 : CertTree := (.branch false t195452 [(2,t195453),(8,t195454)])
theorem t174715_ok : checkTreeNode 12 85 13 [1,4,0,6,10,8,3,12,0,7,2] [] [] t174715 = true := by
  dsimp only [t174715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195452_ok,t195453_ok,t195454_ok]
  decide +kernel
def t174714 : CertTree := (.conflictDup 2 4 4 6)
theorem t174714_ok : checkTreeNode 12 85 13 [1,4,12,6,10,8,3,0,0,7,2] [] [] t174714 = true := by
  decide +kernel
def t174713 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174713_ok : checkTreeNode 12 85 13 [1,4,0,6,10,8,3,0,0,7,2] [12] [] t174713 = true := by
  decide +kernel
def t174712 : CertTree := (.conflictDup 0 4 8 11)
theorem t174712_ok : checkTreeNode 12 85 13 [1,4,10,6,0,8,3,0,12,7,2] [] [] t174712 = true := by
  decide +kernel
def t174711 : CertTree := (.conflictDup 0 3 6 8)
theorem t174711_ok : checkTreeNode 12 85 13 [1,4,10,6,0,8,3,12,0,7,2] [] [] t174711 = true := by
  decide +kernel
def t174710 : CertTree := (.conflictDup 1 4 4 6)
theorem t174710_ok : checkTreeNode 12 85 13 [1,4,10,6,12,8,3,0,0,7,2] [] [] t174710 = true := by
  decide +kernel
def t174709 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t174709_ok : checkTreeNode 12 85 13 [1,4,10,6,0,8,3,0,0,7,2] [12] [] t174709 = true := by
  decide +kernel
def t174708 : CertTree := (.conflictDup 4 6 8 11)
theorem t174708_ok : checkTreeNode 12 85 13 [1,4,0,6,8,12,3,10,11,7,2] [] [] t174708 = true := by
  decide +kernel
def t174707 : CertTree := (.conflictDup 2 4 8 10)
theorem t174707_ok : checkTreeNode 12 85 13 [1,4,12,6,8,0,3,10,11,7,2] [] [] t174707 = true := by
  decide +kernel
def t174706 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174706_ok : checkTreeNode 12 85 13 [1,4,0,6,8,0,3,10,11,7,2] [12] [] t174706 = true := by
  decide +kernel
def t174705 : CertTree := (.conflictDup 1 4 8 11)
theorem t174705_ok : checkTreeNode 12 85 13 [1,4,11,6,8,0,3,10,12,7,2] [] [] t174705 = true := by
  decide +kernel
def t174704 : CertTree := (.conflictDup 2 5 5 8)
theorem t174704_ok : checkTreeNode 12 85 13 [1,4,11,6,8,12,3,10,0,7,2] [] [] t174704 = true := by
  decide +kernel
def t174703 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t174703_ok : checkTreeNode 12 85 13 [1,4,11,6,8,0,3,10,0,7,2] [12] [] t174703 = true := by
  decide +kernel
def t141003 : CertTree := (.branch false t174755 [(2,t174756),(3,t174757),(7,t174758)])
theorem t141003_ok : checkTreeNode 12 85 12 [1,4,0,0,6,7,3,0,8,9,2] [] [] t141003 = true := by
  dsimp only [t141003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174755_ok,t174756_ok,t174757_ok,t174758_ok]
  decide +kernel
def t141002 : CertTree := (.branch false t174752 [(2,t174753),(5,t174754)])
theorem t141002_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,3,11,9,8,2] [] [] t141002 = true := by
  dsimp only [t141002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174752_ok,t174753_ok,t174754_ok]
  decide +kernel
def t141001 : CertTree := (.conflictDup 4 6 8 10)
theorem t141001_ok : checkTreeNode 12 85 12 [1,4,0,7,6,11,3,0,9,8,2] [] [] t141001 = true := by
  decide +kernel
def t141000 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t141000_ok : checkTreeNode 12 85 12 [1,4,11,7,6,0,3,0,9,8,2] [] [] t141000 = true := by
  decide +kernel
def t140999 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t140999_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,3,0,9,8,2] [11] [] t140999 = true := by
  decide +kernel
def t140998 : CertTree := (.advance 6 8 t174751)
theorem t140998_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,3,9,11,8,2] [] [] t140998 = true := by
  dsimp only [t140998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174751_ok]
  decide +kernel
def t140997 : CertTree := (.advance 6 8 t174750)
theorem t140997_ok : checkTreeNode 12 85 12 [1,4,0,7,6,11,3,9,0,8,2] [] [] t140997 = true := by
  dsimp only [t140997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174750_ok]
  decide +kernel
def t140996 : CertTree := (.dual 10000 [(833,p 0x5cb4a05a4e4483143988),(417,p 0x5ca4a04a4e4483143988)] [])
theorem t140996_ok : checkTreeNode 12 85 12 [1,4,11,7,6,0,3,9,0,8,2] [] [] t140996 = true := by
  decide +kernel
def t140995 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t140995_ok : checkTreeNode 12 85 12 [1,4,0,7,6,0,3,9,0,8,2] [11] [] t140995 = true := by
  decide +kernel
def t140994 : CertTree := (.advance 5 7 t174749)
theorem t140994_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,3,0,11,8,2] [] [] t140994 = true := by
  dsimp only [t140994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174749_ok]
  decide +kernel
def t140993 : CertTree := (.advance 5 7 t174748)
theorem t140993_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,3,11,0,8,2] [] [] t140993 = true := by
  dsimp only [t140993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174748_ok]
  decide +kernel
def t140992 : CertTree := (.conflictDup 2 4 4 7)
theorem t140992_ok : checkTreeNode 12 85 12 [1,4,11,7,6,9,3,0,0,8,2] [] [] t140992 = true := by
  decide +kernel
def t140991 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t140991_ok : checkTreeNode 12 85 12 [1,4,0,7,6,9,3,0,0,8,2] [11] [] t140991 = true := by
  decide +kernel
def t140990 : CertTree := (.advance 0 3 t174747)
theorem t140990_ok : checkTreeNode 12 85 12 [1,4,7,0,6,0,3,0,9,8,2] [] [] t140990 = true := by
  dsimp only [t140990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174747_ok]
  decide +kernel
def t140989 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t140989_ok : checkTreeNode 12 85 12 [1,4,0,6,0,11,3,10,8,7,2] [] [] t140989 = true := by
  decide +kernel
def t140988 : CertTree := (.conflictDup 3 5 8 11)
theorem t140988_ok : checkTreeNode 12 85 12 [1,4,0,6,11,0,3,10,8,7,2] [] [] t140988 = true := by
  decide +kernel
def t140987 : CertTree := (.conflictDup 2 4 8 11)
theorem t140987_ok : checkTreeNode 12 85 12 [1,4,11,6,0,0,3,10,8,7,2] [] [] t140987 = true := by
  decide +kernel
def t140986 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t140986_ok : checkTreeNode 12 85 12 [1,4,0,6,0,0,3,10,8,7,2] [11] [] t140986 = true := by
  decide +kernel
def t140985 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t140985_ok : checkTreeNode 12 85 12 [1,4,0,6,0,10,3,11,8,7,2] [] [] t140985 = true := by
  decide +kernel
def t140984 : CertTree := (.conflictDup 3 5 8 11)
theorem t140984_ok : checkTreeNode 12 85 12 [1,4,0,6,11,10,3,0,8,7,2] [] [] t140984 = true := by
  decide +kernel
def t140983 : CertTree := (.conflictDup 2 4 8 11)
theorem t140983_ok : checkTreeNode 12 85 12 [1,4,11,6,0,10,3,0,8,7,2] [] [] t140983 = true := by
  decide +kernel
def t140982 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140982_ok : checkTreeNode 12 85 12 [1,4,0,6,0,10,3,0,8,7,2] [11] [] t140982 = true := by
  decide +kernel
def t140981 : CertTree := (.branch false t174744 [(2,t174745),(5,t174746)])
theorem t140981_ok : checkTreeNode 12 85 12 [1,4,0,6,10,0,3,11,8,7,2] [] [] t140981 = true := by
  dsimp only [t140981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174744_ok,t174745_ok,t174746_ok]
  decide +kernel
def t140980 : CertTree := (.branch false t174741 [(2,t174742),(7,t174743)])
theorem t140980_ok : checkTreeNode 12 85 12 [1,4,0,6,10,11,3,0,8,7,2] [] [] t140980 = true := by
  dsimp only [t140980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174741_ok,t174742_ok,t174743_ok]
  decide +kernel
def t140979 : CertTree := (.conflictDup 2 4 8 11)
theorem t140979_ok : checkTreeNode 12 85 12 [1,4,11,6,10,0,3,0,8,7,2] [] [] t140979 = true := by
  decide +kernel
def t140978 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t140978_ok : checkTreeNode 12 85 12 [1,4,0,6,10,0,3,0,8,7,2] [11] [] t140978 = true := by
  decide +kernel
def t140977 : CertTree := (.branch false t174737 [(2,t174738),(4,t174739),(5,t174740)])
theorem t140977_ok : checkTreeNode 12 85 12 [1,4,0,6,0,0,3,8,10,7,2] [] [] t140977 = true := by
  dsimp only [t140977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174737_ok,t174738_ok,t174739_ok,t174740_ok]
  decide +kernel
def t140976 : CertTree := (.branch false t174733 [(2,t174734),(4,t174735),(8,t174736)])
theorem t140976_ok : checkTreeNode 12 85 12 [1,4,0,6,0,10,3,8,0,7,2] [] [] t140976 = true := by
  dsimp only [t140976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174733_ok,t174734_ok,t174735_ok,t174736_ok]
  decide +kernel
def t140975 : CertTree := (.branch false t174729 [(2,t174730),(5,t174731),(8,t174732)])
theorem t140975_ok : checkTreeNode 12 85 12 [1,4,0,6,10,0,3,8,0,7,2] [] [] t140975 = true := by
  dsimp only [t140975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174729_ok,t174730_ok,t174731_ok,t174732_ok]
  decide +kernel
def t140974 : CertTree := (.branch false t174725 [(4,t174726),(5,t174727),(8,t174728)])
theorem t140974_ok : checkTreeNode 12 85 12 [1,4,10,6,0,0,3,8,0,7,2] [] [] t140974 = true := by
  dsimp only [t140974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174725_ok,t174726_ok,t174727_ok,t174728_ok]
  decide +kernel
def t140973 : CertTree := (.branch false t174721 [(2,t174722),(4,t174723),(7,t174724)])
theorem t140973_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,3,0,10,7,2] [] [] t140973 = true := by
  dsimp only [t140973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174721_ok,t174722_ok,t174723_ok,t174724_ok]
  decide +kernel
def t140972 : CertTree := (.branch false t174717 [(2,t174718),(4,t174719),(8,t174720)])
theorem t140972_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,3,10,0,7,2] [] [] t140972 = true := by
  dsimp only [t140972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174717_ok,t174718_ok,t174719_ok,t174720_ok]
  decide +kernel
def t140971 : CertTree := (.branch false t174713 [(2,t174714),(7,t174715),(8,t174716)])
theorem t140971_ok : checkTreeNode 12 85 12 [1,4,0,6,10,8,3,0,0,7,2] [] [] t140971 = true := by
  dsimp only [t140971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174713_ok,t174714_ok,t174715_ok,t174716_ok]
  decide +kernel
def t140970 : CertTree := (.branch false t174709 [(4,t174710),(7,t174711),(8,t174712)])
theorem t140970_ok : checkTreeNode 12 85 12 [1,4,10,6,0,8,3,0,0,7,2] [] [] t140970 = true := by
  dsimp only [t140970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174709_ok,t174710_ok,t174711_ok,t174712_ok]
  decide +kernel
def t140969 : CertTree := (.conflictDup 3 5 6 8)
theorem t140969_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,3,11,10,7,2] [] [] t140969 = true := by
  decide +kernel
def t140968 : CertTree := (.conflictDup 4 6 8 11)
theorem t140968_ok : checkTreeNode 12 85 12 [1,4,0,6,8,11,3,0,10,7,2] [] [] t140968 = true := by
  decide +kernel
def t140967 : CertTree := (.conflictDup 2 4 8 10)
theorem t140967_ok : checkTreeNode 12 85 12 [1,4,11,6,8,0,3,0,10,7,2] [] [] t140967 = true := by
  decide +kernel
def t140966 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t140966_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,3,0,10,7,2] [11] [] t140966 = true := by
  decide +kernel
def t140965 : CertTree := (.branch false t174706 [(2,t174707),(5,t174708)])
theorem t140965_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,3,10,11,7,2] [] [] t140965 = true := by
  dsimp only [t140965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174706_ok,t174707_ok,t174708_ok]
  decide +kernel
def t140964 : CertTree := (.conflictDup 3 5 5 7)
theorem t140964_ok : checkTreeNode 12 85 12 [1,4,0,6,8,11,3,10,0,7,2] [] [] t140964 = true := by
  decide +kernel
def t140963 : CertTree := (.branch false t174703 [(5,t174704),(8,t174705)])
theorem t140963_ok : checkTreeNode 12 85 12 [1,4,11,6,8,0,3,10,0,7,2] [] [] t140963 = true := by
  dsimp only [t140963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174703_ok,t174704_ok,t174705_ok]
  decide +kernel
def t140962 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t140962_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,3,10,0,7,2] [11] [] t140962 = true := by
  decide +kernel
def t140961 : CertTree := (.conflictDup 4 6 8 10)
theorem t140961_ok : checkTreeNode 12 85 12 [1,4,0,6,8,10,3,0,11,7,2] [] [] t140961 = true := by
  decide +kernel
def t140960 : CertTree := (.conflictDup 3 5 6 8)
theorem t140960_ok : checkTreeNode 12 85 12 [1,4,0,6,8,10,3,11,0,7,2] [] [] t140960 = true := by
  decide +kernel
def t140959 : CertTree := (.conflictDup 1 4 4 7)
theorem t140959_ok : checkTreeNode 12 85 12 [1,4,11,6,8,10,3,0,0,7,2] [] [] t140959 = true := by
  decide +kernel
def t140958 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t140958_ok : checkTreeNode 12 85 12 [1,4,0,6,8,10,3,0,0,7,2] [11] [] t140958 = true := by
  decide +kernel
def t140957 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t140957_ok : checkTreeNode 12 85 12 [1,4,0,6,0,9,3,11,7,8,2] [] [] t140957 = true := by
  decide +kernel
def t140956 : CertTree := (.conflictDup 3 5 8 11)
theorem t140956_ok : checkTreeNode 12 85 12 [1,4,0,6,11,9,3,0,7,8,2] [] [] t140956 = true := by
  decide +kernel
def t140955 : CertTree := (.conflictDup 2 4 8 11)
theorem t140955_ok : checkTreeNode 12 85 12 [1,4,11,6,0,9,3,0,7,8,2] [] [] t140955 = true := by
  decide +kernel
def t140954 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140954_ok : checkTreeNode 12 85 12 [1,4,0,6,0,9,3,0,7,8,2] [11] [] t140954 = true := by
  decide +kernel
def t102086 : CertTree := (.advance 9 11 t141003)
theorem t102086_ok : checkTreeNode 12 85 11 [1,4,0,0,6,7,3,0,8,9,2] [] [] t102086 = true := by
  dsimp only [t102086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141003_ok]
  decide +kernel
def t102085 : CertTree := (.branch false t140999 [(2,t141000),(5,t141001),(7,t141002)])
theorem t102085_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,3,0,9,8,2] [] [] t102085 = true := by
  dsimp only [t102085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140999_ok,t141000_ok,t141001_ok,t141002_ok]
  decide +kernel
def t102084 : CertTree := (.branch false t140995 [(2,t140996),(5,t140997),(8,t140998)])
theorem t102084_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,3,9,0,8,2] [] [] t102084 = true := by
  dsimp only [t102084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140995_ok,t140996_ok,t140997_ok,t140998_ok]
  decide +kernel
def t102083 : CertTree := (.branch false t140991 [(2,t140992),(7,t140993),(8,t140994)])
theorem t102083_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,3,0,0,8,2] [] [] t102083 = true := by
  dsimp only [t102083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140991_ok,t140992_ok,t140993_ok,t140994_ok]
  decide +kernel
def t102082 : CertTree := (.conflictDup 3 5 6 8)
theorem t102082_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,3,10,8,9,2] [] [] t102082 = true := by
  decide +kernel
def t102081 : CertTree := (.conflictDup 4 7 8 11)
theorem t102081_ok : checkTreeNode 12 85 11 [1,4,0,7,6,10,3,0,8,9,2] [] [] t102081 = true := by
  decide +kernel
def t102080 : CertTree := (.conflictDup 2 4 8 10)
theorem t102080_ok : checkTreeNode 12 85 11 [1,4,10,7,6,0,3,0,8,9,2] [] [] t102080 = true := by
  decide +kernel
def t102079 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102079_ok : checkTreeNode 12 85 11 [1,4,0,7,6,0,3,0,8,9,2] [10] [] t102079 = true := by
  decide +kernel
def t102078 : CertTree := (.conflictDup 5 7 9 11)
theorem t102078_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,3,0,8,10,2] [] [] t102078 = true := by
  decide +kernel
def t102077 : CertTree := (.conflictDup 4 7 7 9)
theorem t102077_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,3,10,8,0,2] [] [] t102077 = true := by
  decide +kernel
def t102076 : CertTree := (.conflictDup 0 3 4 6)
theorem t102076_ok : checkTreeNode 12 85 11 [1,4,10,7,6,9,3,0,8,0,2] [] [] t102076 = true := by
  decide +kernel
def t102075 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102075_ok : checkTreeNode 12 85 11 [1,4,0,7,6,9,3,0,8,0,2] [10] [] t102075 = true := by
  decide +kernel
def t102074 : CertTree := (.conflictDup 3 6 8 11)
theorem t102074_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,3,0,9,10,2] [] [] t102074 = true := by
  decide +kernel
def t102073 : CertTree := (.conflictDup 3 5 6 8)
theorem t102073_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,3,10,9,0,2] [] [] t102073 = true := by
  decide +kernel
def t102072 : CertTree := (.conflictDup 2 4 4 7)
theorem t102072_ok : checkTreeNode 12 85 11 [1,4,10,7,6,8,3,0,9,0,2] [] [] t102072 = true := by
  decide +kernel
def t102071 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102071_ok : checkTreeNode 12 85 11 [1,4,0,7,6,8,3,0,9,0,2] [10] [] t102071 = true := by
  decide +kernel
def t102070 : CertTree := (.advance 1 3 t140990)
theorem t102070_ok : checkTreeNode 12 85 11 [1,4,7,0,6,0,3,0,9,8,2] [] [] t102070 = true := by
  dsimp only [t102070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140990_ok]
  decide +kernel
def t102069 : CertTree := (.branch false t140986 [(2,t140987),(4,t140988),(5,t140989)])
theorem t102069_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,3,10,8,7,2] [] [] t102069 = true := by
  dsimp only [t102069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140986_ok,t140987_ok,t140988_ok,t140989_ok]
  decide +kernel
def t102068 : CertTree := (.branch false t140982 [(2,t140983),(4,t140984),(7,t140985)])
theorem t102068_ok : checkTreeNode 12 85 11 [1,4,0,6,0,10,3,0,8,7,2] [] [] t102068 = true := by
  dsimp only [t102068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140982_ok,t140983_ok,t140984_ok,t140985_ok]
  decide +kernel
def t102067 : CertTree := (.branch false t140978 [(2,t140979),(5,t140980),(7,t140981)])
theorem t102067_ok : checkTreeNode 12 85 11 [1,4,0,6,10,0,3,0,8,7,2] [] [] t102067 = true := by
  dsimp only [t102067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140978_ok,t140979_ok,t140980_ok,t140981_ok]
  decide +kernel
def t102066 : CertTree := (.conflictDup 0 3 8 10)
theorem t102066_ok : checkTreeNode 12 85 11 [1,4,10,6,0,0,3,0,8,7,2] [] [] t102066 = true := by
  decide +kernel
def t102065 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t102065_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,3,0,8,7,2] [10] [] t102065 = true := by
  decide +kernel
def t102064 : CertTree := (.advance 6 8 t140977)
theorem t102064_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,3,8,10,7,2] [] [] t102064 = true := by
  dsimp only [t102064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140977_ok]
  decide +kernel
def t102063 : CertTree := (.advance 6 8 t140976)
theorem t102063_ok : checkTreeNode 12 85 11 [1,4,0,6,0,10,3,8,0,7,2] [] [] t102063 = true := by
  dsimp only [t102063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140976_ok]
  decide +kernel
def t102062 : CertTree := (.advance 6 8 t140975)
theorem t102062_ok : checkTreeNode 12 85 11 [1,4,0,6,10,0,3,8,0,7,2] [] [] t102062 = true := by
  dsimp only [t102062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140975_ok]
  decide +kernel
def t102061 : CertTree := (.advance 6 8 t140974)
theorem t102061_ok : checkTreeNode 12 85 11 [1,4,10,6,0,0,3,8,0,7,2] [] [] t102061 = true := by
  dsimp only [t102061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140974_ok]
  decide +kernel
def t102060 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t102060_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,3,8,0,7,2] [10] [] t102060 = true := by
  decide +kernel
def t102059 : CertTree := (.advance 5 7 t140973)
theorem t102059_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,3,0,10,7,2] [] [] t102059 = true := by
  dsimp only [t102059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140973_ok]
  decide +kernel
def t102058 : CertTree := (.advance 5 7 t140972)
theorem t102058_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,3,10,0,7,2] [] [] t102058 = true := by
  dsimp only [t102058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140972_ok]
  decide +kernel
def t102057 : CertTree := (.advance 5 7 t140971)
theorem t102057_ok : checkTreeNode 12 85 11 [1,4,0,6,10,8,3,0,0,7,2] [] [] t102057 = true := by
  dsimp only [t102057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140971_ok]
  decide +kernel
def t102056 : CertTree := (.advance 5 7 t140970)
theorem t102056_ok : checkTreeNode 12 85 11 [1,4,10,6,0,8,3,0,0,7,2] [] [] t102056 = true := by
  dsimp only [t102056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140970_ok]
  decide +kernel
def t102055 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t102055_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,3,0,0,7,2] [10] [] t102055 = true := by
  decide +kernel
def t102054 : CertTree := (.branch false t140966 [(2,t140967),(5,t140968),(7,t140969)])
theorem t102054_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,3,0,10,7,2] [] [] t102054 = true := by
  dsimp only [t102054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140966_ok,t140967_ok,t140968_ok,t140969_ok]
  decide +kernel
def t102053 : CertTree := (.branch false t140962 [(2,t140963),(5,t140964),(8,t140965)])
theorem t102053_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,3,10,0,7,2] [] [] t102053 = true := by
  dsimp only [t102053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140962_ok,t140963_ok,t140964_ok,t140965_ok]
  decide +kernel
def t102052 : CertTree := (.branch false t140958 [(2,t140959),(7,t140960),(8,t140961)])
theorem t102052_ok : checkTreeNode 12 85 11 [1,4,0,6,8,10,3,0,0,7,2] [] [] t102052 = true := by
  dsimp only [t102052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140958_ok,t140959_ok,t140960_ok,t140961_ok]
  decide +kernel
def t102051 : CertTree := (.conflictDup 1 3 3 5)
theorem t102051_ok : checkTreeNode 12 85 11 [1,4,10,6,8,0,3,0,0,7,2] [] [] t102051 = true := by
  decide +kernel
def t102050 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102050_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,3,0,0,7,2] [10] [] t102050 = true := by
  decide +kernel
def t102049 : CertTree := (.branch false t140954 [(2,t140955),(4,t140956),(7,t140957)])
theorem t102049_ok : checkTreeNode 12 85 11 [1,4,0,6,0,9,3,0,7,8,2] [] [] t102049 = true := by
  dsimp only [t102049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140954_ok,t140955_ok,t140956_ok,t140957_ok]
  decide +kernel
def t102048 : CertTree := (.conflictDup 4 6 8 10)
theorem t102048_ok : checkTreeNode 12 85 11 [1,4,0,6,9,8,3,0,7,10,2] [] [] t102048 = true := by
  decide +kernel
def t102047 : CertTree := (.conflictDup 4 6 7 9)
theorem t102047_ok : checkTreeNode 12 85 11 [1,4,0,6,9,8,3,10,7,0,2] [] [] t102047 = true := by
  decide +kernel
def t102046 : CertTree := (.conflictDup 1 4 4 7)
theorem t102046_ok : checkTreeNode 12 85 11 [1,4,10,6,9,8,3,0,7,0,2] [] [] t102046 = true := by
  decide +kernel
def t102045 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102045_ok : checkTreeNode 12 85 11 [1,4,0,6,9,8,3,0,7,0,2] [10] [] t102045 = true := by
  decide +kernel
def t102044 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t102044_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,3,10,7,9,2] [] [] t102044 = true := by
  decide +kernel
def t102043 : CertTree := (.conflictDup 4 6 8 11)
theorem t102043_ok : checkTreeNode 12 85 11 [1,4,0,6,8,10,3,0,7,9,2] [] [] t102043 = true := by
  decide +kernel
def t102042 : CertTree := (.conflictDup 2 4 8 10)
theorem t102042_ok : checkTreeNode 12 85 11 [1,4,10,6,8,0,3,0,7,9,2] [] [] t102042 = true := by
  decide +kernel
def t102041 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102041_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,3,0,7,9,2] [10] [] t102041 = true := by
  decide +kernel
def t102040 : CertTree := (.conflictDup 5 7 9 11)
theorem t102040_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,3,0,7,10,2] [] [] t102040 = true := by
  decide +kernel
def t102039 : CertTree := (.conflictDup 4 6 7 9)
theorem t102039_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,3,10,7,0,2] [] [] t102039 = true := by
  decide +kernel
def t102038 : CertTree := (.conflictDup 1 4 4 7)
theorem t102038_ok : checkTreeNode 12 85 11 [1,4,10,6,8,9,3,0,7,0,2] [] [] t102038 = true := by
  decide +kernel
def t102037 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102037_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,3,0,7,0,2] [10] [] t102037 = true := by
  decide +kernel
def t64109 : CertTree := (.advance 5 7 t102086)
theorem t64109_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,3,0,8,9,2] [] [] t64109 = true := by
  dsimp only [t64109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102086_ok]
  decide +kernel
def t64108 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t64108_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,3,9,8,0,2] [] [] t64108 = true := by
  decide +kernel
def t64107 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2),(3666,p 0x5294)] [])
theorem t64107_ok : checkTreeNode 12 85 10 [1,4,0,9,6,7,3,0,8,0,2] [] [] t64107 = true := by
  decide +kernel
def t64106 : CertTree := (.conflictDup 1 3 4 6)
theorem t64106_ok : checkTreeNode 12 85 10 [1,4,9,0,6,7,3,0,8,0,2] [] [] t64106 = true := by
  decide +kernel
def t64105 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64105_ok : checkTreeNode 12 85 10 [1,4,0,0,6,7,3,0,8,0,2] [9] [] t64105 = true := by
  decide +kernel
def t64104 : CertTree := (.advance 9 11 t102085)
theorem t64104_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,3,0,9,8,2] [] [] t64104 = true := by
  dsimp only [t64104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102085_ok]
  decide +kernel
def t64103 : CertTree := (.advance 9 11 t102084)
theorem t64103_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,3,9,0,8,2] [] [] t64103 = true := by
  dsimp only [t64103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102084_ok]
  decide +kernel
def t64102 : CertTree := (.advance 9 11 t102083)
theorem t64102_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,3,0,0,8,2] [] [] t64102 = true := by
  dsimp only [t64102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102083_ok]
  decide +kernel
def t64101 : CertTree := (.conflictDup 1 3 3 5)
theorem t64101_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,3,0,0,8,2] [] [] t64101 = true := by
  decide +kernel
def t64100 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t64100_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,3,0,0,8,2] [9] [] t64100 = true := by
  decide +kernel
def t64099 : CertTree := (.branch false t102079 [(2,t102080),(5,t102081),(7,t102082)])
theorem t64099_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,3,0,8,9,2] [] [] t64099 = true := by
  dsimp only [t64099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102079_ok,t102080_ok,t102081_ok,t102082_ok]
  decide +kernel
def t64098 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t64098_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,3,9,8,0,2] [] [] t64098 = true := by
  decide +kernel
def t64097 : CertTree := (.branch false t102075 [(2,t102076),(7,t102077),(9,t102078)])
theorem t64097_ok : checkTreeNode 12 85 10 [1,4,0,7,6,9,3,0,8,0,2] [] [] t64097 = true := by
  dsimp only [t64097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102075_ok,t102076_ok,t102077_ok,t102078_ok]
  decide +kernel
def t64096 : CertTree := (.conflictDup 1 3 3 5)
theorem t64096_ok : checkTreeNode 12 85 10 [1,4,9,7,6,0,3,0,8,0,2] [] [] t64096 = true := by
  decide +kernel
def t64095 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64095_ok : checkTreeNode 12 85 10 [1,4,0,7,6,0,3,0,8,0,2] [9] [] t64095 = true := by
  decide +kernel
def t64094 : CertTree := (.conflictDup 5 7 9 11)
theorem t64094_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,3,0,0,9,2] [] [] t64094 = true := by
  decide +kernel
def t64093 : CertTree := (.branch false t102071 [(2,t102072),(7,t102073),(9,t102074)])
theorem t64093_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,3,0,9,0,2] [] [] t64093 = true := by
  dsimp only [t64093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102071_ok,t102072_ok,t102073_ok,t102074_ok]
  decide +kernel
def t64092 : CertTree := (.dual 40 [(2,p 0xbae5a502d271693094944a483c718838c2),(1,p 0xbae4a5024418820c2),(4,p 0x5c94a418c6),(4,p 0x2e4a52)] [])
theorem t64092_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,3,9,0,0,2] [] [] t64092 = true := by
  decide +kernel
def t64091 : CertTree := (.conflictDup 0 3 4 6)
theorem t64091_ok : checkTreeNode 12 85 10 [1,4,9,7,6,8,3,0,0,0,2] [] [] t64091 = true := by
  decide +kernel
def t64090 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t64090_ok : checkTreeNode 12 85 10 [1,4,0,7,6,8,3,0,0,0,2] [9] [] t64090 = true := by
  decide +kernel
def t64089 : CertTree := (.advance 9 11 t102070)
theorem t64089_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,3,0,9,8,2] [] [] t64089 = true := by
  dsimp only [t64089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102070_ok]
  decide +kernel
def t64088 : CertTree := (.conflictDup 0 3 6 8)
theorem t64088_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,3,9,0,8,2] [] [] t64088 = true := by
  decide +kernel
def t64087 : CertTree := (.conflictDup 0 3 5 7)
theorem t64087_ok : checkTreeNode 12 85 10 [1,4,7,0,6,9,3,0,0,8,2] [] [] t64087 = true := by
  decide +kernel
def t64086 : CertTree := (.dual 10001 [(241,p 0x175c941c88e62873103986),(964,p 0xbae4a0e4473143188),(60,p 0xbaa4a0e4473143188),(181,p 0xba6420e4473143188),(120,p 0x5d121071e318a),(121,p 0x1344841c398c)] [])
theorem t64086_ok : checkTreeNode 12 85 10 [1,4,7,9,6,0,3,0,0,8,2] [] [] t64086 = true := by
  decide +kernel
def t64085 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t64085_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,3,0,0,8,2] [9] [] t64085 = true := by
  decide +kernel
def t64084 : CertTree := (.conflictDup 1 3 9 11)
theorem t64084_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,3,0,8,9,2] [] [] t64084 = true := by
  decide +kernel
def t64083 : CertTree := (.conflictDup 0 3 6 8)
theorem t64083_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,3,9,8,0,2] [] [] t64083 = true := by
  decide +kernel
def t64082 : CertTree := (.conflictDup 0 3 5 7)
theorem t64082_ok : checkTreeNode 12 85 10 [1,4,7,0,6,9,3,0,8,0,2] [] [] t64082 = true := by
  decide +kernel
def t64081 : CertTree := (.dual 16 [(2,p 0x172d492e4a0e4473143188),(1,p 0xb96a49121071e318a)] [])
theorem t64081_ok : checkTreeNode 12 85 10 [1,4,7,9,6,0,3,0,8,0,2] [] [] t64081 = true := by
  decide +kernel
def t64080 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64080_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,3,0,8,0,2] [9] [] t64080 = true := by
  decide +kernel
def t64079 : CertTree := (.branch false t102065 [(2,t102066),(4,t102067),(5,t102068),(7,t102069)])
theorem t64079_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,3,0,8,7,2] [] [] t64079 = true := by
  dsimp only [t64079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102065_ok,t102066_ok,t102067_ok,t102068_ok,t102069_ok]
  decide +kernel
def t64078 : CertTree := (.branch false t102060 [(2,t102061),(4,t102062),(5,t102063),(8,t102064)])
theorem t64078_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,3,8,0,7,2] [] [] t64078 = true := by
  dsimp only [t64078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102060_ok,t102061_ok,t102062_ok,t102063_ok,t102064_ok]
  decide +kernel
def t64077 : CertTree := (.branch false t102055 [(2,t102056),(4,t102057),(7,t102058),(8,t102059)])
theorem t64077_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,3,0,0,7,2] [] [] t64077 = true := by
  dsimp only [t64077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102055_ok,t102056_ok,t102057_ok,t102058_ok,t102059_ok]
  decide +kernel
def t64076 : CertTree := (.branch false t102050 [(2,t102051),(5,t102052),(7,t102053),(8,t102054)])
theorem t64076_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,3,0,0,7,2] [] [] t64076 = true := by
  dsimp only [t64076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102050_ok,t102051_ok,t102052_ok,t102053_ok,t102054_ok]
  decide +kernel
def t64075 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2),(476,p 0x294a)] [])
theorem t64075_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,3,9,7,8,2] [] [] t64075 = true := by
  decide +kernel
def t64074 : CertTree := (.advance 9 11 t102049)
theorem t64074_ok : checkTreeNode 12 85 10 [1,4,0,6,0,9,3,0,7,8,2] [] [] t64074 = true := by
  dsimp only [t64074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102049_ok]
  decide +kernel
def t64073 : CertTree := (.conflictDup 3 5 8 10)
theorem t64073_ok : checkTreeNode 12 85 10 [1,4,0,6,9,0,3,0,7,8,2] [] [] t64073 = true := by
  decide +kernel
def t64072 : CertTree := (.conflictDup 2 4 8 10)
theorem t64072_ok : checkTreeNode 12 85 10 [1,4,9,6,0,0,3,0,7,8,2] [] [] t64072 = true := by
  decide +kernel
def t64071 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t64071_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,3,0,7,8,2] [9] [] t64071 = true := by
  decide +kernel
def t64070 : CertTree := (.conflictDup 5 7 9 11)
theorem t64070_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,3,0,7,9,2] [] [] t64070 = true := by
  decide +kernel
def t64069 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64069_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,3,9,7,0,2] [] [] t64069 = true := by
  decide +kernel
def t64068 : CertTree := (.branch false t102045 [(2,t102046),(7,t102047),(9,t102048)])
theorem t64068_ok : checkTreeNode 12 85 10 [1,4,0,6,9,8,3,0,7,0,2] [] [] t64068 = true := by
  dsimp only [t64068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102045_ok,t102046_ok,t102047_ok,t102048_ok]
  decide +kernel
def t64067 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t64067_ok : checkTreeNode 12 85 10 [1,4,9,6,0,8,3,0,7,0,2] [] [] t64067 = true := by
  decide +kernel
def t64066 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64066_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,3,0,7,0,2] [9] [] t64066 = true := by
  decide +kernel
def t64065 : CertTree := (.branch false t102041 [(2,t102042),(5,t102043),(7,t102044)])
theorem t64065_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,3,0,7,9,2] [] [] t64065 = true := by
  dsimp only [t64065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102041_ok,t102042_ok,t102043_ok,t102044_ok]
  decide +kernel
def t64064 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t64064_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,3,9,7,0,2] [] [] t64064 = true := by
  decide +kernel
def t64063 : CertTree := (.branch false t102037 [(2,t102038),(7,t102039),(9,t102040)])
theorem t64063_ok : checkTreeNode 12 85 10 [1,4,0,6,8,9,3,0,7,0,2] [] [] t64063 = true := by
  dsimp only [t64063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102037_ok,t102038_ok,t102039_ok,t102040_ok]
  decide +kernel
def t64062 : CertTree := (.conflictDup 0 3 3 5)
theorem t64062_ok : checkTreeNode 12 85 10 [1,4,9,6,8,0,3,0,7,0,2] [] [] t64062 = true := by
  decide +kernel
def t64061 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64061_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,3,0,7,0,2] [9] [] t64061 = true := by
  decide +kernel
def t34230 : CertTree := (.conflictDup 5 7 9 11)
theorem t34230_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,3,0,0,8,2] [] [] t34230 = true := by
  decide +kernel
def t34229 : CertTree := (.branch false t64105 [(2,t64106),(3,t64107),(7,t64108),(9,t64109)])
theorem t34229_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,3,0,8,0,2] [] [] t34229 = true := by
  dsimp only [t34229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64105_ok,t64106_ok,t64107_ok,t64108_ok,t64109_ok]
  decide +kernel
def t34228 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(1053,p 0x2e992940b1c318818c2)] [])
theorem t34228_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,3,8,0,0,2] [] [] t34228 = true := by
  decide +kernel
def t34227 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t34227_ok : checkTreeNode 12 85 9 [1,4,0,8,6,7,3,0,0,0,2] [] [] t34227 = true := by
  decide +kernel
def t34226 : CertTree := (.conflictDup 0 3 4 6)
theorem t34226_ok : checkTreeNode 12 85 9 [1,4,8,0,6,7,3,0,0,0,2] [] [] t34226 = true := by
  decide +kernel
def t34225 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t34225_ok : checkTreeNode 12 85 9 [1,4,0,0,6,7,3,0,0,0,2] [8] [] t34225 = true := by
  decide +kernel
def t34224 : CertTree := (.branch false t64100 [(2,t64101),(5,t64102),(7,t64103),(8,t64104)])
theorem t34224_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,3,0,0,8,2] [] [] t34224 = true := by
  dsimp only [t34224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64100_ok,t64101_ok,t64102_ok,t64103_ok,t64104_ok]
  decide +kernel
def t34223 : CertTree := (.branch false t64095 [(2,t64096),(5,t64097),(7,t64098),(9,t64099)])
theorem t34223_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,3,0,8,0,2] [] [] t34223 = true := by
  dsimp only [t34223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64095_ok,t64096_ok,t64097_ok,t64098_ok,t64099_ok]
  decide +kernel
def t34222 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34222_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,3,8,0,0,2] [] [] t34222 = true := by
  decide +kernel
def t34221 : CertTree := (.branch false t64090 [(2,t64091),(7,t64092),(8,t64093),(9,t64094)])
theorem t34221_ok : checkTreeNode 12 85 9 [1,4,0,7,6,8,3,0,0,0,2] [] [] t34221 = true := by
  dsimp only [t34221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64090_ok,t64091_ok,t64092_ok,t64093_ok,t64094_ok]
  decide +kernel
def t34220 : CertTree := (.conflictDup 0 3 3 5)
theorem t34220_ok : checkTreeNode 12 85 9 [1,4,8,7,6,0,3,0,0,0,2] [] [] t34220 = true := by
  decide +kernel
def t34219 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t34219_ok : checkTreeNode 12 85 9 [1,4,0,7,6,0,3,0,0,0,2] [8] [] t34219 = true := by
  decide +kernel
def t34218 : CertTree := (.branch false t64085 [(3,t64086),(5,t64087),(7,t64088),(8,t64089)])
theorem t34218_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,3,0,0,8,2] [] [] t34218 = true := by
  dsimp only [t34218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64085_ok,t64086_ok,t64087_ok,t64088_ok,t64089_ok]
  decide +kernel
def t34217 : CertTree := (.branch false t64080 [(3,t64081),(5,t64082),(7,t64083),(9,t64084)])
theorem t34217_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,3,0,8,0,2] [] [] t34217 = true := by
  dsimp only [t34217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64080_ok,t64081_ok,t64082_ok,t64083_ok,t64084_ok]
  decide +kernel
def t34216 : CertTree := (.conflictDup 1 3 6 8)
theorem t34216_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,3,8,0,0,2] [] [] t34216 = true := by
  decide +kernel
def t34215 : CertTree := (.conflictDup 1 3 5 7)
theorem t34215_ok : checkTreeNode 12 85 9 [1,4,7,0,6,8,3,0,0,0,2] [] [] t34215 = true := by
  decide +kernel
def t34214 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t34214_ok : checkTreeNode 12 85 9 [1,4,7,8,6,0,3,0,0,0,2] [] [] t34214 = true := by
  decide +kernel
def t34213 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t34213_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,3,0,0,0,2] [8] [] t34213 = true := by
  decide +kernel
def t34212 : CertTree := (.advance 9 11 t64079)
theorem t34212_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,3,0,8,7,2] [] [] t34212 = true := by
  dsimp only [t34212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64079_ok]
  decide +kernel
def t34211 : CertTree := (.advance 9 11 t64078)
theorem t34211_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,3,8,0,7,2] [] [] t34211 = true := by
  dsimp only [t34211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64078_ok]
  decide +kernel
def t34210 : CertTree := (.advance 9 11 t64077)
theorem t34210_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,3,0,0,7,2] [] [] t34210 = true := by
  dsimp only [t34210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64077_ok]
  decide +kernel
def t34209 : CertTree := (.advance 9 11 t64076)
theorem t34209_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,3,0,0,7,2] [] [] t34209 = true := by
  dsimp only [t34209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64076_ok]
  decide +kernel
def t34208 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t34208_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,3,0,0,7,2] [] [] t34208 = true := by
  decide +kernel
def t34207 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t34207_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,3,0,0,7,2] [8] [] t34207 = true := by
  decide +kernel
def t34206 : CertTree := (.branch false t64071 [(2,t64072),(4,t64073),(5,t64074),(7,t64075)])
theorem t34206_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,3,0,7,8,2] [] [] t34206 = true := by
  dsimp only [t34206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64071_ok,t64072_ok,t64073_ok,t64074_ok,t64075_ok]
  decide +kernel
def t34205 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t34205_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,3,8,7,0,2] [] [] t34205 = true := by
  decide +kernel
def t34204 : CertTree := (.branch false t64066 [(2,t64067),(4,t64068),(7,t64069),(9,t64070)])
theorem t34204_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,3,0,7,0,2] [] [] t34204 = true := by
  dsimp only [t34204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64066_ok,t64067_ok,t64068_ok,t64069_ok,t64070_ok]
  decide +kernel
def t34203 : CertTree := (.branch false t64061 [(2,t64062),(5,t64063),(7,t64064),(9,t64065)])
theorem t34203_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,3,0,7,0,2] [] [] t34203 = true := by
  dsimp only [t34203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64061_ok,t64062_ok,t64063_ok,t64064_ok,t64065_ok]
  decide +kernel
def t34202 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34202_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,3,0,7,0,2] [] [] t34202 = true := by
  decide +kernel
def t34201 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t34201_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,3,0,7,0,2] [8] [] t34201 = true := by
  decide +kernel
def t17259 : CertTree := (.branch false t34225 [(2,t34226),(3,t34227),(7,t34228),(8,t34229),(9,t34230)])
theorem t17259_ok : checkTreeNode 12 85 8 [1,4,0,0,6,7,3,0,0,0,2] [] [] t17259 = true := by
  dsimp only [t17259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34225_ok,t34226_ok,t34227_ok,t34228_ok,t34229_ok,t34230_ok]
  decide +kernel
def t17258 : CertTree := (.branch false t34219 [(2,t34220),(5,t34221),(7,t34222),(8,t34223),(9,t34224)])
theorem t17258_ok : checkTreeNode 12 85 8 [1,4,0,7,6,0,3,0,0,0,2] [] [] t17258 = true := by
  dsimp only [t17258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34219_ok,t34220_ok,t34221_ok,t34222_ok,t34223_ok,t34224_ok]
  decide +kernel
def t17257 : CertTree := (.branch false t34213 [(3,t34214),(5,t34215),(7,t34216),(8,t34217),(9,t34218)])
theorem t17257_ok : checkTreeNode 12 85 8 [1,4,7,0,6,0,3,0,0,0,2] [] [] t17257 = true := by
  dsimp only [t17257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34213_ok,t34214_ok,t34215_ok,t34216_ok,t34217_ok,t34218_ok]
  decide +kernel
def t17256 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t17256_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,3,0,0,0,2] [7] [] t17256 = true := by
  decide +kernel
def t17255 : CertTree := (.branch false t34207 [(2,t34208),(4,t34209),(5,t34210),(7,t34211),(8,t34212)])
theorem t17255_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,3,0,0,7,2] [] [] t17255 = true := by
  dsimp only [t17255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34207_ok,t34208_ok,t34209_ok,t34210_ok,t34211_ok,t34212_ok]
  decide +kernel
def t17254 : CertTree := (.branch false t34201 [(2,t34202),(4,t34203),(5,t34204),(7,t34205),(9,t34206)])
theorem t17254_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,3,0,7,0,2] [] [] t17254 = true := by
  dsimp only [t17254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34201_ok,t34202_ok,t34203_ok,t34204_ok,t34205_ok,t34206_ok]
  decide +kernel
end Pure12L85
