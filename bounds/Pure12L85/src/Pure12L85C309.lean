import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210597 : CertTree := (.conflictDup 1 6 6 11)
theorem t210597_ok : checkTreeNode 12 85 17 [1,10,7,16,3,5,14,12,9,4,2] [] [] t210597 = true := by
  decide +kernel
def t210596 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210596_ok : checkTreeNode 12 85 17 [1,10,7,0,3,5,14,12,9,4,2] [16] [] t210596 = true := by
  decide +kernel
def t209367 : CertTree := (.branch false t210596 [(3,t210597)])
theorem t209367_ok : checkTreeNode 12 85 16 [1,10,7,0,3,5,14,12,9,4,2] [] [] t209367 = true := by
  dsimp only [t209367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210596_ok,t210597_ok]
  decide +kernel
def t205362 : CertTree := (.conflictDup 6 8 8 11)
theorem t205362_ok : checkTreeNode 12 85 15 [1,10,0,9,3,5,13,7,14,4,2] [] [] t205362 = true := by
  decide +kernel
def t205361 : CertTree := (.conflictDup 0 3 5 8)
theorem t205361_ok : checkTreeNode 12 85 15 [1,10,14,9,3,5,13,7,0,4,2] [] [] t205361 = true := by
  decide +kernel
def t205360 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205360_ok : checkTreeNode 12 85 15 [1,10,0,9,3,5,13,7,0,4,2] [14] [] t205360 = true := by
  decide +kernel
def t205359 : CertTree := (.conflictDup 2 5 7 10)
theorem t205359_ok : checkTreeNode 12 85 15 [1,10,13,9,3,5,0,7,14,4,2] [] [] t205359 = true := by
  decide +kernel
def t205358 : CertTree := (.conflictDup 2 4 4 7)
theorem t205358_ok : checkTreeNode 12 85 15 [1,10,13,9,3,5,14,7,0,4,2] [] [] t205358 = true := by
  decide +kernel
def t205357 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205357_ok : checkTreeNode 12 85 15 [1,10,13,9,3,5,0,7,0,4,2] [14] [] t205357 = true := by
  decide +kernel
def t205356 : CertTree := (.advance 8 11 t209367)
theorem t205356_ok : checkTreeNode 12 85 15 [1,10,7,0,3,5,14,12,9,4,2] [] [] t205356 = true := by
  dsimp only [t205356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209367_ok]
  decide +kernel
def t205355 : CertTree := (.conflictDup 2 4 7 9)
theorem t205355_ok : checkTreeNode 12 85 15 [1,10,7,14,3,5,0,12,9,4,2] [] [] t205355 = true := by
  decide +kernel
def t205354 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t205354_ok : checkTreeNode 12 85 15 [1,10,7,0,3,5,0,12,9,4,2] [14] [] t205354 = true := by
  decide +kernel
def t205353 : CertTree := (.conflictDup 3 6 7 11)
theorem t205353_ok : checkTreeNode 12 85 15 [1,10,0,5,3,14,12,7,9,4,2] [] [] t205353 = true := by
  decide +kernel
def t205352 : CertTree := (.conflictDup 2 5 7 11)
theorem t205352_ok : checkTreeNode 12 85 15 [1,10,14,5,3,0,12,7,9,4,2] [] [] t205352 = true := by
  decide +kernel
def t205351 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205351_ok : checkTreeNode 12 85 15 [1,10,0,5,3,0,12,7,9,4,2] [14] [] t205351 = true := by
  decide +kernel
def t205350 : CertTree := (.conflictDup 0 3 7 11)
theorem t205350_ok : checkTreeNode 12 85 15 [1,9,14,5,3,13,12,7,11,4,2] [] [] t205350 = true := by
  decide +kernel
def t205349 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205349_ok : checkTreeNode 12 85 15 [1,9,0,5,3,13,12,7,11,4,2] [14] [] t205349 = true := by
  decide +kernel
def t205348 : CertTree := (.conflictDup 5 7 7 9)
theorem t205348_ok : checkTreeNode 12 85 15 [1,10,0,5,3,14,7,12,9,4,2] [] [] t205348 = true := by
  decide +kernel
def t205347 : CertTree := (.conflictDup 0 3 7 10)
theorem t205347_ok : checkTreeNode 12 85 15 [1,10,14,5,3,0,7,12,9,4,2] [] [] t205347 = true := by
  decide +kernel
def t205346 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205346_ok : checkTreeNode 12 85 15 [1,10,0,5,3,0,7,12,9,4,2] [14] [] t205346 = true := by
  decide +kernel
def t194810 : CertTree := (.conflictDup 3 6 8 10)
theorem t194810_ok : checkTreeNode 12 85 14 [1,10,0,9,3,5,0,7,13,4,2] [] [] t194810 = true := by
  decide +kernel
def t194809 : CertTree := (.branch false t205360 [(2,t205361),(8,t205362)])
theorem t194809_ok : checkTreeNode 12 85 14 [1,10,0,9,3,5,13,7,0,4,2] [] [] t194809 = true := by
  dsimp only [t194809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205360_ok,t205361_ok,t205362_ok]
  decide +kernel
def t194808 : CertTree := (.branch false t205357 [(6,t205358),(8,t205359)])
theorem t194808_ok : checkTreeNode 12 85 14 [1,10,13,9,3,5,0,7,0,4,2] [] [] t194808 = true := by
  dsimp only [t194808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205357_ok,t205358_ok,t205359_ok]
  decide +kernel
def t194807 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194807_ok : checkTreeNode 12 85 14 [1,10,0,9,3,5,0,7,0,4,2] [13] [] t194807 = true := by
  decide +kernel
def t194806 : CertTree := (.conflictDup 4 7 8 11)
theorem t194806_ok : checkTreeNode 12 85 14 [1,9,0,12,3,5,11,7,13,4,2] [] [] t194806 = true := by
  decide +kernel
def t194805 : CertTree := (.conflictDup 0 3 5 8)
theorem t194805_ok : checkTreeNode 12 85 14 [1,9,13,12,3,5,11,7,0,4,2] [] [] t194805 = true := by
  decide +kernel
def t194804 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194804_ok : checkTreeNode 12 85 14 [1,9,0,12,3,5,11,7,0,4,2] [13] [] t194804 = true := by
  decide +kernel
def t194803 : CertTree := (.conflictDup 4 7 8 11)
theorem t194803_ok : checkTreeNode 12 85 14 [1,9,12,0,3,5,11,7,13,4,2] [] [] t194803 = true := by
  decide +kernel
def t194802 : CertTree := (.conflictDup 3 5 5 7)
theorem t194802_ok : checkTreeNode 12 85 14 [1,9,12,13,3,5,11,7,0,4,2] [] [] t194802 = true := by
  decide +kernel
def t194801 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t194801_ok : checkTreeNode 12 85 14 [1,9,12,0,3,5,11,7,0,4,2] [13] [] t194801 = true := by
  decide +kernel
def t194800 : CertTree := (.conflictDup 3 6 8 11)
theorem t194800_ok : checkTreeNode 12 85 14 [1,9,12,11,3,5,0,7,13,4,2] [] [] t194800 = true := by
  decide +kernel
def t194799 : CertTree := (.conflictDup 1 3 4 7)
theorem t194799_ok : checkTreeNode 12 85 14 [1,9,12,11,3,5,13,7,0,4,2] [] [] t194799 = true := by
  decide +kernel
def t194798 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t194798_ok : checkTreeNode 12 85 14 [1,9,12,11,3,5,0,7,0,4,2] [13] [] t194798 = true := by
  decide +kernel
def t194797 : CertTree := (.conflictDup 5 7 8 11)
theorem t194797_ok : checkTreeNode 12 85 14 [1,9,11,0,3,5,13,7,12,4,2] [] [] t194797 = true := by
  decide +kernel
def t194796 : CertTree := (.conflictDup 3 5 8 10)
theorem t194796_ok : checkTreeNode 12 85 14 [1,9,11,13,3,5,0,7,12,4,2] [] [] t194796 = true := by
  decide +kernel
def t194795 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194795_ok : checkTreeNode 12 85 14 [1,9,11,0,3,5,0,7,12,4,2] [13] [] t194795 = true := by
  decide +kernel
def t194794 : CertTree := (.conflictDup 1 3 8 11)
theorem t194794_ok : checkTreeNode 12 85 14 [1,10,9,0,3,5,7,0,13,4,2] [] [] t194794 = true := by
  decide +kernel
def t194793 : CertTree := (.conflictDup 0 3 6 8)
theorem t194793_ok : checkTreeNode 12 85 14 [1,10,9,0,3,5,7,13,0,4,2] [] [] t194793 = true := by
  decide +kernel
def t194792 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t194792_ok : checkTreeNode 12 85 14 [1,10,9,13,3,5,7,0,0,4,2] [] [] t194792 = true := by
  decide +kernel
def t194791 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t194791_ok : checkTreeNode 12 85 14 [1,10,9,0,3,5,7,0,0,4,2] [13] [] t194791 = true := by
  decide +kernel
def t194790 : CertTree := (.branch false t205354 [(3,t205355),(6,t205356)])
theorem t194790_ok : checkTreeNode 12 85 14 [1,10,7,0,3,5,0,12,9,4,2] [] [] t194790 = true := by
  dsimp only [t194790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205354_ok,t205355_ok,t205356_ok]
  decide +kernel
def t194789 : CertTree := (.branch false t205351 [(2,t205352),(5,t205353)])
theorem t194789_ok : checkTreeNode 12 85 14 [1,10,0,5,3,0,12,7,9,4,2] [] [] t194789 = true := by
  dsimp only [t194789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205351_ok,t205352_ok,t205353_ok]
  decide +kernel
def t194788 : CertTree := (.conflictDup 3 6 8 10)
theorem t194788_ok : checkTreeNode 12 85 14 [1,10,0,5,3,9,0,7,13,4,2] [] [] t194788 = true := by
  decide +kernel
def t194787 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e34518828c2)] [])
theorem t194787_ok : checkTreeNode 12 85 14 [1,10,0,5,3,9,13,7,0,4,2] [] [] t194787 = true := by
  decide +kernel
def t194786 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t194786_ok : checkTreeNode 12 85 14 [1,10,13,5,3,9,0,7,0,4,2] [] [] t194786 = true := by
  decide +kernel
def t194785 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194785_ok : checkTreeNode 12 85 14 [1,10,0,5,3,9,0,7,0,4,2] [13] [] t194785 = true := by
  decide +kernel
def t194784 : CertTree := (.branch false t205349 [(2,t205350)])
theorem t194784_ok : checkTreeNode 12 85 14 [1,9,0,5,3,13,12,7,11,4,2] [] [] t194784 = true := by
  dsimp only [t194784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205349_ok,t205350_ok]
  decide +kernel
def t194783 : CertTree := (.conflictDup 1 3 7 10)
theorem t194783_ok : checkTreeNode 12 85 14 [1,9,13,5,3,0,12,7,11,4,2] [] [] t194783 = true := by
  decide +kernel
def t194782 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194782_ok : checkTreeNode 12 85 14 [1,9,0,5,3,0,12,7,11,4,2] [13] [] t194782 = true := by
  decide +kernel
def t194781 : CertTree := (.conflictDup 4 7 7 11)
theorem t194781_ok : checkTreeNode 12 85 14 [1,9,0,5,3,12,11,7,13,4,2] [] [] t194781 = true := by
  decide +kernel
def t194780 : CertTree := (.conflictDup 2 4 6 8)
theorem t194780_ok : checkTreeNode 12 85 14 [1,9,13,5,3,12,11,7,0,4,2] [] [] t194780 = true := by
  decide +kernel
def t194779 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194779_ok : checkTreeNode 12 85 14 [1,9,0,5,3,12,11,7,0,4,2] [13] [] t194779 = true := by
  decide +kernel
def t194778 : CertTree := (.branch false t205346 [(2,t205347),(5,t205348)])
theorem t194778_ok : checkTreeNode 12 85 14 [1,10,0,5,3,0,7,12,9,4,2] [] [] t194778 = true := by
  dsimp only [t194778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205346_ok,t205347_ok,t205348_ok]
  decide +kernel
def t194777 : CertTree := (.conflictDup 4 7 7 9)
theorem t194777_ok : checkTreeNode 12 85 14 [1,9,0,5,3,13,7,12,11,4,2] [] [] t194777 = true := by
  decide +kernel
def t194776 : CertTree := (.conflictDup 1 4 7 10)
theorem t194776_ok : checkTreeNode 12 85 14 [1,9,13,5,3,0,7,12,11,4,2] [] [] t194776 = true := by
  decide +kernel
def t194775 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194775_ok : checkTreeNode 12 85 14 [1,9,0,5,3,0,7,12,11,4,2] [13] [] t194775 = true := by
  decide +kernel
def t194774 : CertTree := (.conflictDup 5 7 8 11)
theorem t194774_ok : checkTreeNode 12 85 14 [1,9,0,5,3,12,7,11,13,4,2] [] [] t194774 = true := by
  decide +kernel
def t194773 : CertTree := (.conflictDup 2 4 6 8)
theorem t194773_ok : checkTreeNode 12 85 14 [1,9,13,5,3,12,7,11,0,4,2] [] [] t194773 = true := by
  decide +kernel
def t194772 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194772_ok : checkTreeNode 12 85 14 [1,9,0,5,3,12,7,11,0,4,2] [13] [] t194772 = true := by
  decide +kernel
def t173490 : CertTree := (.branch false t194807 [(2,t194808),(6,t194809),(8,t194810)])
theorem t173490_ok : checkTreeNode 12 85 13 [1,10,0,9,3,5,0,7,0,4,2] [] [] t173490 = true := by
  dsimp only [t173490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194807_ok,t194808_ok,t194809_ok,t194810_ok]
  decide +kernel
def t173489 : CertTree := (.conflictDup 1 3 7 9)
theorem t173489_ok : checkTreeNode 12 85 13 [1,10,9,0,3,5,0,7,12,4,2] [] [] t173489 = true := by
  decide +kernel
def t173488 : CertTree := (.conflictDup 1 3 6 8)
theorem t173488_ok : checkTreeNode 12 85 13 [1,10,9,0,3,5,12,7,0,4,2] [] [] t173488 = true := by
  decide +kernel
def t173487 : CertTree := (.conflictDup 0 3 3 6)
theorem t173487_ok : checkTreeNode 12 85 13 [1,10,9,12,3,5,0,7,0,4,2] [] [] t173487 = true := by
  decide +kernel
def t173486 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173486_ok : checkTreeNode 12 85 13 [1,10,9,0,3,5,0,7,0,4,2] [12] [] t173486 = true := by
  decide +kernel
def t173485 : CertTree := (.conflictDup 5 7 8 11)
theorem t173485_ok : checkTreeNode 12 85 13 [1,9,0,0,3,5,12,7,11,4,2] [] [] t173485 = true := by
  decide +kernel
def t173484 : CertTree := (.conflictDup 3 5 8 10)
theorem t173484_ok : checkTreeNode 12 85 13 [1,9,0,12,3,5,0,7,11,4,2] [] [] t173484 = true := by
  decide +kernel
def t173483 : CertTree := (.conflictDup 0 3 7 10)
theorem t173483_ok : checkTreeNode 12 85 13 [1,9,12,0,3,5,0,7,11,4,2] [] [] t173483 = true := by
  decide +kernel
def t173482 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173482_ok : checkTreeNode 12 85 13 [1,9,0,0,3,5,0,7,11,4,2] [12] [] t173482 = true := by
  decide +kernel
def t173481 : CertTree := (.conflictDup 6 8 8 11)
theorem t173481_ok : checkTreeNode 12 85 13 [1,9,0,0,3,5,11,7,12,4,2] [] [] t173481 = true := by
  decide +kernel
def t173480 : CertTree := (.branch false t194804 [(2,t194805),(8,t194806)])
theorem t173480_ok : checkTreeNode 12 85 13 [1,9,0,12,3,5,11,7,0,4,2] [] [] t173480 = true := by
  dsimp only [t173480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194804_ok,t194805_ok,t194806_ok]
  decide +kernel
def t173479 : CertTree := (.branch false t194801 [(3,t194802),(8,t194803)])
theorem t173479_ok : checkTreeNode 12 85 13 [1,9,12,0,3,5,11,7,0,4,2] [] [] t173479 = true := by
  dsimp only [t173479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194801_ok,t194802_ok,t194803_ok]
  decide +kernel
def t173478 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173478_ok : checkTreeNode 12 85 13 [1,9,0,0,3,5,11,7,0,4,2] [12] [] t173478 = true := by
  decide +kernel
def t173477 : CertTree := (.conflictDup 3 6 7 9)
theorem t173477_ok : checkTreeNode 12 85 13 [1,9,0,11,3,5,0,7,12,4,2] [] [] t173477 = true := by
  decide +kernel
def t173476 : CertTree := (.conflictDup 3 6 6 8)
theorem t173476_ok : checkTreeNode 12 85 13 [1,9,0,11,3,5,12,7,0,4,2] [] [] t173476 = true := by
  decide +kernel
def t173475 : CertTree := (.branch false t194798 [(6,t194799),(8,t194800)])
theorem t173475_ok : checkTreeNode 12 85 13 [1,9,12,11,3,5,0,7,0,4,2] [] [] t173475 = true := by
  dsimp only [t173475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194798_ok,t194799_ok,t194800_ok]
  decide +kernel
def t173474 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173474_ok : checkTreeNode 12 85 13 [1,9,0,11,3,5,0,7,0,4,2] [12] [] t173474 = true := by
  decide +kernel
def t173473 : CertTree := (.branch false t194795 [(3,t194796),(6,t194797)])
theorem t173473_ok : checkTreeNode 12 85 13 [1,9,11,0,3,5,0,7,12,4,2] [] [] t173473 = true := by
  dsimp only [t173473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194795_ok,t194796_ok,t194797_ok]
  decide +kernel
def t173472 : CertTree := (.conflictDup 1 3 4 7)
theorem t173472_ok : checkTreeNode 12 85 13 [1,9,11,0,3,5,12,7,0,4,2] [] [] t173472 = true := by
  decide +kernel
def t173471 : CertTree := (.conflictDup 1 3 3 6)
theorem t173471_ok : checkTreeNode 12 85 13 [1,9,11,12,3,5,0,7,0,4,2] [] [] t173471 = true := by
  decide +kernel
def t173470 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173470_ok : checkTreeNode 12 85 13 [1,9,11,0,3,5,0,7,0,4,2] [12] [] t173470 = true := by
  decide +kernel
def t173469 : CertTree := (.branch false t194791 [(3,t194792),(7,t194793),(8,t194794)])
theorem t173469_ok : checkTreeNode 12 85 13 [1,10,9,0,3,5,7,0,0,4,2] [] [] t173469 = true := by
  dsimp only [t173469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194791_ok,t194792_ok,t194793_ok,t194794_ok]
  decide +kernel
def t173468 : CertTree := (.advance 8 10 t194790)
theorem t173468_ok : checkTreeNode 12 85 13 [1,10,7,0,3,5,0,12,9,4,2] [] [] t173468 = true := by
  dsimp only [t173468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194790_ok]
  decide +kernel
def t173467 : CertTree := (.conflictDup 1 3 5 7)
theorem t173467_ok : checkTreeNode 12 85 13 [1,10,7,0,3,5,12,0,9,4,2] [] [] t173467 = true := by
  decide +kernel
def t173466 : CertTree := (.conflictDup 3 5 8 11)
theorem t173466_ok : checkTreeNode 12 85 13 [1,10,7,12,3,5,0,0,9,4,2] [] [] t173466 = true := by
  decide +kernel
def t173465 : CertTree := (.dual 48 [(2,p 0x2eb92730839478c41852082902),(1,p 0x2e990730739468a41842082102),(2,p 0x2e890730739468841842082102),(3,p 0x114473982908),(1,p 0x44739c2108)] [])
theorem t173465_ok : checkTreeNode 12 85 13 [1,10,7,0,3,5,0,0,9,4,2] [12] [] t173465 = true := by
  decide +kernel
def t173464 : CertTree := (.conflictDup 0 3 8 11)
theorem t173464_ok : checkTreeNode 12 85 13 [1,10,7,0,3,5,0,9,12,4,2] [] [] t173464 = true := by
  decide +kernel
def t173463 : CertTree := (.conflictDup 1 3 5 7)
theorem t173463_ok : checkTreeNode 12 85 13 [1,10,7,0,3,5,12,9,0,4,2] [] [] t173463 = true := by
  decide +kernel
def t173462 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t173462_ok : checkTreeNode 12 85 13 [1,10,7,12,3,5,0,9,0,4,2] [] [] t173462 = true := by
  decide +kernel
def t173461 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173461_ok : checkTreeNode 12 85 13 [1,10,7,0,3,5,0,9,0,4,2] [12] [] t173461 = true := by
  decide +kernel
def t173460 : CertTree := (.conflictDup 1 3 8 10)
theorem t173460_ok : checkTreeNode 12 85 13 [1,9,7,0,3,5,0,11,12,4,2] [] [] t173460 = true := by
  decide +kernel
def t173459 : CertTree := (.conflictDup 0 3 5 7)
theorem t173459_ok : checkTreeNode 12 85 13 [1,9,7,0,3,5,12,11,0,4,2] [] [] t173459 = true := by
  decide +kernel
def t173458 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t173458_ok : checkTreeNode 12 85 13 [1,9,7,12,3,5,0,11,0,4,2] [] [] t173458 = true := by
  decide +kernel
def t173457 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173457_ok : checkTreeNode 12 85 13 [1,9,7,0,3,5,0,11,0,4,2] [12] [] t173457 = true := by
  decide +kernel
def t173456 : CertTree := (.advance 8 10 t194789)
theorem t173456_ok : checkTreeNode 12 85 13 [1,10,0,5,3,0,12,7,9,4,2] [] [] t173456 = true := by
  dsimp only [t173456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194789_ok]
  decide +kernel
def t173455 : CertTree := (.conflictDup 4 6 8 11)
theorem t173455_ok : checkTreeNode 12 85 13 [1,10,0,5,3,12,0,7,9,4,2] [] [] t173455 = true := by
  decide +kernel
def t173454 : CertTree := (.conflictDup 1 3 7 11)
theorem t173454_ok : checkTreeNode 12 85 13 [1,10,12,5,3,0,0,7,9,4,2] [] [] t173454 = true := by
  decide +kernel
def t173453 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t173453_ok : checkTreeNode 12 85 13 [1,10,0,5,3,0,0,7,9,4,2] [12] [] t173453 = true := by
  decide +kernel
def t173452 : CertTree := (.branch false t194785 [(2,t194786),(6,t194787),(8,t194788)])
theorem t173452_ok : checkTreeNode 12 85 13 [1,10,0,5,3,9,0,7,0,4,2] [] [] t173452 = true := by
  dsimp only [t173452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194785_ok,t194786_ok,t194787_ok,t194788_ok]
  decide +kernel
def t173451 : CertTree := (.branch false t194782 [(2,t194783),(5,t194784)])
theorem t173451_ok : checkTreeNode 12 85 13 [1,9,0,5,3,0,12,7,11,4,2] [] [] t173451 = true := by
  dsimp only [t173451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194782_ok,t194783_ok,t194784_ok]
  decide +kernel
def t173450 : CertTree := (.conflictDup 4 6 8 10)
theorem t173450_ok : checkTreeNode 12 85 13 [1,9,0,5,3,12,0,7,11,4,2] [] [] t173450 = true := by
  decide +kernel
def t173449 : CertTree := (.conflictDup 2 4 8 11)
theorem t173449_ok : checkTreeNode 12 85 13 [1,9,12,5,3,0,0,7,11,4,2] [] [] t173449 = true := by
  decide +kernel
def t173448 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t173448_ok : checkTreeNode 12 85 13 [1,9,0,5,3,0,0,7,11,4,2] [12] [] t173448 = true := by
  decide +kernel
def t173447 : CertTree := (.conflictDup 6 8 8 11)
theorem t173447_ok : checkTreeNode 12 85 13 [1,9,0,5,3,0,11,7,12,4,2] [] [] t173447 = true := by
  decide +kernel
def t173446 : CertTree := (.branch false t194779 [(2,t194780),(8,t194781)])
theorem t173446_ok : checkTreeNode 12 85 13 [1,9,0,5,3,12,11,7,0,4,2] [] [] t173446 = true := by
  dsimp only [t173446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194779_ok,t194780_ok,t194781_ok]
  decide +kernel
def t173445 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t173445_ok : checkTreeNode 12 85 13 [1,9,12,5,3,0,11,7,0,4,2] [] [] t173445 = true := by
  decide +kernel
def t173444 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t173444_ok : checkTreeNode 12 85 13 [1,9,0,5,3,0,11,7,0,4,2] [12] [] t173444 = true := by
  decide +kernel
def t173443 : CertTree := (.conflictDup 3 6 7 9)
theorem t173443_ok : checkTreeNode 12 85 13 [1,9,0,5,3,11,0,7,12,4,2] [] [] t173443 = true := by
  decide +kernel
def t173442 : CertTree := (.conflictDup 3 6 6 8)
theorem t173442_ok : checkTreeNode 12 85 13 [1,9,0,5,3,11,12,7,0,4,2] [] [] t173442 = true := by
  decide +kernel
def t173441 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t173441_ok : checkTreeNode 12 85 13 [1,9,12,5,3,11,0,7,0,4,2] [] [] t173441 = true := by
  decide +kernel
def t173440 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173440_ok : checkTreeNode 12 85 13 [1,9,0,5,3,11,0,7,0,4,2] [12] [] t173440 = true := by
  decide +kernel
def t173439 : CertTree := (.advance 8 10 t194778)
theorem t173439_ok : checkTreeNode 12 85 13 [1,10,0,5,3,0,7,12,9,4,2] [] [] t173439 = true := by
  dsimp only [t173439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194778_ok]
  decide +kernel
def t173438 : CertTree := (.conflictDup 4 6 8 11)
theorem t173438_ok : checkTreeNode 12 85 13 [1,10,0,5,3,12,7,0,9,4,2] [] [] t173438 = true := by
  decide +kernel
def t173437 : CertTree := (.dual 8 [(1,p 0x5ca41c88e62873103186)] [])
theorem t173437_ok : checkTreeNode 12 85 13 [1,10,12,5,3,0,7,0,9,4,2] [] [] t173437 = true := by
  decide +kernel
def t173436 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t173436_ok : checkTreeNode 12 85 13 [1,10,0,5,3,0,7,0,9,4,2] [12] [] t173436 = true := by
  decide +kernel
def t173435 : CertTree := (.branch false t194775 [(2,t194776),(5,t194777)])
theorem t173435_ok : checkTreeNode 12 85 13 [1,9,0,5,3,0,7,12,11,4,2] [] [] t173435 = true := by
  dsimp only [t173435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194775_ok,t194776_ok,t194777_ok]
  decide +kernel
def t173434 : CertTree := (.conflictDup 4 6 8 10)
theorem t173434_ok : checkTreeNode 12 85 13 [1,9,0,5,3,12,7,0,11,4,2] [] [] t173434 = true := by
  decide +kernel
def t173433 : CertTree := (.conflictDup 2 4 8 11)
theorem t173433_ok : checkTreeNode 12 85 13 [1,9,12,5,3,0,7,0,11,4,2] [] [] t173433 = true := by
  decide +kernel
def t173432 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t173432_ok : checkTreeNode 12 85 13 [1,9,0,5,3,0,7,0,11,4,2] [12] [] t173432 = true := by
  decide +kernel
def t173431 : CertTree := (.conflictDup 6 8 8 11)
theorem t173431_ok : checkTreeNode 12 85 13 [1,9,0,5,3,0,7,11,12,4,2] [] [] t173431 = true := by
  decide +kernel
def t173430 : CertTree := (.branch false t194772 [(2,t194773),(8,t194774)])
theorem t173430_ok : checkTreeNode 12 85 13 [1,9,0,5,3,12,7,11,0,4,2] [] [] t173430 = true := by
  dsimp only [t173430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194772_ok,t194773_ok,t194774_ok]
  decide +kernel
def t173429 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t173429_ok : checkTreeNode 12 85 13 [1,9,12,5,3,0,7,11,0,4,2] [] [] t173429 = true := by
  decide +kernel
def t173428 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t173428_ok : checkTreeNode 12 85 13 [1,9,0,5,3,0,7,11,0,4,2] [12] [] t173428 = true := by
  decide +kernel
def t173427 : CertTree := (.conflictDup 5 7 8 11)
theorem t173427_ok : checkTreeNode 12 85 13 [1,9,0,5,3,11,7,0,12,4,2] [] [] t173427 = true := by
  decide +kernel
def t173426 : CertTree := (.conflictDup 3 6 6 8)
theorem t173426_ok : checkTreeNode 12 85 13 [1,9,0,5,3,11,7,12,0,4,2] [] [] t173426 = true := by
  decide +kernel
def t173425 : CertTree := (.conflictDup 1 3 4 7)
theorem t173425_ok : checkTreeNode 12 85 13 [1,9,12,5,3,11,7,0,0,4,2] [] [] t173425 = true := by
  decide +kernel
def t173424 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t173424_ok : checkTreeNode 12 85 13 [1,9,0,5,3,11,7,0,0,4,2] [12] [] t173424 = true := by
  decide +kernel
def t139294 : CertTree := (.advance 3 5 t173490)
theorem t139294_ok : checkTreeNode 12 85 12 [1,10,0,9,3,5,0,7,0,4,2] [] [] t139294 = true := by
  dsimp only [t139294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173490_ok]
  decide +kernel
def t139293 : CertTree := (.branch false t173486 [(3,t173487),(6,t173488),(8,t173489)])
theorem t139293_ok : checkTreeNode 12 85 12 [1,10,9,0,3,5,0,7,0,4,2] [] [] t139293 = true := by
  dsimp only [t139293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173486_ok,t173487_ok,t173488_ok,t173489_ok]
  decide +kernel
def t139292 : CertTree := (.branch false t173482 [(2,t173483),(3,t173484),(6,t173485)])
theorem t139292_ok : checkTreeNode 12 85 12 [1,9,0,0,3,5,0,7,11,4,2] [] [] t139292 = true := by
  dsimp only [t139292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173482_ok,t173483_ok,t173484_ok,t173485_ok]
  decide +kernel
def t139291 : CertTree := (.branch false t173478 [(2,t173479),(3,t173480),(8,t173481)])
theorem t139291_ok : checkTreeNode 12 85 12 [1,9,0,0,3,5,11,7,0,4,2] [] [] t139291 = true := by
  dsimp only [t139291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173478_ok,t173479_ok,t173480_ok,t173481_ok]
  decide +kernel
def t139290 : CertTree := (.branch false t173474 [(2,t173475),(6,t173476),(8,t173477)])
theorem t139290_ok : checkTreeNode 12 85 12 [1,9,0,11,3,5,0,7,0,4,2] [] [] t139290 = true := by
  dsimp only [t139290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173474_ok,t173475_ok,t173476_ok,t173477_ok]
  decide +kernel
def t139289 : CertTree := (.branch false t173470 [(3,t173471),(6,t173472),(8,t173473)])
theorem t139289_ok : checkTreeNode 12 85 12 [1,9,11,0,3,5,0,7,0,4,2] [] [] t139289 = true := by
  dsimp only [t139289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173470_ok,t173471_ok,t173472_ok,t173473_ok]
  decide +kernel
def t139288 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139288_ok : checkTreeNode 12 85 12 [1,9,0,0,3,5,0,7,0,4,2] [11] [] t139288 = true := by
  decide +kernel
def t139287 : CertTree := (.advance 5 7 t173469)
theorem t139287_ok : checkTreeNode 12 85 12 [1,10,9,0,3,5,7,0,0,4,2] [] [] t139287 = true := by
  dsimp only [t139287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173469_ok]
  decide +kernel
def t139286 : CertTree := (.conflictDup 4 7 7 9)
theorem t139286_ok : checkTreeNode 12 85 12 [1,0,7,0,3,5,11,10,9,4,2] [] [] t139286 = true := by
  decide +kernel
def t139285 : CertTree := (.conflictDup 3 6 7 9)
theorem t139285_ok : checkTreeNode 12 85 12 [1,0,7,11,3,5,0,10,9,4,2] [] [] t139285 = true := by
  decide +kernel
def t139284 : CertTree := (.conflictDup 0 3 7 9)
theorem t139284_ok : checkTreeNode 12 85 12 [1,11,7,0,3,5,0,10,9,4,2] [] [] t139284 = true := by
  decide +kernel
def t139283 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t139283_ok : checkTreeNode 12 85 12 [1,0,7,0,3,5,0,10,9,4,2] [11] [] t139283 = true := by
  decide +kernel
def t139282 : CertTree := (.branch false t173465 [(3,t173466),(6,t173467),(7,t173468)])
theorem t139282_ok : checkTreeNode 12 85 12 [1,10,7,0,3,5,0,0,9,4,2] [] [] t139282 = true := by
  dsimp only [t139282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173465_ok,t173466_ok,t173467_ok,t173468_ok]
  decide +kernel
def t139281 : CertTree := (.conflictDup 5 7 8 11)
theorem t139281_ok : checkTreeNode 12 85 12 [1,0,7,0,3,5,11,9,10,4,2] [] [] t139281 = true := by
  decide +kernel
def t139280 : CertTree := (.conflictDup 3 5 8 10)
theorem t139280_ok : checkTreeNode 12 85 12 [1,0,7,11,3,5,0,9,10,4,2] [] [] t139280 = true := by
  decide +kernel
def t139279 : CertTree := (.conflictDup 0 3 7 9)
theorem t139279_ok : checkTreeNode 12 85 12 [1,11,7,0,3,5,0,9,10,4,2] [] [] t139279 = true := by
  decide +kernel
def t139278 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t139278_ok : checkTreeNode 12 85 12 [1,0,7,0,3,5,0,9,10,4,2] [11] [] t139278 = true := by
  decide +kernel
def t139277 : CertTree := (.conflictDup 5 7 8 10)
theorem t139277_ok : checkTreeNode 12 85 12 [1,0,7,0,3,5,10,9,11,4,2] [] [] t139277 = true := by
  decide +kernel
def t139276 : CertTree := (.conflictDup 3 6 6 8)
theorem t139276_ok : checkTreeNode 12 85 12 [1,0,7,11,3,5,10,9,0,4,2] [] [] t139276 = true := by
  decide +kernel
def t139275 : CertTree := (.conflictDup 0 3 6 8)
theorem t139275_ok : checkTreeNode 12 85 12 [1,11,7,0,3,5,10,9,0,4,2] [] [] t139275 = true := by
  decide +kernel
def t139274 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t139274_ok : checkTreeNode 12 85 12 [1,0,7,0,3,5,10,9,0,4,2] [11] [] t139274 = true := by
  decide +kernel
def t139273 : CertTree := (.branch false t173461 [(3,t173462),(6,t173463),(8,t173464)])
theorem t139273_ok : checkTreeNode 12 85 12 [1,10,7,0,3,5,0,9,0,4,2] [] [] t139273 = true := by
  dsimp only [t139273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173461_ok,t173462_ok,t173463_ok,t173464_ok]
  decide +kernel
def t139272 : CertTree := (.conflictDup 4 7 8 11)
theorem t139272_ok : checkTreeNode 12 85 12 [1,0,7,0,3,5,9,10,11,4,2] [] [] t139272 = true := by
  decide +kernel
def t139271 : CertTree := (.conflictDup 3 6 6 8)
theorem t139271_ok : checkTreeNode 12 85 12 [1,0,7,11,3,5,9,10,0,4,2] [] [] t139271 = true := by
  decide +kernel
def t139270 : CertTree := (.conflictDup 0 3 6 8)
theorem t139270_ok : checkTreeNode 12 85 12 [1,11,7,0,3,5,9,10,0,4,2] [] [] t139270 = true := by
  decide +kernel
def t139269 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t139269_ok : checkTreeNode 12 85 12 [1,0,7,0,3,5,9,10,0,4,2] [11] [] t139269 = true := by
  decide +kernel
def t139268 : CertTree := (.conflictDup 0 3 8 11)
theorem t139268_ok : checkTreeNode 12 85 12 [1,9,7,0,3,5,0,0,11,4,2] [] [] t139268 = true := by
  decide +kernel
def t139267 : CertTree := (.branch false t173457 [(3,t173458),(6,t173459),(8,t173460)])
theorem t139267_ok : checkTreeNode 12 85 12 [1,9,7,0,3,5,0,11,0,4,2] [] [] t139267 = true := by
  dsimp only [t139267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173457_ok,t173458_ok,t173459_ok,t173460_ok]
  decide +kernel
def t139266 : CertTree := (.conflictDup 1 3 5 7)
theorem t139266_ok : checkTreeNode 12 85 12 [1,9,7,0,3,5,11,0,0,4,2] [] [] t139266 = true := by
  decide +kernel
def t139265 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t139265_ok : checkTreeNode 12 85 12 [1,9,7,11,3,5,0,0,0,4,2] [] [] t139265 = true := by
  decide +kernel
def t139264 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t139264_ok : checkTreeNode 12 85 12 [1,9,7,0,3,5,0,0,0,4,2] [11] [] t139264 = true := by
  decide +kernel
def t139263 : CertTree := (.branch false t173453 [(2,t173454),(5,t173455),(6,t173456)])
theorem t139263_ok : checkTreeNode 12 85 12 [1,10,0,5,3,0,0,7,9,4,2] [] [] t139263 = true := by
  dsimp only [t139263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173453_ok,t173454_ok,t173455_ok,t173456_ok]
  decide +kernel
def t139262 : CertTree := (.advance 4 6 t173452)
theorem t139262_ok : checkTreeNode 12 85 12 [1,10,0,5,3,9,0,7,0,4,2] [] [] t139262 = true := by
  dsimp only [t139262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173452_ok]
  decide +kernel
def t139261 : CertTree := (.branch false t173448 [(2,t173449),(5,t173450),(6,t173451)])
theorem t139261_ok : checkTreeNode 12 85 12 [1,9,0,5,3,0,0,7,11,4,2] [] [] t139261 = true := by
  dsimp only [t139261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173448_ok,t173449_ok,t173450_ok,t173451_ok]
  decide +kernel
def t139260 : CertTree := (.branch false t173444 [(2,t173445),(5,t173446),(8,t173447)])
theorem t139260_ok : checkTreeNode 12 85 12 [1,9,0,5,3,0,11,7,0,4,2] [] [] t139260 = true := by
  dsimp only [t139260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173444_ok,t173445_ok,t173446_ok,t173447_ok]
  decide +kernel
def t139259 : CertTree := (.branch false t173440 [(2,t173441),(6,t173442),(8,t173443)])
theorem t139259_ok : checkTreeNode 12 85 12 [1,9,0,5,3,11,0,7,0,4,2] [] [] t139259 = true := by
  dsimp only [t139259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173440_ok,t173441_ok,t173442_ok,t173443_ok]
  decide +kernel
def t139258 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t139258_ok : checkTreeNode 12 85 12 [1,9,11,5,3,0,0,7,0,4,2] [] [] t139258 = true := by
  decide +kernel
def t139257 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t139257_ok : checkTreeNode 12 85 12 [1,9,0,5,3,0,0,7,0,4,2] [11] [] t139257 = true := by
  decide +kernel
def t139256 : CertTree := (.branch false t173436 [(2,t173437),(5,t173438),(7,t173439)])
theorem t139256_ok : checkTreeNode 12 85 12 [1,10,0,5,3,0,7,0,9,4,2] [] [] t139256 = true := by
  dsimp only [t139256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173436_ok,t173437_ok,t173438_ok,t173439_ok]
  decide +kernel
def t139255 : CertTree := (.branch false t173432 [(2,t173433),(5,t173434),(7,t173435)])
theorem t139255_ok : checkTreeNode 12 85 12 [1,9,0,5,3,0,7,0,11,4,2] [] [] t139255 = true := by
  dsimp only [t139255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173432_ok,t173433_ok,t173434_ok,t173435_ok]
  decide +kernel
def t139254 : CertTree := (.branch false t173428 [(2,t173429),(5,t173430),(8,t173431)])
theorem t139254_ok : checkTreeNode 12 85 12 [1,9,0,5,3,0,7,11,0,4,2] [] [] t139254 = true := by
  dsimp only [t139254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173428_ok,t173429_ok,t173430_ok,t173431_ok]
  decide +kernel
def t139253 : CertTree := (.branch false t173424 [(2,t173425),(7,t173426),(8,t173427)])
theorem t139253_ok : checkTreeNode 12 85 12 [1,9,0,5,3,11,7,0,0,4,2] [] [] t139253 = true := by
  dsimp only [t139253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173424_ok,t173425_ok,t173426_ok,t173427_ok]
  decide +kernel
def t139252 : CertTree := (.dual 9 [(1,p 0x175ca41c89062873103186)] [])
theorem t139252_ok : checkTreeNode 12 85 12 [1,9,11,5,3,0,7,0,0,4,2] [] [] t139252 = true := by
  decide +kernel
def t139251 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t139251_ok : checkTreeNode 12 85 12 [1,9,0,5,3,0,7,0,0,4,2] [11] [] t139251 = true := by
  decide +kernel
def t100628 : CertTree := (.conflictDup 3 6 7 9)
theorem t100628_ok : checkTreeNode 12 85 11 [1,0,0,9,3,5,0,7,10,4,2] [] [] t100628 = true := by
  decide +kernel
def t100627 : CertTree := (.conflictDup 3 6 6 8)
theorem t100627_ok : checkTreeNode 12 85 11 [1,0,0,9,3,5,10,7,0,4,2] [] [] t100627 = true := by
  decide +kernel
def t100626 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t100626_ok : checkTreeNode 12 85 11 [1,0,10,9,3,5,0,7,0,4,2] [] [] t100626 = true := by
  decide +kernel
def t100625 : CertTree := (.advance 0 2 t139294)
theorem t100625_ok : checkTreeNode 12 85 11 [1,10,0,9,3,5,0,7,0,4,2] [] [] t100625 = true := by
  dsimp only [t100625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139294_ok]
  decide +kernel
def t100624 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t100624_ok : checkTreeNode 12 85 11 [1,0,0,9,3,5,0,7,0,4,2] [10] [] t100624 = true := by
  decide +kernel
def t100623 : CertTree := (.dual 5 [(1,p 0x1120e60e728d14830e1882)] [])
theorem t100623_ok : checkTreeNode 12 85 11 [1,0,9,0,3,5,0,7,10,4,2] [] [] t100623 = true := by
  decide +kernel
def t100622 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t100622_ok : checkTreeNode 12 85 11 [1,0,9,0,3,5,10,7,0,4,2] [] [] t100622 = true := by
  decide +kernel
def t100621 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t100621_ok : checkTreeNode 12 85 11 [1,0,9,10,3,5,0,7,0,4,2] [] [] t100621 = true := by
  decide +kernel
def t100620 : CertTree := (.advance 0 2 t139293)
theorem t100620_ok : checkTreeNode 12 85 11 [1,10,9,0,3,5,0,7,0,4,2] [] [] t100620 = true := by
  dsimp only [t100620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139293_ok]
  decide +kernel
def t100619 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100619_ok : checkTreeNode 12 85 11 [1,0,9,0,3,5,0,7,0,4,2] [10] [] t100619 = true := by
  decide +kernel
def t100618 : CertTree := (.branch false t139288 [(2,t139289),(3,t139290),(6,t139291),(8,t139292)])
theorem t100618_ok : checkTreeNode 12 85 11 [1,9,0,0,3,5,0,7,0,4,2] [] [] t100618 = true := by
  dsimp only [t100618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139288_ok,t139289_ok,t139290_ok,t139291_ok,t139292_ok]
  decide +kernel
def t100617 : CertTree := (.dual 10005 [(417,p 0x2e5a0e2d061682911c831a3082),(277,p 0x10840d10830a1082),(2639,p 0x421010840a1082)] [])
theorem t100617_ok : checkTreeNode 12 85 11 [1,0,9,0,3,5,7,0,10,4,2] [] [] t100617 = true := by
  decide +kernel
def t100616 : CertTree := (.dual 10006 [(267,p 0x5cb4a05a4e2d2616929120831e3882),(400,p 0x5cb4a05a4e2d261692911c83162882),(1800,p 0xa1082)] [])
theorem t100616_ok : checkTreeNode 12 85 11 [1,0,9,0,3,5,7,10,0,4,2] [] [] t100616 = true := by
  decide +kernel
def t100615 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t100615_ok : checkTreeNode 12 85 11 [1,0,9,10,3,5,7,0,0,4,2] [] [] t100615 = true := by
  decide +kernel
def t100614 : CertTree := (.advance 0 2 t139287)
theorem t100614_ok : checkTreeNode 12 85 11 [1,10,9,0,3,5,7,0,0,4,2] [] [] t100614 = true := by
  dsimp only [t100614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139287_ok]
  decide +kernel
def t100613 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t100613_ok : checkTreeNode 12 85 11 [1,0,9,0,3,5,7,0,0,4,2] [10] [] t100613 = true := by
  decide +kernel
def t100612 : CertTree := (.branch false t139283 [(1,t139284),(3,t139285),(6,t139286)])
theorem t100612_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,0,10,9,4,2] [] [] t100612 = true := by
  dsimp only [t100612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139283_ok,t139284_ok,t139285_ok,t139286_ok]
  decide +kernel
def t100611 : CertTree := (.conflictDup 5 7 8 11)
theorem t100611_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,10,0,9,4,2] [] [] t100611 = true := by
  decide +kernel
def t100610 : CertTree := (.conflictDup 3 5 8 10)
theorem t100610_ok : checkTreeNode 12 85 11 [1,0,7,10,3,5,0,0,9,4,2] [] [] t100610 = true := by
  decide +kernel
def t100609 : CertTree := (.advance 0 2 t139282)
theorem t100609_ok : checkTreeNode 12 85 11 [1,10,7,0,3,5,0,0,9,4,2] [] [] t100609 = true := by
  dsimp only [t100609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139282_ok]
  decide +kernel
def t100608 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t100608_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,0,0,9,4,2] [10] [] t100608 = true := by
  decide +kernel
def t100607 : CertTree := (.branch false t139278 [(1,t139279),(3,t139280),(6,t139281)])
theorem t100607_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,0,9,10,4,2] [] [] t100607 = true := by
  dsimp only [t100607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139278_ok,t139279_ok,t139280_ok,t139281_ok]
  decide +kernel
def t100606 : CertTree := (.branch false t139274 [(1,t139275),(3,t139276),(8,t139277)])
theorem t100606_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,10,9,0,4,2] [] [] t100606 = true := by
  dsimp only [t100606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139274_ok,t139275_ok,t139276_ok,t139277_ok]
  decide +kernel
def t100605 : CertTree := (.dual 10000 [(208,p 0x5cb4a0b92730939441c820e31a3082),(105,p 0x5cb4a0992730839441c81ce31a3082),(1145,p 0x172d282241cc1ce5122082)] [])
theorem t100605_ok : checkTreeNode 12 85 11 [1,0,7,10,3,5,0,9,0,4,2] [] [] t100605 = true := by
  decide +kernel
def t100604 : CertTree := (.advance 0 2 t139273)
theorem t100604_ok : checkTreeNode 12 85 11 [1,10,7,0,3,5,0,9,0,4,2] [] [] t100604 = true := by
  dsimp only [t100604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139273_ok]
  decide +kernel
def t100603 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t100603_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,0,9,0,4,2] [10] [] t100603 = true := by
  decide +kernel
def t100602 : CertTree := (.conflictDup 5 7 8 10)
theorem t100602_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,9,0,10,4,2] [] [] t100602 = true := by
  decide +kernel
def t100601 : CertTree := (.branch false t139269 [(1,t139270),(3,t139271),(8,t139272)])
theorem t100601_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,9,10,0,4,2] [] [] t100601 = true := by
  dsimp only [t100601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139269_ok,t139270_ok,t139271_ok,t139272_ok]
  decide +kernel
def t100600 : CertTree := (.conflictDup 2 4 4 7)
theorem t100600_ok : checkTreeNode 12 85 11 [1,0,7,10,3,5,9,0,0,4,2] [] [] t100600 = true := by
  decide +kernel
def t100599 : CertTree := (.conflictDup 1 3 4 7)
theorem t100599_ok : checkTreeNode 12 85 11 [1,10,7,0,3,5,9,0,0,4,2] [] [] t100599 = true := by
  decide +kernel
def t100598 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t100598_ok : checkTreeNode 12 85 11 [1,0,7,0,3,5,9,0,0,4,2] [10] [] t100598 = true := by
  decide +kernel
def t100597 : CertTree := (.branch false t139264 [(3,t139265),(6,t139266),(7,t139267),(8,t139268)])
theorem t100597_ok : checkTreeNode 12 85 11 [1,9,7,0,3,5,0,0,0,4,2] [] [] t100597 = true := by
  dsimp only [t100597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139264_ok,t139265_ok,t139266_ok,t139267_ok,t139268_ok]
  decide +kernel
def t100596 : CertTree := (.dual 10003 [(526,p 0x99062883106962882),(527,p 0x89062873105962882)] [])
theorem t100596_ok : checkTreeNode 12 85 11 [1,0,0,5,3,0,10,7,9,4,2] [] [] t100596 = true := by
  decide +kernel
def t100595 : CertTree := (.conflictDup 4 6 8 10)
theorem t100595_ok : checkTreeNode 12 85 11 [1,0,0,5,3,10,0,7,9,4,2] [] [] t100595 = true := by
  decide +kernel
def t100594 : CertTree := (.conflictDup 2 4 8 11)
theorem t100594_ok : checkTreeNode 12 85 11 [1,0,10,5,3,0,0,7,9,4,2] [] [] t100594 = true := by
  decide +kernel
def t100593 : CertTree := (.advance 0 2 t139263)
theorem t100593_ok : checkTreeNode 12 85 11 [1,10,0,5,3,0,0,7,9,4,2] [] [] t100593 = true := by
  dsimp only [t100593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139263_ok]
  decide +kernel
def t100592 : CertTree := (.dual 48 [(2,p 0x2e99062873106962882),(1,p 0x2688e62863105922082),(2,p 0x2288e62863104922082),(3,p 0x113c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t100592_ok : checkTreeNode 12 85 11 [1,0,0,5,3,0,0,7,9,4,2] [10] [] t100592 = true := by
  decide +kernel
def t100591 : CertTree := (.conflictDup 3 6 7 9)
theorem t100591_ok : checkTreeNode 12 85 11 [1,0,0,5,3,9,0,7,10,4,2] [] [] t100591 = true := by
  decide +kernel
def t100590 : CertTree := (.conflictDup 3 6 6 8)
theorem t100590_ok : checkTreeNode 12 85 11 [1,0,0,5,3,9,10,7,0,4,2] [] [] t100590 = true := by
  decide +kernel
def t100589 : CertTree := (.dual 10000 [(208,p 0x5cb4a0b92730939441c820e31a3082),(105,p 0x5cb4a0992730839441c81ce31a3082),(1145,p 0x172d282241cc1ce5122082)] [])
theorem t100589_ok : checkTreeNode 12 85 11 [1,0,10,5,3,9,0,7,0,4,2] [] [] t100589 = true := by
  decide +kernel
def t100588 : CertTree := (.advance 0 2 t139262)
theorem t100588_ok : checkTreeNode 12 85 11 [1,10,0,5,3,9,0,7,0,4,2] [] [] t100588 = true := by
  dsimp only [t100588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139262_ok]
  decide +kernel
def t100587 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t100587_ok : checkTreeNode 12 85 11 [1,0,0,5,3,9,0,7,0,4,2] [10] [] t100587 = true := by
  decide +kernel
def t100586 : CertTree := (.branch false t139257 [(2,t139258),(5,t139259),(6,t139260),(8,t139261)])
theorem t100586_ok : checkTreeNode 12 85 11 [1,9,0,5,3,0,0,7,0,4,2] [] [] t100586 = true := by
  dsimp only [t100586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139257_ok,t139258_ok,t139259_ok,t139260_ok,t139261_ok]
  decide +kernel
def t100585 : CertTree := (.dual 10003 [(526,p 0x99062883106962882),(527,p 0x89062873105962882)] [])
theorem t100585_ok : checkTreeNode 12 85 11 [1,0,0,5,3,0,7,10,9,4,2] [] [] t100585 = true := by
  decide +kernel
def t100584 : CertTree := (.conflictDup 4 6 8 10)
theorem t100584_ok : checkTreeNode 12 85 11 [1,0,0,5,3,10,7,0,9,4,2] [] [] t100584 = true := by
  decide +kernel
def t100583 : CertTree := (.conflictDup 2 4 8 11)
theorem t100583_ok : checkTreeNode 12 85 11 [1,0,10,5,3,0,7,0,9,4,2] [] [] t100583 = true := by
  decide +kernel
def t100582 : CertTree := (.advance 0 2 t139256)
theorem t100582_ok : checkTreeNode 12 85 11 [1,10,0,5,3,0,7,0,9,4,2] [] [] t100582 = true := by
  dsimp only [t100582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139256_ok]
  decide +kernel
def t100581 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t100581_ok : checkTreeNode 12 85 11 [1,0,0,5,3,0,7,0,9,4,2] [10] [] t100581 = true := by
  decide +kernel
def t100580 : CertTree := (.branch false t139251 [(2,t139252),(5,t139253),(7,t139254),(8,t139255)])
theorem t100580_ok : checkTreeNode 12 85 11 [1,9,0,5,3,0,7,0,0,4,2] [] [] t100580 = true := by
  dsimp only [t100580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139251_ok,t139252_ok,t139253_ok,t139254_ok,t139255_ok]
  decide +kernel
def t62741 : CertTree := (.dual 5 [(1,p 0x2241cc1ce51a58e1882)] [])
theorem t62741_ok : checkTreeNode 12 85 10 [1,0,0,0,3,5,0,7,9,4,2] [] [] t62741 = true := by
  decide +kernel
def t62740 : CertTree := (.dual 9999 [(597,p 0xb96940b49c5a4c2d252289a3082),(149,p 0x2e5a5025271a38e1882),(1194,p 0x38a1082)] [])
theorem t62740_ok : checkTreeNode 12 85 10 [1,0,0,0,3,5,9,7,0,4,2] [] [] t62740 = true := by
  decide +kernel
def t62739 : CertTree := (.branch false t100624 [(1,t100625),(2,t100626),(6,t100627),(8,t100628)])
theorem t62739_ok : checkTreeNode 12 85 10 [1,0,0,9,3,5,0,7,0,4,2] [] [] t62739 = true := by
  dsimp only [t62739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100624_ok,t100625_ok,t100626_ok,t100627_ok,t100628_ok]
  decide +kernel
def t62738 : CertTree := (.branch false t100619 [(1,t100620),(3,t100621),(6,t100622),(8,t100623)])
theorem t62738_ok : checkTreeNode 12 85 10 [1,0,9,0,3,5,0,7,0,4,2] [] [] t62738 = true := by
  dsimp only [t62738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100619_ok,t100620_ok,t100621_ok,t100622_ok,t100623_ok]
  decide +kernel
def t62737 : CertTree := (.advance 0 2 t100618)
theorem t62737_ok : checkTreeNode 12 85 10 [1,9,0,0,3,5,0,7,0,4,2] [] [] t62737 = true := by
  dsimp only [t62737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100618_ok]
  decide +kernel
def t62736 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t62736_ok : checkTreeNode 12 85 10 [1,0,0,0,3,5,0,7,0,4,2] [9] [] t62736 = true := by
  decide +kernel
def t62735 : CertTree := (.conflictDup 4 7 8 11)
theorem t62735_ok : checkTreeNode 12 85 10 [1,0,0,0,3,5,7,0,9,4,2] [] [] t62735 = true := by
  decide +kernel
def t62734 : CertTree := (.dual 10000 [(381,p 0xb96940b49c5a4c2d252289e3882),(95,p 0xb96940b49c5a4c2d25227962882),(953,p 0x2d291638e1882)] [])
theorem t62734_ok : checkTreeNode 12 85 10 [1,0,0,0,3,5,7,9,0,4,2] [] [] t62734 = true := by
  decide +kernel
def t62733 : CertTree := (.conflictDup 3 5 5 7)
theorem t62733_ok : checkTreeNode 12 85 10 [1,0,0,9,3,5,7,0,0,4,2] [] [] t62733 = true := by
  decide +kernel
def t62732 : CertTree := (.branch false t100613 [(1,t100614),(3,t100615),(7,t100616),(8,t100617)])
theorem t62732_ok : checkTreeNode 12 85 10 [1,0,9,0,3,5,7,0,0,4,2] [] [] t62732 = true := by
  dsimp only [t62732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100613_ok,t100614_ok,t100615_ok,t100616_ok,t100617_ok]
  decide +kernel
def t62731 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t62731_ok : checkTreeNode 12 85 10 [1,9,0,0,3,5,7,0,0,4,2] [] [] t62731 = true := by
  decide +kernel
def t62730 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t62730_ok : checkTreeNode 12 85 10 [1,0,0,0,3,5,7,0,0,4,2] [9] [] t62730 = true := by
  decide +kernel
def t62729 : CertTree := (.branch false t100608 [(1,t100609),(3,t100610),(6,t100611),(7,t100612)])
theorem t62729_ok : checkTreeNode 12 85 10 [1,0,7,0,3,5,0,0,9,4,2] [] [] t62729 = true := by
  dsimp only [t62729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100608_ok,t100609_ok,t100610_ok,t100611_ok,t100612_ok]
  decide +kernel
def t62728 : CertTree := (.branch false t100603 [(1,t100604),(3,t100605),(6,t100606),(8,t100607)])
theorem t62728_ok : checkTreeNode 12 85 10 [1,0,7,0,3,5,0,9,0,4,2] [] [] t62728 = true := by
  dsimp only [t62728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100603_ok,t100604_ok,t100605_ok,t100606_ok,t100607_ok]
  decide +kernel
def t62727 : CertTree := (.branch false t100598 [(1,t100599),(3,t100600),(7,t100601),(8,t100602)])
theorem t62727_ok : checkTreeNode 12 85 10 [1,0,7,0,3,5,9,0,0,4,2] [] [] t62727 = true := by
  dsimp only [t62727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100598_ok,t100599_ok,t100600_ok,t100601_ok,t100602_ok]
  decide +kernel
def t62726 : CertTree := (.dual 10000 [(769,p 0x2eba641cc20e5122082),(385,p 0x2eba241cc1ce5122082),(384,p 0x2e8a241cc1ce50e1882),(385,p 0x1744f1ce60e1882)] [])
theorem t62726_ok : checkTreeNode 12 85 10 [1,0,7,9,3,5,0,0,0,4,2] [] [] t62726 = true := by
  decide +kernel
def t62725 : CertTree := (.advance 0 2 t100597)
theorem t62725_ok : checkTreeNode 12 85 10 [1,9,7,0,3,5,0,0,0,4,2] [] [] t62725 = true := by
  dsimp only [t62725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100597_ok]
  decide +kernel
def t62724 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t62724_ok : checkTreeNode 12 85 10 [1,0,7,0,3,5,0,0,0,4,2] [9] [] t62724 = true := by
  decide +kernel
def t62723 : CertTree := (.branch false t100592 [(1,t100593),(2,t100594),(5,t100595),(6,t100596)])
theorem t62723_ok : checkTreeNode 12 85 10 [1,0,0,5,3,0,0,7,9,4,2] [] [] t62723 = true := by
  dsimp only [t62723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100592_ok,t100593_ok,t100594_ok,t100595_ok,t100596_ok]
  decide +kernel
def t62722 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882)] [])
theorem t62722_ok : checkTreeNode 12 85 10 [1,0,0,5,3,0,9,7,0,4,2] [] [] t62722 = true := by
  decide +kernel
def t62721 : CertTree := (.branch false t100587 [(1,t100588),(2,t100589),(6,t100590),(8,t100591)])
theorem t62721_ok : checkTreeNode 12 85 10 [1,0,0,5,3,9,0,7,0,4,2] [] [] t62721 = true := by
  dsimp only [t62721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100587_ok,t100588_ok,t100589_ok,t100590_ok,t100591_ok]
  decide +kernel
def t62720 : CertTree := (.dual 10001 [(536,p 0xb9694174c8314398818c3162882),(357,p 0xb969413448314398818c3162882),(357,p 0x5cb4a089e318a18c4162882)] [])
theorem t62720_ok : checkTreeNode 12 85 10 [1,0,9,5,3,0,0,7,0,4,2] [] [] t62720 = true := by
  decide +kernel
def t62719 : CertTree := (.advance 0 2 t100586)
theorem t62719_ok : checkTreeNode 12 85 10 [1,9,0,5,3,0,0,7,0,4,2] [] [] t62719 = true := by
  dsimp only [t62719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100586_ok]
  decide +kernel
def t62718 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t62718_ok : checkTreeNode 12 85 10 [1,0,0,5,3,0,0,7,0,4,2] [9] [] t62718 = true := by
  decide +kernel
def t62717 : CertTree := (.branch false t100581 [(1,t100582),(2,t100583),(5,t100584),(7,t100585)])
theorem t62717_ok : checkTreeNode 12 85 10 [1,0,0,5,3,0,7,0,9,4,2] [] [] t62717 = true := by
  dsimp only [t62717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100581_ok,t100582_ok,t100583_ok,t100584_ok,t100585_ok]
  decide +kernel
def t62716 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882)] [])
theorem t62716_ok : checkTreeNode 12 85 10 [1,0,0,5,3,0,7,9,0,4,2] [] [] t62716 = true := by
  decide +kernel
def t62715 : CertTree := (.dual 10004 [(667,p 0xbae5a0e250610828841079a3082),(222,p 0x1744841c48a1082),(667,p 0x1744841c38a1082),(222,p 0x5c842038a1082)] [])
theorem t62715_ok : checkTreeNode 12 85 10 [1,0,0,5,3,9,7,0,0,4,2] [] [] t62715 = true := by
  decide +kernel
def t62714 : CertTree := (.dual 9998 [(143,p 0xbae5a0e4c831441881cc31a3082),(71,p 0xbae5a0e4c8314398818c3162882),(143,p 0xbae520e448314398818c3162882),(714,p 0xbae520e3c7314398818c3162882),(143,p 0xbae4a0e3c7314398818c3162882)] [])
theorem t62714_ok : checkTreeNode 12 85 10 [1,0,9,5,3,0,7,0,0,4,2] [] [] t62714 = true := by
  decide +kernel
def t62713 : CertTree := (.advance 0 2 t100580)
theorem t62713_ok : checkTreeNode 12 85 10 [1,9,0,5,3,0,7,0,0,4,2] [] [] t62713 = true := by
  dsimp only [t62713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100580_ok]
  decide +kernel
def t62712 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t62712_ok : checkTreeNode 12 85 10 [1,0,0,5,3,0,7,0,0,4,2] [9] [] t62712 = true := by
  decide +kernel
def t33428 : CertTree := (.branch false t62736 [(1,t62737),(2,t62738),(3,t62739),(6,t62740),(8,t62741)])
theorem t33428_ok : checkTreeNode 12 85 9 [1,0,0,0,3,5,0,7,0,4,2] [] [] t33428 = true := by
  dsimp only [t33428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62736_ok,t62737_ok,t62738_ok,t62739_ok,t62740_ok,t62741_ok]
  decide +kernel
def t33427 : CertTree := (.branch false t62730 [(1,t62731),(2,t62732),(3,t62733),(7,t62734),(8,t62735)])
theorem t33427_ok : checkTreeNode 12 85 9 [1,0,0,0,3,5,7,0,0,4,2] [] [] t33427 = true := by
  dsimp only [t33427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62730_ok,t62731_ok,t62732_ok,t62733_ok,t62734_ok,t62735_ok]
  decide +kernel
def t33426 : CertTree := (.branch false t62724 [(1,t62725),(3,t62726),(6,t62727),(7,t62728),(8,t62729)])
theorem t33426_ok : checkTreeNode 12 85 9 [1,0,7,0,3,5,0,0,0,4,2] [] [] t33426 = true := by
  dsimp only [t33426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62724_ok,t62725_ok,t62726_ok,t62727_ok,t62728_ok,t62729_ok]
  decide +kernel
def t33425 : CertTree := (.branch false t62718 [(1,t62719),(2,t62720),(5,t62721),(6,t62722),(8,t62723)])
theorem t33425_ok : checkTreeNode 12 85 9 [1,0,0,5,3,0,0,7,0,4,2] [] [] t33425 = true := by
  dsimp only [t33425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62718_ok,t62719_ok,t62720_ok,t62721_ok,t62722_ok,t62723_ok]
  decide +kernel
def t33424 : CertTree := (.branch false t62712 [(1,t62713),(2,t62714),(5,t62715),(7,t62716),(8,t62717)])
theorem t33424_ok : checkTreeNode 12 85 9 [1,0,0,5,3,0,7,0,0,4,2] [] [] t33424 = true := by
  dsimp only [t33424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62712_ok,t62713_ok,t62714_ok,t62715_ok,t62716_ok,t62717_ok]
  decide +kernel
def t16815 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce51a58e1882),(1666,p 0x44f1ce61238a1082)] [])
theorem t16815_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,0,7,4,2] [] [] t16815 = true := by
  decide +kernel
def t16814 : CertTree := (.advance 4 6 t33428)
theorem t16814_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,7,0,4,2] [] [] t16814 = true := by
  dsimp only [t16814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33428_ok]
  decide +kernel
def t16813 : CertTree := (.advance 4 6 t33427)
theorem t16813_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,7,0,0,4,2] [] [] t16813 = true := by
  dsimp only [t16813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33427_ok]
  decide +kernel
def t16812 : CertTree := (.dual 10000 [(556,p 0x175d120e61072873906922082),(555,p 0x175d120e610728739068e1882),(1111,p 0x1544739c38a1082),(1111,p 0x1344739c38a1082)] [])
theorem t16812_ok : checkTreeNode 12 85 8 [1,0,0,7,3,5,0,0,0,4,2] [] [] t16812 = true := by
  decide +kernel
def t16811 : CertTree := (.advance 4 6 t33426)
theorem t16811_ok : checkTreeNode 12 85 8 [1,0,7,0,3,5,0,0,0,4,2] [] [] t16811 = true := by
  dsimp only [t16811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33426_ok]
  decide +kernel
def t16810 : CertTree := (.conflictDup 0 2 4 6)
theorem t16810_ok : checkTreeNode 12 85 8 [1,7,0,0,3,5,0,0,0,4,2] [] [] t16810 = true := by
  decide +kernel
def t16809 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t16809_ok : checkTreeNode 12 85 8 [1,0,0,0,3,5,0,0,0,4,2] [7] [] t16809 = true := by
  decide +kernel
def t16808 : CertTree := (.dual 10000 [(455,p 0xbae89062873106962882),(454,p 0xbae88e62873106962882),(909,p 0x44f34631438a1082),(455,p 0x44f18c60a1082)] [])
theorem t16808_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,0,0,7,4,2] [] [] t16808 = true := by
  decide +kernel
def t16807 : CertTree := (.advance 3 5 t33425)
theorem t16807_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,0,7,0,4,2] [] [] t16807 = true := by
  dsimp only [t16807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33425_ok]
  decide +kernel
def t16806 : CertTree := (.advance 3 5 t33424)
theorem t16806_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,7,0,0,4,2] [] [] t16806 = true := by
  dsimp only [t16806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33424_ok]
  decide +kernel
def t16805 : CertTree := (.dual 10000 [(625,p 0x175d724e610728839079a3082),(937,p 0x1744739c38a1082),(938,p 0x1344739c38a1082),(625,p 0x4210)] [])
theorem t16805_ok : checkTreeNode 12 85 8 [1,0,0,5,3,7,0,0,0,4,2] [] [] t16805 = true := by
  decide +kernel
def t16804 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t16804_ok : checkTreeNode 12 85 8 [1,0,7,5,3,0,0,0,0,4,2] [] [] t16804 = true := by
  decide +kernel
def t16803 : CertTree := (.conflictDup 0 2 3 5)
theorem t16803_ok : checkTreeNode 12 85 8 [1,7,0,5,3,0,0,0,0,4,2] [] [] t16803 = true := by
  decide +kernel
def t16802 : CertTree := (.dual 48 [(2,p 0x2ebae99062873106962882),(1,p 0x2eba688e62863105922082),(2,p 0x2eba288e62863104922082),(3,p 0x174513c631438e1882),(1,p 0x44f18c60a1082)] [])
theorem t16802_ok : checkTreeNode 12 85 8 [1,0,0,5,3,0,0,0,0,4,2] [7] [] t16802 = true := by
  decide +kernel
def t7815 : CertTree := (.branch false t16809 [(1,t16810),(2,t16811),(3,t16812),(6,t16813),(7,t16814),(8,t16815)])
theorem t7815_ok : checkTreeNode 12 85 7 [1,0,0,0,3,5,0,0,0,4,2] [] [] t7815 = true := by
  dsimp only [t7815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16809_ok,t16810_ok,t16811_ok,t16812_ok,t16813_ok,t16814_ok,t16815_ok]
  decide +kernel
def t7814 : CertTree := (.branch false t16802 [(1,t16803),(2,t16804),(5,t16805),(6,t16806),(7,t16807),(8,t16808)])
theorem t7814_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,0,0,0,4,2] [] [] t7814 = true := by
  dsimp only [t7814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16802_ok,t16803_ok,t16804_ok,t16805_ok,t16806_ok,t16807_ok,t16808_ok]
  decide +kernel
def t3006 : CertTree := (.advance 9 11 t7815)
theorem t3006_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,0,0,0,4,2] [] [] t3006 = true := by
  dsimp only [t3006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7815_ok]
  decide +kernel
def t3005 : CertTree := (.advance 9 11 t7814)
theorem t3005_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,0,0,0,4,2] [] [] t3005 = true := by
  dsimp only [t3005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7814_ok]
  decide +kernel
end Pure12L85
