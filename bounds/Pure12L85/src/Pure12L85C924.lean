import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189637 : CertTree := (.conflictDup 3 5 8 11)
theorem t189637_ok : checkTreeNode 12 85 14 [1,5,0,12,8,10,9,2,13,3,4] [] [] t189637 = true := by
  decide +kernel
def t189636 : CertTree := (.conflictDup 0 3 5 7)
theorem t189636_ok : checkTreeNode 12 85 14 [1,5,13,12,8,10,9,2,0,3,4] [] [] t189636 = true := by
  decide +kernel
def t189635 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189635_ok : checkTreeNode 12 85 14 [1,5,0,12,8,10,9,2,0,3,4] [13] [] t189635 = true := by
  decide +kernel
def t189634 : CertTree := (.conflictDup 4 6 8 11)
theorem t189634_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,9,2,13,3,4] [] [] t189634 = true := by
  decide +kernel
def t189633 : CertTree := (.conflictDup 2 4 5 8)
theorem t189633_ok : checkTreeNode 12 85 14 [1,5,13,10,8,12,9,2,0,3,4] [] [] t189633 = true := by
  decide +kernel
def t189632 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189632_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,9,2,0,3,4] [13] [] t189632 = true := by
  decide +kernel
def t189631 : CertTree := (.conflictDup 4 6 8 11)
theorem t189631_ok : checkTreeNode 12 85 14 [1,5,10,0,8,12,9,2,13,3,4] [] [] t189631 = true := by
  decide +kernel
def t189630 : CertTree := (.conflictDup 2 4 5 8)
theorem t189630_ok : checkTreeNode 12 85 14 [1,5,10,13,8,12,9,2,0,3,4] [] [] t189630 = true := by
  decide +kernel
def t189629 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189629_ok : checkTreeNode 12 85 14 [1,5,10,0,8,12,9,2,0,3,4] [13] [] t189629 = true := by
  decide +kernel
def t189628 : CertTree := (.conflictDup 3 5 8 11)
theorem t189628_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,9,2,13,3,4] [] [] t189628 = true := by
  decide +kernel
def t189627 : CertTree := (.conflictDup 2 4 5 7)
theorem t189627_ok : checkTreeNode 12 85 14 [1,5,10,12,8,13,9,2,0,3,4] [] [] t189627 = true := by
  decide +kernel
def t189626 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189626_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,9,2,0,3,4] [13] [] t189626 = true := by
  decide +kernel
def t189625 : CertTree := (.conflictDup 3 6 6 10)
theorem t189625_ok : checkTreeNode 12 85 14 [1,5,0,9,8,11,10,2,13,3,4] [] [] t189625 = true := by
  decide +kernel
def t189624 : CertTree := (.conflictDup 0 3 4 6)
theorem t189624_ok : checkTreeNode 12 85 14 [1,5,13,9,8,11,10,2,0,3,4] [] [] t189624 = true := by
  decide +kernel
def t189623 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189623_ok : checkTreeNode 12 85 14 [1,5,0,9,8,11,10,2,0,3,4] [13] [] t189623 = true := by
  decide +kernel
def t189622 : CertTree := (.conflictDup 0 3 7 9)
theorem t189622_ok : checkTreeNode 12 85 14 [1,5,9,0,8,11,10,2,13,3,4] [] [] t189622 = true := by
  decide +kernel
def t189621 : CertTree := (.conflictDup 3 5 5 7)
theorem t189621_ok : checkTreeNode 12 85 14 [1,5,9,13,8,11,10,2,0,3,4] [] [] t189621 = true := by
  decide +kernel
def t189620 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189620_ok : checkTreeNode 12 85 14 [1,5,9,0,8,11,10,2,0,3,4] [13] [] t189620 = true := by
  decide +kernel
def t189619 : CertTree := (.conflictDup 2 4 8 11)
theorem t189619_ok : checkTreeNode 12 85 14 [1,5,9,11,8,0,10,2,13,3,4] [] [] t189619 = true := by
  decide +kernel
def t189618 : CertTree := (.conflictDup 1 4 5 8)
theorem t189618_ok : checkTreeNode 12 85 14 [1,5,9,11,8,13,10,2,0,3,4] [] [] t189618 = true := by
  decide +kernel
def t189617 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189617_ok : checkTreeNode 12 85 14 [1,5,9,11,8,0,10,2,0,3,4] [13] [] t189617 = true := by
  decide +kernel
def t189616 : CertTree := (.conflictDup 3 5 8 11)
theorem t189616_ok : checkTreeNode 12 85 14 [1,5,0,8,12,10,9,2,13,3,4] [] [] t189616 = true := by
  decide +kernel
def t189615 : CertTree := (.conflictDup 2 4 5 8)
theorem t189615_ok : checkTreeNode 12 85 14 [1,5,13,8,12,10,9,2,0,3,4] [] [] t189615 = true := by
  decide +kernel
def t189614 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189614_ok : checkTreeNode 12 85 14 [1,5,0,8,12,10,9,2,0,3,4] [13] [] t189614 = true := by
  decide +kernel
def t189613 : CertTree := (.conflictDup 2 4 8 11)
theorem t189613_ok : checkTreeNode 12 85 14 [1,5,12,8,0,10,9,2,13,3,4] [] [] t189613 = true := by
  decide +kernel
def t189612 : CertTree := (.conflictDup 3 5 5 8)
theorem t189612_ok : checkTreeNode 12 85 14 [1,5,12,8,13,10,9,2,0,3,4] [] [] t189612 = true := by
  decide +kernel
def t189611 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t189611_ok : checkTreeNode 12 85 14 [1,5,12,8,0,10,9,2,0,3,4] [13] [] t189611 = true := by
  decide +kernel
def t189610 : CertTree := (.conflictDup 4 6 7 11)
theorem t189610_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,9,2,13,3,4] [] [] t189610 = true := by
  decide +kernel
def t189609 : CertTree := (.conflictDup 2 4 5 7)
theorem t189609_ok : checkTreeNode 12 85 14 [1,5,13,8,10,12,9,2,0,3,4] [] [] t189609 = true := by
  decide +kernel
def t189608 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189608_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,9,2,0,3,4] [13] [] t189608 = true := by
  decide +kernel
def t189607 : CertTree := (.conflictDup 4 6 8 11)
theorem t189607_ok : checkTreeNode 12 85 14 [1,5,0,8,9,11,10,2,13,3,4] [] [] t189607 = true := by
  decide +kernel
def t189606 : CertTree := (.conflictDup 2 4 5 7)
theorem t189606_ok : checkTreeNode 12 85 14 [1,5,13,8,9,11,10,2,0,3,4] [] [] t189606 = true := by
  decide +kernel
def t189605 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189605_ok : checkTreeNode 12 85 14 [1,5,0,8,9,11,10,2,0,3,4] [13] [] t189605 = true := by
  decide +kernel
def t189604 : CertTree := (.conflictDup 1 4 7 11)
theorem t189604_ok : checkTreeNode 12 85 14 [1,5,9,8,11,0,10,2,13,3,4] [] [] t189604 = true := by
  decide +kernel
def t189603 : CertTree := (.conflictDup 0 4 5 7)
theorem t189603_ok : checkTreeNode 12 85 14 [1,5,9,8,11,13,10,2,0,3,4] [] [] t189603 = true := by
  decide +kernel
def t189602 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189602_ok : checkTreeNode 12 85 14 [1,5,9,8,11,0,10,2,0,3,4] [13] [] t189602 = true := by
  decide +kernel
def t163349 : CertTree := (.conflictDup 5 7 8 11)
theorem t163349_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,9,2,12,3,4] [] [] t163349 = true := by
  decide +kernel
def t163348 : CertTree := (.branch false t189635 [(2,t189636),(8,t189637)])
theorem t163348_ok : checkTreeNode 12 85 13 [1,5,0,12,8,10,9,2,0,3,4] [] [] t163348 = true := by
  dsimp only [t163348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189635_ok,t189636_ok,t189637_ok]
  decide +kernel
def t163347 : CertTree := (.conflictDup 0 3 4 6)
theorem t163347_ok : checkTreeNode 12 85 13 [1,5,12,0,8,10,9,2,0,3,4] [] [] t163347 = true := by
  decide +kernel
def t163346 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t163346_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,9,2,0,3,4] [12] [] t163346 = true := by
  decide +kernel
def t163345 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t163345_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,9,2,12,3,4] [] [] t163345 = true := by
  decide +kernel
def t163344 : CertTree := (.branch false t189632 [(2,t189633),(8,t189634)])
theorem t163344_ok : checkTreeNode 12 85 13 [1,5,0,10,8,12,9,2,0,3,4] [] [] t163344 = true := by
  dsimp only [t163344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189632_ok,t189633_ok,t189634_ok]
  decide +kernel
def t163343 : CertTree := (.conflictDup 0 3 3 5)
theorem t163343_ok : checkTreeNode 12 85 13 [1,5,12,10,8,0,9,2,0,3,4] [] [] t163343 = true := by
  decide +kernel
def t163342 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163342_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,9,2,0,3,4] [12] [] t163342 = true := by
  decide +kernel
def t163341 : CertTree := (.conflictDup 1 3 8 10)
theorem t163341_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,9,2,12,3,4] [] [] t163341 = true := by
  decide +kernel
def t163340 : CertTree := (.branch false t189629 [(3,t189630),(8,t189631)])
theorem t163340_ok : checkTreeNode 12 85 13 [1,5,10,0,8,12,9,2,0,3,4] [] [] t163340 = true := by
  dsimp only [t163340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189629_ok,t189630_ok,t189631_ok]
  decide +kernel
def t163339 : CertTree := (.branch false t189626 [(5,t189627),(8,t189628)])
theorem t163339_ok : checkTreeNode 12 85 13 [1,5,10,12,8,0,9,2,0,3,4] [] [] t163339 = true := by
  dsimp only [t163339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189626_ok,t189627_ok,t189628_ok]
  decide +kernel
def t163338 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163338_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,9,2,0,3,4] [12] [] t163338 = true := by
  decide +kernel
def t163337 : CertTree := (.conflictDup 4 6 7 10)
theorem t163337_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,11,2,12,3,4] [] [] t163337 = true := by
  decide +kernel
def t163336 : CertTree := (.conflictDup 2 4 5 8)
theorem t163336_ok : checkTreeNode 12 85 13 [1,5,12,10,8,9,11,2,0,3,4] [] [] t163336 = true := by
  decide +kernel
def t163335 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163335_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,11,2,0,3,4] [12] [] t163335 = true := by
  decide +kernel
def t163334 : CertTree := (.conflictDup 1 3 8 10)
theorem t163334_ok : checkTreeNode 12 85 13 [1,5,10,0,8,9,11,2,12,3,4] [] [] t163334 = true := by
  decide +kernel
def t163333 : CertTree := (.conflictDup 2 4 5 8)
theorem t163333_ok : checkTreeNode 12 85 13 [1,5,10,12,8,9,11,2,0,3,4] [] [] t163333 = true := by
  decide +kernel
def t163332 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163332_ok : checkTreeNode 12 85 13 [1,5,10,0,8,9,11,2,0,3,4] [12] [] t163332 = true := by
  decide +kernel
def t163331 : CertTree := (.conflictDup 3 5 8 11)
theorem t163331_ok : checkTreeNode 12 85 13 [1,5,10,11,8,9,0,2,12,3,4] [] [] t163331 = true := by
  decide +kernel
def t163330 : CertTree := (.conflictDup 2 4 5 7)
theorem t163330_ok : checkTreeNode 12 85 13 [1,5,10,11,8,9,12,2,0,3,4] [] [] t163330 = true := by
  decide +kernel
def t163329 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163329_ok : checkTreeNode 12 85 13 [1,5,10,11,8,9,0,2,0,3,4] [12] [] t163329 = true := by
  decide +kernel
def t163328 : CertTree := (.branch false t189623 [(2,t189624),(8,t189625)])
theorem t163328_ok : checkTreeNode 12 85 13 [1,5,0,9,8,11,10,2,0,3,4] [] [] t163328 = true := by
  dsimp only [t163328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189623_ok,t189624_ok,t189625_ok]
  decide +kernel
def t163327 : CertTree := (.conflictDup 5 7 7 11)
theorem t163327_ok : checkTreeNode 12 85 13 [1,5,0,9,8,10,11,2,12,3,4] [] [] t163327 = true := by
  decide +kernel
def t163326 : CertTree := (.conflictDup 2 4 5 7)
theorem t163326_ok : checkTreeNode 12 85 13 [1,5,12,9,8,10,11,2,0,3,4] [] [] t163326 = true := by
  decide +kernel
def t163325 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163325_ok : checkTreeNode 12 85 13 [1,5,0,9,8,10,11,2,0,3,4] [12] [] t163325 = true := by
  decide +kernel
def t163324 : CertTree := (.conflictDup 2 4 8 11)
theorem t163324_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,11,2,12,3,4] [] [] t163324 = true := by
  decide +kernel
def t163323 : CertTree := (.conflictDup 0 4 5 8)
theorem t163323_ok : checkTreeNode 12 85 13 [1,5,10,9,8,12,11,2,0,3,4] [] [] t163323 = true := by
  decide +kernel
def t163322 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163322_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,11,2,0,3,4] [12] [] t163322 = true := by
  decide +kernel
def t163321 : CertTree := (.branch false t189620 [(3,t189621),(8,t189622)])
theorem t163321_ok : checkTreeNode 12 85 13 [1,5,9,0,8,11,10,2,0,3,4] [] [] t163321 = true := by
  dsimp only [t163321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189620_ok,t189621_ok,t189622_ok]
  decide +kernel
def t163320 : CertTree := (.branch false t189617 [(5,t189618),(8,t189619)])
theorem t163320_ok : checkTreeNode 12 85 13 [1,5,9,11,8,0,10,2,0,3,4] [] [] t163320 = true := by
  dsimp only [t163320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189617_ok,t189618_ok,t189619_ok]
  decide +kernel
def t163319 : CertTree := (.conflictDup 0 3 8 10)
theorem t163319_ok : checkTreeNode 12 85 13 [1,5,9,0,8,10,11,2,12,3,4] [] [] t163319 = true := by
  decide +kernel
def t163318 : CertTree := (.conflictDup 2 4 5 7)
theorem t163318_ok : checkTreeNode 12 85 13 [1,5,9,12,8,10,11,2,0,3,4] [] [] t163318 = true := by
  decide +kernel
def t163317 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t163317_ok : checkTreeNode 12 85 13 [1,5,9,0,8,10,11,2,0,3,4] [12] [] t163317 = true := by
  decide +kernel
def t163316 : CertTree := (.conflictDup 3 5 8 11)
theorem t163316_ok : checkTreeNode 12 85 13 [1,5,9,11,8,10,0,2,12,3,4] [] [] t163316 = true := by
  decide +kernel
def t163315 : CertTree := (.conflictDup 1 3 6 8)
theorem t163315_ok : checkTreeNode 12 85 13 [1,5,9,11,8,10,12,2,0,3,4] [] [] t163315 = true := by
  decide +kernel
def t163314 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163314_ok : checkTreeNode 12 85 13 [1,5,9,11,8,10,0,2,0,3,4] [12] [] t163314 = true := by
  decide +kernel
def t163313 : CertTree := (.conflictDup 2 4 8 11)
theorem t163313_ok : checkTreeNode 12 85 13 [1,5,9,10,8,0,11,2,12,3,4] [] [] t163313 = true := by
  decide +kernel
def t163312 : CertTree := (.conflictDup 0 4 5 8)
theorem t163312_ok : checkTreeNode 12 85 13 [1,5,9,10,8,12,11,2,0,3,4] [] [] t163312 = true := by
  decide +kernel
def t163311 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163311_ok : checkTreeNode 12 85 13 [1,5,9,10,8,0,11,2,0,3,4] [12] [] t163311 = true := by
  decide +kernel
def t163310 : CertTree := (.conflictDup 5 7 8 11)
theorem t163310_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,9,2,12,3,4] [] [] t163310 = true := by
  decide +kernel
def t163309 : CertTree := (.branch false t189614 [(2,t189615),(8,t189616)])
theorem t163309_ok : checkTreeNode 12 85 13 [1,5,0,8,12,10,9,2,0,3,4] [] [] t163309 = true := by
  dsimp only [t163309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189614_ok,t189615_ok,t189616_ok]
  decide +kernel
def t163308 : CertTree := (.branch false t189611 [(4,t189612),(8,t189613)])
theorem t163308_ok : checkTreeNode 12 85 13 [1,5,12,8,0,10,9,2,0,3,4] [] [] t163308 = true := by
  dsimp only [t163308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189611_ok,t189612_ok,t189613_ok]
  decide +kernel
def t163307 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163307_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,9,2,0,3,4] [12] [] t163307 = true := by
  decide +kernel
def t163306 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t163306_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,9,2,12,3,4] [] [] t163306 = true := by
  decide +kernel
def t163305 : CertTree := (.branch false t189608 [(2,t189609),(8,t189610)])
theorem t163305_ok : checkTreeNode 12 85 13 [1,5,0,8,10,12,9,2,0,3,4] [] [] t163305 = true := by
  dsimp only [t163305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189608_ok,t189609_ok,t189610_ok]
  decide +kernel
def t163304 : CertTree := (.conflictDup 0 3 3 5)
theorem t163304_ok : checkTreeNode 12 85 13 [1,5,12,8,10,0,9,2,0,3,4] [] [] t163304 = true := by
  decide +kernel
def t163303 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t163303_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,9,2,0,3,4] [12] [] t163303 = true := by
  decide +kernel
def t163302 : CertTree := (.conflictDup 4 6 8 11)
theorem t163302_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,11,2,12,3,4] [] [] t163302 = true := by
  decide +kernel
def t163301 : CertTree := (.conflictDup 2 4 5 7)
theorem t163301_ok : checkTreeNode 12 85 13 [1,5,12,8,10,9,11,2,0,3,4] [] [] t163301 = true := by
  decide +kernel
def t163300 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163300_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,11,2,0,3,4] [12] [] t163300 = true := by
  decide +kernel
def t163299 : CertTree := (.conflictDup 1 3 8 10)
theorem t163299_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,11,2,12,3,4] [] [] t163299 = true := by
  decide +kernel
def t163298 : CertTree := (.conflictDup 3 5 5 7)
theorem t163298_ok : checkTreeNode 12 85 13 [1,5,10,8,12,9,11,2,0,3,4] [] [] t163298 = true := by
  decide +kernel
def t163297 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t163297_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,11,2,0,3,4] [12] [] t163297 = true := by
  decide +kernel
def t163296 : CertTree := (.conflictDup 3 5 8 11)
theorem t163296_ok : checkTreeNode 12 85 13 [1,5,10,8,11,9,0,2,12,3,4] [] [] t163296 = true := by
  decide +kernel
def t163295 : CertTree := (.conflictDup 1 4 5 8)
theorem t163295_ok : checkTreeNode 12 85 13 [1,5,10,8,11,9,12,2,0,3,4] [] [] t163295 = true := by
  decide +kernel
def t163294 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163294_ok : checkTreeNode 12 85 13 [1,5,10,8,11,9,0,2,0,3,4] [12] [] t163294 = true := by
  decide +kernel
def t163293 : CertTree := (.branch false t189605 [(2,t189606),(8,t189607)])
theorem t163293_ok : checkTreeNode 12 85 13 [1,5,0,8,9,11,10,2,0,3,4] [] [] t163293 = true := by
  dsimp only [t163293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189605_ok,t189606_ok,t189607_ok]
  decide +kernel
def t163292 : CertTree := (.conflictDup 4 6 8 11)
theorem t163292_ok : checkTreeNode 12 85 13 [1,5,0,8,9,10,11,2,12,3,4] [] [] t163292 = true := by
  decide +kernel
def t163291 : CertTree := (.conflictDup 1 3 3 5)
theorem t163291_ok : checkTreeNode 12 85 13 [1,5,12,8,9,10,11,2,0,3,4] [] [] t163291 = true := by
  decide +kernel
def t163290 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163290_ok : checkTreeNode 12 85 13 [1,5,0,8,9,10,11,2,0,3,4] [12] [] t163290 = true := by
  decide +kernel
def t163289 : CertTree := (.conflictDup 1 3 8 10)
theorem t163289_ok : checkTreeNode 12 85 13 [1,5,10,8,9,0,11,2,12,3,4] [] [] t163289 = true := by
  decide +kernel
def t163288 : CertTree := (.conflictDup 1 4 5 7)
theorem t163288_ok : checkTreeNode 12 85 13 [1,5,10,8,9,12,11,2,0,3,4] [] [] t163288 = true := by
  decide +kernel
def t163287 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163287_ok : checkTreeNode 12 85 13 [1,5,10,8,9,0,11,2,0,3,4] [12] [] t163287 = true := by
  decide +kernel
def t163286 : CertTree := (.conflictDup 1 3 8 10)
theorem t163286_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,0,2,12,3,4] [] [] t163286 = true := by
  decide +kernel
def t163285 : CertTree := (.conflictDup 1 4 5 7)
theorem t163285_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,12,2,0,3,4] [] [] t163285 = true := by
  decide +kernel
def t163284 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163284_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,0,2,0,3,4] [12] [] t163284 = true := by
  decide +kernel
def t163283 : CertTree := (.branch false t189602 [(5,t189603),(8,t189604)])
theorem t163283_ok : checkTreeNode 12 85 13 [1,5,9,8,11,0,10,2,0,3,4] [] [] t163283 = true := by
  dsimp only [t163283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189602_ok,t189603_ok,t189604_ok]
  decide +kernel
def t163282 : CertTree := (.conflictDup 3 5 8 11)
theorem t163282_ok : checkTreeNode 12 85 13 [1,5,9,8,11,10,0,2,12,3,4] [] [] t163282 = true := by
  decide +kernel
def t163281 : CertTree := (.conflictDup 1 3 6 8)
theorem t163281_ok : checkTreeNode 12 85 13 [1,5,9,8,11,10,12,2,0,3,4] [] [] t163281 = true := by
  decide +kernel
def t163280 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163280_ok : checkTreeNode 12 85 13 [1,5,9,8,11,10,0,2,0,3,4] [12] [] t163280 = true := by
  decide +kernel
def t163279 : CertTree := (.conflictDup 0 3 8 10)
theorem t163279_ok : checkTreeNode 12 85 13 [1,5,9,8,10,0,11,2,12,3,4] [] [] t163279 = true := by
  decide +kernel
def t163278 : CertTree := (.conflictDup 0 4 5 7)
theorem t163278_ok : checkTreeNode 12 85 13 [1,5,9,8,10,12,11,2,0,3,4] [] [] t163278 = true := by
  decide +kernel
def t163277 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t163277_ok : checkTreeNode 12 85 13 [1,5,9,8,10,0,11,2,0,3,4] [12] [] t163277 = true := by
  decide +kernel
def t163276 : CertTree := (.conflictDup 0 3 8 10)
theorem t163276_ok : checkTreeNode 12 85 13 [1,5,9,8,10,11,0,2,12,3,4] [] [] t163276 = true := by
  decide +kernel
def t163275 : CertTree := (.conflictDup 1 3 6 8)
theorem t163275_ok : checkTreeNode 12 85 13 [1,5,9,8,10,11,12,2,0,3,4] [] [] t163275 = true := by
  decide +kernel
def t163274 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163274_ok : checkTreeNode 12 85 13 [1,5,9,8,10,11,0,2,0,3,4] [12] [] t163274 = true := by
  decide +kernel
def t125553 : CertTree := (.branch false t163346 [(2,t163347),(3,t163348),(8,t163349)])
theorem t125553_ok : checkTreeNode 12 85 12 [1,5,0,0,8,10,9,2,0,3,4] [] [] t125553 = true := by
  dsimp only [t125553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163346_ok,t163347_ok,t163348_ok,t163349_ok]
  decide +kernel
def t125552 : CertTree := (.branch false t163342 [(2,t163343),(5,t163344),(8,t163345)])
theorem t125552_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,9,2,0,3,4] [] [] t125552 = true := by
  dsimp only [t125552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163342_ok,t163343_ok,t163344_ok,t163345_ok]
  decide +kernel
def t125551 : CertTree := (.branch false t163338 [(3,t163339),(5,t163340),(8,t163341)])
theorem t125551_ok : checkTreeNode 12 85 12 [1,5,10,0,8,0,9,2,0,3,4] [] [] t125551 = true := by
  dsimp only [t125551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163338_ok,t163339_ok,t163340_ok,t163341_ok]
  decide +kernel
def t125550 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t125550_ok : checkTreeNode 12 85 12 [1,5,0,0,8,9,10,2,11,3,4] [] [] t125550 = true := by
  decide +kernel
def t125549 : CertTree := (.conflictDup 3 5 5 7)
theorem t125549_ok : checkTreeNode 12 85 12 [1,5,0,11,8,9,10,2,0,3,4] [] [] t125549 = true := by
  decide +kernel
def t125548 : CertTree := (.conflictDup 0 3 4 6)
theorem t125548_ok : checkTreeNode 12 85 12 [1,5,11,0,8,9,10,2,0,3,4] [] [] t125548 = true := by
  decide +kernel
def t125547 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t125547_ok : checkTreeNode 12 85 12 [1,5,0,0,8,9,10,2,0,3,4] [11] [] t125547 = true := by
  decide +kernel
def t125546 : CertTree := (.conflictDup 3 5 8 11)
theorem t125546_ok : checkTreeNode 12 85 12 [1,5,0,10,8,9,0,2,11,3,4] [] [] t125546 = true := by
  decide +kernel
def t125545 : CertTree := (.branch false t163335 [(2,t163336),(8,t163337)])
theorem t125545_ok : checkTreeNode 12 85 12 [1,5,0,10,8,9,11,2,0,3,4] [] [] t125545 = true := by
  dsimp only [t125545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163335_ok,t163336_ok,t163337_ok]
  decide +kernel
def t125544 : CertTree := (.conflictDup 0 3 4 6)
theorem t125544_ok : checkTreeNode 12 85 12 [1,5,11,10,8,9,0,2,0,3,4] [] [] t125544 = true := by
  decide +kernel
def t125543 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125543_ok : checkTreeNode 12 85 12 [1,5,0,10,8,9,0,2,0,3,4] [11] [] t125543 = true := by
  decide +kernel
def t125542 : CertTree := (.conflictDup 0 3 7 10)
theorem t125542_ok : checkTreeNode 12 85 12 [1,5,10,0,8,9,0,2,11,3,4] [] [] t125542 = true := by
  decide +kernel
def t125541 : CertTree := (.branch false t163332 [(3,t163333),(8,t163334)])
theorem t125541_ok : checkTreeNode 12 85 12 [1,5,10,0,8,9,11,2,0,3,4] [] [] t125541 = true := by
  dsimp only [t125541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163332_ok,t163333_ok,t163334_ok]
  decide +kernel
def t125540 : CertTree := (.branch false t163329 [(6,t163330),(8,t163331)])
theorem t125540_ok : checkTreeNode 12 85 12 [1,5,10,11,8,9,0,2,0,3,4] [] [] t125540 = true := by
  dsimp only [t125540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163329_ok,t163330_ok,t163331_ok]
  decide +kernel
def t125539 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125539_ok : checkTreeNode 12 85 12 [1,5,10,0,8,9,0,2,0,3,4] [11] [] t125539 = true := by
  decide +kernel
def t125538 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t125538_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,10,2,11,3,4] [] [] t125538 = true := by
  decide +kernel
def t125537 : CertTree := (.advance 6 8 t163328)
theorem t125537_ok : checkTreeNode 12 85 12 [1,5,0,9,8,11,10,2,0,3,4] [] [] t125537 = true := by
  dsimp only [t125537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163328_ok]
  decide +kernel
def t125536 : CertTree := (.conflictDup 0 3 3 5)
theorem t125536_ok : checkTreeNode 12 85 12 [1,5,11,9,8,0,10,2,0,3,4] [] [] t125536 = true := by
  decide +kernel
def t125535 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t125535_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,10,2,0,3,4] [11] [] t125535 = true := by
  decide +kernel
def t125534 : CertTree := (.conflictDup 4 6 8 11)
theorem t125534_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,0,2,11,3,4] [] [] t125534 = true := by
  decide +kernel
def t125533 : CertTree := (.branch false t163325 [(2,t163326),(8,t163327)])
theorem t125533_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,11,2,0,3,4] [] [] t125533 = true := by
  dsimp only [t125533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163325_ok,t163326_ok,t163327_ok]
  decide +kernel
def t125532 : CertTree := (.conflictDup 0 3 3 5)
theorem t125532_ok : checkTreeNode 12 85 12 [1,5,11,9,8,10,0,2,0,3,4] [] [] t125532 = true := by
  decide +kernel
def t125531 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125531_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,0,2,0,3,4] [11] [] t125531 = true := by
  decide +kernel
def t125530 : CertTree := (.conflictDup 0 3 7 10)
theorem t125530_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,0,2,11,3,4] [] [] t125530 = true := by
  decide +kernel
def t125529 : CertTree := (.branch false t163322 [(5,t163323),(8,t163324)])
theorem t125529_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,11,2,0,3,4] [] [] t125529 = true := by
  dsimp only [t125529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163322_ok,t163323_ok,t163324_ok]
  decide +kernel
def t125528 : CertTree := (.conflictDup 2 4 4 6)
theorem t125528_ok : checkTreeNode 12 85 12 [1,5,10,9,8,11,0,2,0,3,4] [] [] t125528 = true := by
  decide +kernel
def t125527 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t125527_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,0,2,0,3,4] [11] [] t125527 = true := by
  decide +kernel
def t125526 : CertTree := (.conflictDup 1 3 8 10)
theorem t125526_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,10,2,11,3,4] [] [] t125526 = true := by
  decide +kernel
def t125525 : CertTree := (.advance 6 8 t163321)
theorem t125525_ok : checkTreeNode 12 85 12 [1,5,9,0,8,11,10,2,0,3,4] [] [] t125525 = true := by
  dsimp only [t125525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163321_ok]
  decide +kernel
def t125524 : CertTree := (.advance 6 8 t163320)
theorem t125524_ok : checkTreeNode 12 85 12 [1,5,9,11,8,0,10,2,0,3,4] [] [] t125524 = true := by
  dsimp only [t125524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163320_ok]
  decide +kernel
def t125523 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125523_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,10,2,0,3,4] [11] [] t125523 = true := by
  decide +kernel
def t125522 : CertTree := (.conflictDup 4 6 8 11)
theorem t125522_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,0,2,11,3,4] [] [] t125522 = true := by
  decide +kernel
def t125521 : CertTree := (.branch false t163317 [(3,t163318),(8,t163319)])
theorem t125521_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,11,2,0,3,4] [] [] t125521 = true := by
  dsimp only [t125521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163317_ok,t163318_ok,t163319_ok]
  decide +kernel
def t125520 : CertTree := (.branch false t163314 [(6,t163315),(8,t163316)])
theorem t125520_ok : checkTreeNode 12 85 12 [1,5,9,11,8,10,0,2,0,3,4] [] [] t125520 = true := by
  dsimp only [t125520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163314_ok,t163315_ok,t163316_ok]
  decide +kernel
def t125519 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125519_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,0,2,0,3,4] [11] [] t125519 = true := by
  decide +kernel
def t125518 : CertTree := (.conflictDup 3 5 8 11)
theorem t125518_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,0,2,11,3,4] [] [] t125518 = true := by
  decide +kernel
def t125517 : CertTree := (.branch false t163311 [(5,t163312),(8,t163313)])
theorem t125517_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,11,2,0,3,4] [] [] t125517 = true := by
  dsimp only [t125517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163311_ok,t163312_ok,t163313_ok]
  decide +kernel
def t125516 : CertTree := (.conflictDup 2 4 4 6)
theorem t125516_ok : checkTreeNode 12 85 12 [1,5,9,10,8,11,0,2,0,3,4] [] [] t125516 = true := by
  decide +kernel
def t125515 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t125515_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,0,2,0,3,4] [11] [] t125515 = true := by
  decide +kernel
def t125514 : CertTree := (.branch false t163307 [(2,t163308),(4,t163309),(8,t163310)])
theorem t125514_ok : checkTreeNode 12 85 12 [1,5,0,8,0,10,9,2,0,3,4] [] [] t125514 = true := by
  dsimp only [t125514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163307_ok,t163308_ok,t163309_ok,t163310_ok]
  decide +kernel
def t125513 : CertTree := (.branch false t163303 [(2,t163304),(5,t163305),(8,t163306)])
theorem t125513_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,9,2,0,3,4] [] [] t125513 = true := by
  dsimp only [t125513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163303_ok,t163304_ok,t163305_ok,t163306_ok]
  decide +kernel
def t125512 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t125512_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,10,2,11,3,4] [] [] t125512 = true := by
  decide +kernel
def t125511 : CertTree := (.conflictDup 3 5 5 7)
theorem t125511_ok : checkTreeNode 12 85 12 [1,5,0,8,11,9,10,2,0,3,4] [] [] t125511 = true := by
  decide +kernel
def t125510 : CertTree := (.conflictDup 2 4 5 7)
theorem t125510_ok : checkTreeNode 12 85 12 [1,5,11,8,0,9,10,2,0,3,4] [] [] t125510 = true := by
  decide +kernel
def t125509 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125509_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,10,2,0,3,4] [11] [] t125509 = true := by
  decide +kernel
def t125508 : CertTree := (.conflictDup 3 5 8 11)
theorem t125508_ok : checkTreeNode 12 85 12 [1,5,0,8,10,9,0,2,11,3,4] [] [] t125508 = true := by
  decide +kernel
def t125507 : CertTree := (.branch false t163300 [(2,t163301),(8,t163302)])
theorem t125507_ok : checkTreeNode 12 85 12 [1,5,0,8,10,9,11,2,0,3,4] [] [] t125507 = true := by
  dsimp only [t125507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163300_ok,t163301_ok,t163302_ok]
  decide +kernel
def t125506 : CertTree := (.conflictDup 2 4 4 6)
theorem t125506_ok : checkTreeNode 12 85 12 [1,5,11,8,10,9,0,2,0,3,4] [] [] t125506 = true := by
  decide +kernel
def t125505 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125505_ok : checkTreeNode 12 85 12 [1,5,0,8,10,9,0,2,0,3,4] [11] [] t125505 = true := by
  decide +kernel
def t125504 : CertTree := (.conflictDup 2 4 8 11)
theorem t125504_ok : checkTreeNode 12 85 12 [1,5,10,8,0,9,0,2,11,3,4] [] [] t125504 = true := by
  decide +kernel
def t125503 : CertTree := (.branch false t163297 [(4,t163298),(8,t163299)])
theorem t125503_ok : checkTreeNode 12 85 12 [1,5,10,8,0,9,11,2,0,3,4] [] [] t125503 = true := by
  dsimp only [t125503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163297_ok,t163298_ok,t163299_ok]
  decide +kernel
def t125502 : CertTree := (.branch false t163294 [(6,t163295),(8,t163296)])
theorem t125502_ok : checkTreeNode 12 85 12 [1,5,10,8,11,9,0,2,0,3,4] [] [] t125502 = true := by
  dsimp only [t125502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163294_ok,t163295_ok,t163296_ok]
  decide +kernel
def t125501 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125501_ok : checkTreeNode 12 85 12 [1,5,10,8,0,9,0,2,0,3,4] [11] [] t125501 = true := by
  decide +kernel
def t125500 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t125500_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,10,2,11,3,4] [] [] t125500 = true := by
  decide +kernel
def t125499 : CertTree := (.advance 6 8 t163293)
theorem t125499_ok : checkTreeNode 12 85 12 [1,5,0,8,9,11,10,2,0,3,4] [] [] t125499 = true := by
  dsimp only [t125499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163293_ok]
  decide +kernel
def t125498 : CertTree := (.conflictDup 0 3 3 5)
theorem t125498_ok : checkTreeNode 12 85 12 [1,5,11,8,9,0,10,2,0,3,4] [] [] t125498 = true := by
  decide +kernel
def t125497 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t125497_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,10,2,0,3,4] [11] [] t125497 = true := by
  decide +kernel
def t125496 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t125496_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,0,2,11,3,4] [] [] t125496 = true := by
  decide +kernel
def t125495 : CertTree := (.branch false t163290 [(2,t163291),(8,t163292)])
theorem t125495_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,11,2,0,3,4] [] [] t125495 = true := by
  dsimp only [t125495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163290_ok,t163291_ok,t163292_ok]
  decide +kernel
def t125494 : CertTree := (.conflictDup 2 4 4 6)
theorem t125494_ok : checkTreeNode 12 85 12 [1,5,11,8,9,10,0,2,0,3,4] [] [] t125494 = true := by
  decide +kernel
def t125493 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125493_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,0,2,0,3,4] [11] [] t125493 = true := by
  decide +kernel
def t125492 : CertTree := (.conflictDup 2 4 8 11)
theorem t125492_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,0,2,11,3,4] [] [] t125492 = true := by
  decide +kernel
def t125491 : CertTree := (.branch false t163287 [(5,t163288),(8,t163289)])
theorem t125491_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,11,2,0,3,4] [] [] t125491 = true := by
  dsimp only [t125491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163287_ok,t163288_ok,t163289_ok]
  decide +kernel
def t125490 : CertTree := (.branch false t163284 [(6,t163285),(8,t163286)])
theorem t125490_ok : checkTreeNode 12 85 12 [1,5,10,8,9,11,0,2,0,3,4] [] [] t125490 = true := by
  dsimp only [t125490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163284_ok,t163285_ok,t163286_ok]
  decide +kernel
def t125489 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t125489_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,0,2,0,3,4] [11] [] t125489 = true := by
  decide +kernel
def t125488 : CertTree := (.conflictDup 1 3 8 10)
theorem t125488_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,10,2,11,3,4] [] [] t125488 = true := by
  decide +kernel
def t125487 : CertTree := (.conflictDup 0 4 5 8)
theorem t125487_ok : checkTreeNode 12 85 12 [1,5,9,8,0,11,10,2,0,3,4] [] [] t125487 = true := by
  decide +kernel
def t125486 : CertTree := (.advance 6 8 t163283)
theorem t125486_ok : checkTreeNode 12 85 12 [1,5,9,8,11,0,10,2,0,3,4] [] [] t125486 = true := by
  dsimp only [t125486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163283_ok]
  decide +kernel
def t125485 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t125485_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,10,2,0,3,4] [11] [] t125485 = true := by
  decide +kernel
def t125484 : CertTree := (.conflictDup 1 3 8 10)
theorem t125484_ok : checkTreeNode 12 85 12 [1,5,9,8,0,10,0,2,11,3,4] [] [] t125484 = true := by
  decide +kernel
def t125483 : CertTree := (.conflictDup 0 4 5 8)
theorem t125483_ok : checkTreeNode 12 85 12 [1,5,9,8,0,10,11,2,0,3,4] [] [] t125483 = true := by
  decide +kernel
def t125482 : CertTree := (.branch false t163280 [(6,t163281),(8,t163282)])
theorem t125482_ok : checkTreeNode 12 85 12 [1,5,9,8,11,10,0,2,0,3,4] [] [] t125482 = true := by
  dsimp only [t125482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163280_ok,t163281_ok,t163282_ok]
  decide +kernel
def t125481 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125481_ok : checkTreeNode 12 85 12 [1,5,9,8,0,10,0,2,0,3,4] [11] [] t125481 = true := by
  decide +kernel
def t125480 : CertTree := (.conflictDup 3 5 8 11)
theorem t125480_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,0,2,11,3,4] [] [] t125480 = true := by
  decide +kernel
def t125479 : CertTree := (.branch false t163277 [(5,t163278),(8,t163279)])
theorem t125479_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,11,2,0,3,4] [] [] t125479 = true := by
  dsimp only [t125479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163277_ok,t163278_ok,t163279_ok]
  decide +kernel
def t125478 : CertTree := (.branch false t163274 [(6,t163275),(8,t163276)])
theorem t125478_ok : checkTreeNode 12 85 12 [1,5,9,8,10,11,0,2,0,3,4] [] [] t125478 = true := by
  dsimp only [t125478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163274_ok,t163275_ok,t163276_ok]
  decide +kernel
def t125477 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t125477_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,0,2,0,3,4] [11] [] t125477 = true := by
  decide +kernel
def t88640 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88640_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,9,2,10,3,4] [] [] t88640 = true := by
  decide +kernel
def t88639 : CertTree := (.advance 6 8 t125553)
theorem t88639_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,9,2,0,3,4] [] [] t88639 = true := by
  dsimp only [t88639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125553_ok]
  decide +kernel
def t88638 : CertTree := (.advance 6 8 t125552)
theorem t88638_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,9,2,0,3,4] [] [] t88638 = true := by
  dsimp only [t88638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125552_ok]
  decide +kernel
def t88637 : CertTree := (.advance 6 8 t125551)
theorem t88637_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,9,2,0,3,4] [] [] t88637 = true := by
  dsimp only [t88637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125551_ok]
  decide +kernel
def t88636 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88636_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,9,2,0,3,4] [10] [] t88636 = true := by
  decide +kernel
def t88635 : CertTree := (.conflictDup 4 6 8 11)
theorem t88635_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,0,2,10,3,4] [] [] t88635 = true := by
  decide +kernel
def t88634 : CertTree := (.branch false t125547 [(2,t125548),(3,t125549),(8,t125550)])
theorem t88634_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,10,2,0,3,4] [] [] t88634 = true := by
  dsimp only [t88634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125547_ok,t125548_ok,t125549_ok,t125550_ok]
  decide +kernel
def t88633 : CertTree := (.branch false t125543 [(2,t125544),(6,t125545),(8,t125546)])
theorem t88633_ok : checkTreeNode 12 85 11 [1,5,0,10,8,9,0,2,0,3,4] [] [] t88633 = true := by
  dsimp only [t88633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125543_ok,t125544_ok,t125545_ok,t125546_ok]
  decide +kernel
def t88632 : CertTree := (.branch false t125539 [(3,t125540),(6,t125541),(8,t125542)])
theorem t88632_ok : checkTreeNode 12 85 11 [1,5,10,0,8,9,0,2,0,3,4] [] [] t88632 = true := by
  dsimp only [t88632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125539_ok,t125540_ok,t125541_ok,t125542_ok]
  decide +kernel
def t88631 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88631_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,0,2,0,3,4] [10] [] t88631 = true := by
  decide +kernel
def t88630 : CertTree := (.conflictDup 3 5 8 11)
theorem t88630_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,0,2,10,3,4] [] [] t88630 = true := by
  decide +kernel
def t88629 : CertTree := (.branch false t125535 [(2,t125536),(5,t125537),(8,t125538)])
theorem t88629_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,10,2,0,3,4] [] [] t88629 = true := by
  dsimp only [t88629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125535_ok,t125536_ok,t125537_ok,t125538_ok]
  decide +kernel
def t88628 : CertTree := (.branch false t125531 [(2,t125532),(6,t125533),(8,t125534)])
theorem t88628_ok : checkTreeNode 12 85 11 [1,5,0,9,8,10,0,2,0,3,4] [] [] t88628 = true := by
  dsimp only [t88628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125531_ok,t125532_ok,t125533_ok,t125534_ok]
  decide +kernel
def t88627 : CertTree := (.branch false t125527 [(5,t125528),(6,t125529),(8,t125530)])
theorem t88627_ok : checkTreeNode 12 85 11 [1,5,10,9,8,0,0,2,0,3,4] [] [] t88627 = true := by
  dsimp only [t88627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125527_ok,t125528_ok,t125529_ok,t125530_ok]
  decide +kernel
def t88626 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t88626_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,0,2,0,3,4] [10] [] t88626 = true := by
  decide +kernel
def t88625 : CertTree := (.conflictDup 0 3 7 10)
theorem t88625_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,0,2,10,3,4] [] [] t88625 = true := by
  decide +kernel
def t88624 : CertTree := (.branch false t125523 [(3,t125524),(5,t125525),(8,t125526)])
theorem t88624_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,10,2,0,3,4] [] [] t88624 = true := by
  dsimp only [t88624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125523_ok,t125524_ok,t125525_ok,t125526_ok]
  decide +kernel
def t88623 : CertTree := (.branch false t125519 [(3,t125520),(6,t125521),(8,t125522)])
theorem t88623_ok : checkTreeNode 12 85 11 [1,5,9,0,8,10,0,2,0,3,4] [] [] t88623 = true := by
  dsimp only [t88623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125519_ok,t125520_ok,t125521_ok,t125522_ok]
  decide +kernel
def t88622 : CertTree := (.branch false t125515 [(5,t125516),(6,t125517),(8,t125518)])
theorem t88622_ok : checkTreeNode 12 85 11 [1,5,9,10,8,0,0,2,0,3,4] [] [] t88622 = true := by
  dsimp only [t88622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125515_ok,t125516_ok,t125517_ok,t125518_ok]
  decide +kernel
def t88621 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88621_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,0,2,0,3,4] [10] [] t88621 = true := by
  decide +kernel
def t88620 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88620_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,9,2,10,3,4] [] [] t88620 = true := by
  decide +kernel
def t88619 : CertTree := (.advance 6 8 t125514)
theorem t88619_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,9,2,0,3,4] [] [] t88619 = true := by
  dsimp only [t88619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125514_ok]
  decide +kernel
def t88618 : CertTree := (.advance 6 8 t125513)
theorem t88618_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,9,2,0,3,4] [] [] t88618 = true := by
  dsimp only [t88618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125513_ok]
  decide +kernel
def t88617 : CertTree := (.dual 8 [(1,p 0x172d281493913452902946),(4,p 0x1a294a)] [])
theorem t88617_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,9,2,0,3,4] [] [] t88617 = true := by
  decide +kernel
def t88616 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88616_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,9,2,0,3,4] [10] [] t88616 = true := by
  decide +kernel
def t88615 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t88615_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,0,2,10,3,4] [] [] t88615 = true := by
  decide +kernel
def t88614 : CertTree := (.branch false t125509 [(2,t125510),(4,t125511),(8,t125512)])
theorem t88614_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,10,2,0,3,4] [] [] t88614 = true := by
  dsimp only [t88614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125509_ok,t125510_ok,t125511_ok,t125512_ok]
  decide +kernel
def t88613 : CertTree := (.branch false t125505 [(2,t125506),(6,t125507),(8,t125508)])
theorem t88613_ok : checkTreeNode 12 85 11 [1,5,0,8,10,9,0,2,0,3,4] [] [] t88613 = true := by
  dsimp only [t88613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125505_ok,t125506_ok,t125507_ok,t125508_ok]
  decide +kernel
def t88612 : CertTree := (.branch false t125501 [(4,t125502),(6,t125503),(8,t125504)])
theorem t88612_ok : checkTreeNode 12 85 11 [1,5,10,8,0,9,0,2,0,3,4] [] [] t88612 = true := by
  dsimp only [t88612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125501_ok,t125502_ok,t125503_ok,t125504_ok]
  decide +kernel
def t88611 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88611_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,0,2,0,3,4] [10] [] t88611 = true := by
  decide +kernel
def t88610 : CertTree := (.conflictDup 3 5 8 11)
theorem t88610_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,0,2,10,3,4] [] [] t88610 = true := by
  decide +kernel
def t88609 : CertTree := (.branch false t125497 [(2,t125498),(5,t125499),(8,t125500)])
theorem t88609_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,10,2,0,3,4] [] [] t88609 = true := by
  dsimp only [t88609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125497_ok,t125498_ok,t125499_ok,t125500_ok]
  decide +kernel
def t88608 : CertTree := (.branch false t125493 [(2,t125494),(6,t125495),(8,t125496)])
theorem t88608_ok : checkTreeNode 12 85 11 [1,5,0,8,9,10,0,2,0,3,4] [] [] t88608 = true := by
  dsimp only [t88608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125493_ok,t125494_ok,t125495_ok,t125496_ok]
  decide +kernel
def t88607 : CertTree := (.branch false t125489 [(5,t125490),(6,t125491),(8,t125492)])
theorem t88607_ok : checkTreeNode 12 85 11 [1,5,10,8,9,0,0,2,0,3,4] [] [] t88607 = true := by
  dsimp only [t88607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125489_ok,t125490_ok,t125491_ok,t125492_ok]
  decide +kernel
def t88606 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t88606_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,0,2,0,3,4] [10] [] t88606 = true := by
  decide +kernel
def t88605 : CertTree := (.conflictDup 2 4 8 11)
theorem t88605_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,0,2,10,3,4] [] [] t88605 = true := by
  decide +kernel
def t88604 : CertTree := (.branch false t125485 [(4,t125486),(5,t125487),(8,t125488)])
theorem t88604_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,10,2,0,3,4] [] [] t88604 = true := by
  dsimp only [t88604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125485_ok,t125486_ok,t125487_ok,t125488_ok]
  decide +kernel
def t88603 : CertTree := (.branch false t125481 [(4,t125482),(6,t125483),(8,t125484)])
theorem t88603_ok : checkTreeNode 12 85 11 [1,5,9,8,0,10,0,2,0,3,4] [] [] t88603 = true := by
  dsimp only [t88603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125481_ok,t125482_ok,t125483_ok,t125484_ok]
  decide +kernel
def t88602 : CertTree := (.branch false t125477 [(5,t125478),(6,t125479),(8,t125480)])
theorem t88602_ok : checkTreeNode 12 85 11 [1,5,9,8,10,0,0,2,0,3,4] [] [] t88602 = true := by
  dsimp only [t88602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125477_ok,t125478_ok,t125479_ok,t125480_ok]
  decide +kernel
def t88601 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t88601_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,0,2,0,3,4] [10] [] t88601 = true := by
  decide +kernel
def t52610 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t52610_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,0,2,9,3,4] [] [] t52610 = true := by
  decide +kernel
def t52609 : CertTree := (.branch false t88636 [(2,t88637),(3,t88638),(5,t88639),(8,t88640)])
theorem t52609_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,9,2,0,3,4] [] [] t52609 = true := by
  dsimp only [t52609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88636_ok,t88637_ok,t88638_ok,t88639_ok,t88640_ok]
  decide +kernel
def t52608 : CertTree := (.branch false t88631 [(2,t88632),(3,t88633),(6,t88634),(8,t88635)])
theorem t52608_ok : checkTreeNode 12 85 10 [1,5,0,0,8,9,0,2,0,3,4] [] [] t52608 = true := by
  dsimp only [t52608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88631_ok,t88632_ok,t88633_ok,t88634_ok,t88635_ok]
  decide +kernel
def t52607 : CertTree := (.branch false t88626 [(2,t88627),(5,t88628),(6,t88629),(8,t88630)])
theorem t52607_ok : checkTreeNode 12 85 10 [1,5,0,9,8,0,0,2,0,3,4] [] [] t52607 = true := by
  dsimp only [t52607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88626_ok,t88627_ok,t88628_ok,t88629_ok,t88630_ok]
  decide +kernel
def t52606 : CertTree := (.branch false t88621 [(3,t88622),(5,t88623),(6,t88624),(8,t88625)])
theorem t52606_ok : checkTreeNode 12 85 10 [1,5,9,0,8,0,0,2,0,3,4] [] [] t52606 = true := by
  dsimp only [t52606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88621_ok,t88622_ok,t88623_ok,t88624_ok,t88625_ok]
  decide +kernel
def t52605 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t52605_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,0,2,0,3,4] [9] [] t52605 = true := by
  decide +kernel
def t52604 : CertTree := (.dual 3 [(1,p 0x2279a29481c318818c2)] [])
theorem t52604_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,0,2,9,3,4] [] [] t52604 = true := by
  decide +kernel
def t52603 : CertTree := (.branch false t88616 [(2,t88617),(4,t88618),(5,t88619),(8,t88620)])
theorem t52603_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,9,2,0,3,4] [] [] t52603 = true := by
  dsimp only [t52603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88616_ok,t88617_ok,t88618_ok,t88619_ok,t88620_ok]
  decide +kernel
def t52602 : CertTree := (.branch false t88611 [(2,t88612),(4,t88613),(6,t88614),(8,t88615)])
theorem t52602_ok : checkTreeNode 12 85 10 [1,5,0,8,0,9,0,2,0,3,4] [] [] t52602 = true := by
  dsimp only [t52602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88611_ok,t88612_ok,t88613_ok,t88614_ok,t88615_ok]
  decide +kernel
def t52601 : CertTree := (.branch false t88606 [(2,t88607),(5,t88608),(6,t88609),(8,t88610)])
theorem t52601_ok : checkTreeNode 12 85 10 [1,5,0,8,9,0,0,2,0,3,4] [] [] t52601 = true := by
  dsimp only [t52601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88606_ok,t88607_ok,t88608_ok,t88609_ok,t88610_ok]
  decide +kernel
def t52600 : CertTree := (.branch false t88601 [(4,t88602),(5,t88603),(6,t88604),(8,t88605)])
theorem t52600_ok : checkTreeNode 12 85 10 [1,5,9,8,0,0,0,2,0,3,4] [] [] t52600 = true := by
  dsimp only [t52600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88601_ok,t88602_ok,t88603_ok,t88604_ok,t88605_ok]
  decide +kernel
def t52599 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t52599_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,0,2,0,3,4] [9] [] t52599 = true := by
  decide +kernel
def t27789 : CertTree := (.branch false t52605 [(2,t52606),(3,t52607),(5,t52608),(6,t52609),(8,t52610)])
theorem t27789_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,0,2,0,3,4] [] [] t27789 = true := by
  dsimp only [t27789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52605_ok,t52606_ok,t52607_ok,t52608_ok,t52609_ok,t52610_ok]
  decide +kernel
def t27788 : CertTree := (.branch false t52599 [(2,t52600),(4,t52601),(5,t52602),(6,t52603),(8,t52604)])
theorem t27788_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,0,2,0,3,4] [] [] t27788 = true := by
  dsimp only [t27788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52599_ok,t52600_ok,t52601_ok,t52602_ok,t52603_ok,t52604_ok]
  decide +kernel
end Pure12L85
