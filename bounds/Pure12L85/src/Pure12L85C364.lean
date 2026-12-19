import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210704 : CertTree := (.conflictDup 1 4 8 11)
theorem t210704_ok : checkTreeNode 12 85 17 [1,5,9,12,11,13,4,3,16,8,2] [] [] t210704 = true := by
  decide +kernel
def t210703 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210703_ok : checkTreeNode 12 85 17 [1,5,9,12,11,13,4,3,0,8,2] [16] [] t210703 = true := by
  decide +kernel
def t209678 : CertTree := (.branch false t210703 [(8,t210704)])
theorem t209678_ok : checkTreeNode 12 85 16 [1,5,9,12,11,13,4,3,0,8,2] [] [] t209678 = true := by
  dsimp only [t209678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210703_ok,t210704_ok]
  decide +kernel
def t206079 : CertTree := (.advance 0 3 t209678)
theorem t206079_ok : checkTreeNode 12 85 15 [1,5,9,12,11,13,4,3,0,8,2] [] [] t206079 = true := by
  dsimp only [t206079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209678_ok]
  decide +kernel
def t196502 : CertTree := (.conflictDup 3 5 8 10)
theorem t196502_ok : checkTreeNode 12 85 14 [1,5,0,12,9,11,4,3,13,8,2] [] [] t196502 = true := by
  decide +kernel
def t196501 : CertTree := (.conflictDup 1 3 5 8)
theorem t196501_ok : checkTreeNode 12 85 14 [1,5,13,12,9,11,4,3,0,8,2] [] [] t196501 = true := by
  decide +kernel
def t196500 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196500_ok : checkTreeNode 12 85 14 [1,5,0,12,9,11,4,3,0,8,2] [13] [] t196500 = true := by
  decide +kernel
def t196499 : CertTree := (.conflictDup 4 6 8 10)
theorem t196499_ok : checkTreeNode 12 85 14 [1,5,0,11,9,12,4,3,13,8,2] [] [] t196499 = true := by
  decide +kernel
def t196498 : CertTree := (.conflictDup 0 3 5 8)
theorem t196498_ok : checkTreeNode 12 85 14 [1,5,13,11,9,12,4,3,0,8,2] [] [] t196498 = true := by
  decide +kernel
def t196497 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196497_ok : checkTreeNode 12 85 14 [1,5,0,11,9,12,4,3,0,8,2] [13] [] t196497 = true := by
  decide +kernel
def t196496 : CertTree := (.conflictDup 2 4 8 11)
theorem t196496_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,4,3,13,8,2] [] [] t196496 = true := by
  decide +kernel
def t196495 : CertTree := (.conflictDup 3 5 5 8)
theorem t196495_ok : checkTreeNode 12 85 14 [1,5,12,11,9,13,4,3,0,8,2] [] [] t196495 = true := by
  decide +kernel
def t196494 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196494_ok : checkTreeNode 12 85 14 [1,5,12,11,9,0,4,3,0,8,2] [13] [] t196494 = true := by
  decide +kernel
def t196493 : CertTree := (.conflictDup 2 4 8 11)
theorem t196493_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,4,3,13,8,2] [] [] t196493 = true := by
  decide +kernel
def t196492 : CertTree := (.conflictDup 0 3 5 7)
theorem t196492_ok : checkTreeNode 12 85 14 [1,5,11,12,9,13,4,3,0,8,2] [] [] t196492 = true := by
  decide +kernel
def t196491 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196491_ok : checkTreeNode 12 85 14 [1,5,11,12,9,0,4,3,0,8,2] [13] [] t196491 = true := by
  decide +kernel
def t196490 : CertTree := (.conflictDup 4 6 8 11)
theorem t196490_ok : checkTreeNode 12 85 14 [1,5,0,9,12,11,4,3,13,8,2] [] [] t196490 = true := by
  decide +kernel
def t196489 : CertTree := (.conflictDup 1 3 5 8)
theorem t196489_ok : checkTreeNode 12 85 14 [1,5,13,9,12,11,4,3,0,8,2] [] [] t196489 = true := by
  decide +kernel
def t196488 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196488_ok : checkTreeNode 12 85 14 [1,5,0,9,12,11,4,3,0,8,2] [13] [] t196488 = true := by
  decide +kernel
def t196487 : CertTree := (.conflictDup 4 6 8 11)
theorem t196487_ok : checkTreeNode 12 85 14 [1,5,0,9,11,12,4,3,13,8,2] [] [] t196487 = true := by
  decide +kernel
def t196486 : CertTree := (.conflictDup 0 3 5 8)
theorem t196486_ok : checkTreeNode 12 85 14 [1,5,13,9,11,12,4,3,0,8,2] [] [] t196486 = true := by
  decide +kernel
def t196485 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196485_ok : checkTreeNode 12 85 14 [1,5,0,9,11,12,4,3,0,8,2] [13] [] t196485 = true := by
  decide +kernel
def t196484 : CertTree := (.conflictDup 2 4 8 10)
theorem t196484_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,4,3,13,8,2] [] [] t196484 = true := by
  decide +kernel
def t196483 : CertTree := (.conflictDup 3 5 5 8)
theorem t196483_ok : checkTreeNode 12 85 14 [1,5,12,9,11,13,4,3,0,8,2] [] [] t196483 = true := by
  decide +kernel
def t196482 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196482_ok : checkTreeNode 12 85 14 [1,5,12,9,11,0,4,3,0,8,2] [13] [] t196482 = true := by
  decide +kernel
def t196481 : CertTree := (.conflictDup 3 5 8 10)
theorem t196481_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,4,3,13,8,2] [] [] t196481 = true := by
  decide +kernel
def t196480 : CertTree := (.conflictDup 2 4 5 8)
theorem t196480_ok : checkTreeNode 12 85 14 [1,5,11,9,12,13,4,3,0,8,2] [] [] t196480 = true := by
  decide +kernel
def t196479 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196479_ok : checkTreeNode 12 85 14 [1,5,11,9,12,0,4,3,0,8,2] [13] [] t196479 = true := by
  decide +kernel
def t196478 : CertTree := (.conflictDup 3 5 8 11)
theorem t196478_ok : checkTreeNode 12 85 14 [1,5,9,12,11,0,4,3,13,8,2] [] [] t196478 = true := by
  decide +kernel
def t196477 : CertTree := (.advance 1 3 t206079)
theorem t196477_ok : checkTreeNode 12 85 14 [1,5,9,12,11,13,4,3,0,8,2] [] [] t196477 = true := by
  dsimp only [t196477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206079_ok]
  decide +kernel
def t196476 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196476_ok : checkTreeNode 12 85 14 [1,5,9,12,11,0,4,3,0,8,2] [13] [] t196476 = true := by
  decide +kernel
def t196475 : CertTree := (.conflictDup 3 5 8 11)
theorem t196475_ok : checkTreeNode 12 85 14 [1,5,9,11,12,0,4,3,13,8,2] [] [] t196475 = true := by
  decide +kernel
def t196474 : CertTree := (.conflictDup 2 4 5 8)
theorem t196474_ok : checkTreeNode 12 85 14 [1,5,9,11,12,13,4,3,0,8,2] [] [] t196474 = true := by
  decide +kernel
def t196473 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196473_ok : checkTreeNode 12 85 14 [1,5,9,11,12,0,4,3,0,8,2] [13] [] t196473 = true := by
  decide +kernel
def t196472 : CertTree := (.conflictDup 2 4 8 10)
theorem t196472_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,4,3,13,9,2] [] [] t196472 = true := by
  decide +kernel
def t196471 : CertTree := (.conflictDup 3 5 5 8)
theorem t196471_ok : checkTreeNode 12 85 14 [1,5,10,12,8,13,4,3,0,9,2] [] [] t196471 = true := by
  decide +kernel
def t196470 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196470_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,4,3,0,9,2] [13] [] t196470 = true := by
  decide +kernel
def t196469 : CertTree := (.conflictDup 0 4 8 11)
theorem t196469_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,4,3,13,9,2] [] [] t196469 = true := by
  decide +kernel
def t196468 : CertTree := (.conflictDup 3 5 5 8)
theorem t196468_ok : checkTreeNode 12 85 14 [1,5,10,8,12,13,4,3,0,9,2] [] [] t196468 = true := by
  decide +kernel
def t196467 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196467_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,4,3,0,9,2] [13] [] t196467 = true := by
  decide +kernel
def t176372 : CertTree := (.conflictDup 4 6 8 10)
theorem t176372_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,4,3,12,8,2] [] [] t176372 = true := by
  decide +kernel
def t176371 : CertTree := (.branch false t196500 [(2,t196501),(8,t196502)])
theorem t176371_ok : checkTreeNode 12 85 13 [1,5,0,12,9,11,4,3,0,8,2] [] [] t176371 = true := by
  dsimp only [t176371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196500_ok,t196501_ok,t196502_ok]
  decide +kernel
def t176370 : CertTree := (.conflictDup 0 3 5 8)
theorem t176370_ok : checkTreeNode 12 85 13 [1,5,12,0,9,11,4,3,0,8,2] [] [] t176370 = true := by
  decide +kernel
def t176369 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176369_ok : checkTreeNode 12 85 13 [1,5,0,0,9,11,4,3,0,8,2] [12] [] t176369 = true := by
  decide +kernel
def t176368 : CertTree := (.conflictDup 3 5 8 10)
theorem t176368_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,4,3,12,8,2] [] [] t176368 = true := by
  decide +kernel
def t176367 : CertTree := (.branch false t196497 [(2,t196498),(8,t196499)])
theorem t176367_ok : checkTreeNode 12 85 13 [1,5,0,11,9,12,4,3,0,8,2] [] [] t176367 = true := by
  dsimp only [t176367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196497_ok,t196498_ok,t196499_ok]
  decide +kernel
def t176366 : CertTree := (.branch false t196494 [(5,t196495),(8,t196496)])
theorem t176366_ok : checkTreeNode 12 85 13 [1,5,12,11,9,0,4,3,0,8,2] [] [] t176366 = true := by
  dsimp only [t176366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196494_ok,t196495_ok,t196496_ok]
  decide +kernel
def t176365 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t176365_ok : checkTreeNode 12 85 13 [1,5,0,11,9,0,4,3,0,8,2] [12] [] t176365 = true := by
  decide +kernel
def t176364 : CertTree := (.dual 10000 [(1333,p 0x44731458a41842082102),(667,p 0x111cc5162106)] [])
theorem t176364_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,4,3,12,8,2] [] [] t176364 = true := by
  decide +kernel
def t176363 : CertTree := (.conflictDup 1 3 5 7)
theorem t176363_ok : checkTreeNode 12 85 13 [1,5,11,0,9,12,4,3,0,8,2] [] [] t176363 = true := by
  decide +kernel
def t176362 : CertTree := (.branch false t196491 [(5,t196492),(8,t196493)])
theorem t176362_ok : checkTreeNode 12 85 13 [1,5,11,12,9,0,4,3,0,8,2] [] [] t176362 = true := by
  dsimp only [t176362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196491_ok,t196492_ok,t196493_ok]
  decide +kernel
def t176361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176361_ok : checkTreeNode 12 85 13 [1,5,11,0,9,0,4,3,0,8,2] [12] [] t176361 = true := by
  decide +kernel
def t176360 : CertTree := (.conflictDup 5 7 7 9)
theorem t176360_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,4,3,12,8,2] [] [] t176360 = true := by
  decide +kernel
def t176359 : CertTree := (.branch false t196488 [(2,t196489),(8,t196490)])
theorem t176359_ok : checkTreeNode 12 85 13 [1,5,0,9,12,11,4,3,0,8,2] [] [] t176359 = true := by
  dsimp only [t176359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196488_ok,t196489_ok,t196490_ok]
  decide +kernel
def t176358 : CertTree := (.conflictDup 0 3 5 8)
theorem t176358_ok : checkTreeNode 12 85 13 [1,5,12,9,0,11,4,3,0,8,2] [] [] t176358 = true := by
  decide +kernel
def t176357 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176357_ok : checkTreeNode 12 85 13 [1,5,0,9,0,11,4,3,0,8,2] [12] [] t176357 = true := by
  decide +kernel
def t176356 : CertTree := (.conflictDup 3 5 8 10)
theorem t176356_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,4,3,12,8,2] [] [] t176356 = true := by
  decide +kernel
def t176355 : CertTree := (.branch false t196485 [(2,t196486),(8,t196487)])
theorem t176355_ok : checkTreeNode 12 85 13 [1,5,0,9,11,12,4,3,0,8,2] [] [] t176355 = true := by
  dsimp only [t176355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196485_ok,t196486_ok,t196487_ok]
  decide +kernel
def t176354 : CertTree := (.branch false t196482 [(5,t196483),(8,t196484)])
theorem t176354_ok : checkTreeNode 12 85 13 [1,5,12,9,11,0,4,3,0,8,2] [] [] t176354 = true := by
  dsimp only [t176354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196482_ok,t196483_ok,t196484_ok]
  decide +kernel
def t176353 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t176353_ok : checkTreeNode 12 85 13 [1,5,0,9,11,0,4,3,0,8,2] [12] [] t176353 = true := by
  decide +kernel
def t176352 : CertTree := (.conflictDup 2 4 8 10)
theorem t176352_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,4,3,12,8,2] [] [] t176352 = true := by
  decide +kernel
def t176351 : CertTree := (.conflictDup 1 3 5 7)
theorem t176351_ok : checkTreeNode 12 85 13 [1,5,11,9,0,12,4,3,0,8,2] [] [] t176351 = true := by
  decide +kernel
def t176350 : CertTree := (.branch false t196479 [(5,t196480),(8,t196481)])
theorem t176350_ok : checkTreeNode 12 85 13 [1,5,11,9,12,0,4,3,0,8,2] [] [] t176350 = true := by
  dsimp only [t176350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196479_ok,t196480_ok,t196481_ok]
  decide +kernel
def t176349 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176349_ok : checkTreeNode 12 85 13 [1,5,11,9,0,0,4,3,0,8,2] [12] [] t176349 = true := by
  decide +kernel
def t176348 : CertTree := (.conflictDup 0 3 7 9)
theorem t176348_ok : checkTreeNode 12 85 13 [1,5,9,0,11,0,4,3,12,8,2] [] [] t176348 = true := by
  decide +kernel
def t176347 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t176347_ok : checkTreeNode 12 85 13 [1,5,9,0,11,12,4,3,0,8,2] [] [] t176347 = true := by
  decide +kernel
def t176346 : CertTree := (.branch false t196476 [(5,t196477),(8,t196478)])
theorem t176346_ok : checkTreeNode 12 85 13 [1,5,9,12,11,0,4,3,0,8,2] [] [] t176346 = true := by
  dsimp only [t176346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196476_ok,t196477_ok,t196478_ok]
  decide +kernel
def t176345 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176345_ok : checkTreeNode 12 85 13 [1,5,9,0,11,0,4,3,0,8,2] [12] [] t176345 = true := by
  decide +kernel
def t176344 : CertTree := (.conflictDup 2 4 8 10)
theorem t176344_ok : checkTreeNode 12 85 13 [1,5,9,11,0,0,4,3,12,8,2] [] [] t176344 = true := by
  decide +kernel
def t176343 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t176343_ok : checkTreeNode 12 85 13 [1,5,9,11,0,12,4,3,0,8,2] [] [] t176343 = true := by
  decide +kernel
def t176342 : CertTree := (.branch false t196473 [(5,t196474),(8,t196475)])
theorem t176342_ok : checkTreeNode 12 85 13 [1,5,9,11,12,0,4,3,0,8,2] [] [] t176342 = true := by
  dsimp only [t176342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196473_ok,t196474_ok,t196475_ok]
  decide +kernel
def t176341 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176341_ok : checkTreeNode 12 85 13 [1,5,9,11,0,0,4,3,0,8,2] [12] [] t176341 = true := by
  decide +kernel
def t176340 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t176340_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,4,3,12,9,2] [] [] t176340 = true := by
  decide +kernel
def t176339 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t176339_ok : checkTreeNode 12 85 13 [1,5,0,12,8,10,4,3,0,9,2] [] [] t176339 = true := by
  decide +kernel
def t176338 : CertTree := (.conflictDup 1 3 5 8)
theorem t176338_ok : checkTreeNode 12 85 13 [1,5,12,0,8,10,4,3,0,9,2] [] [] t176338 = true := by
  decide +kernel
def t176337 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176337_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,4,3,0,9,2] [12] [] t176337 = true := by
  decide +kernel
def t176336 : CertTree := (.conflictDup 1 3 7 9)
theorem t176336_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,4,3,12,9,2] [] [] t176336 = true := by
  decide +kernel
def t176335 : CertTree := (.conflictDup 0 3 5 7)
theorem t176335_ok : checkTreeNode 12 85 13 [1,5,10,0,8,12,4,3,0,9,2] [] [] t176335 = true := by
  decide +kernel
def t176334 : CertTree := (.branch false t196470 [(5,t196471),(8,t196472)])
theorem t176334_ok : checkTreeNode 12 85 13 [1,5,10,12,8,0,4,3,0,9,2] [] [] t176334 = true := by
  dsimp only [t176334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196470_ok,t196471_ok,t196472_ok]
  decide +kernel
def t176333 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176333_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,4,3,0,9,2] [12] [] t176333 = true := by
  decide +kernel
def t176332 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176332_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,4,3,12,9,2] [] [] t176332 = true := by
  decide +kernel
def t176331 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t176331_ok : checkTreeNode 12 85 13 [1,5,0,8,12,10,4,3,0,9,2] [] [] t176331 = true := by
  decide +kernel
def t176330 : CertTree := (.conflictDup 1 3 5 8)
theorem t176330_ok : checkTreeNode 12 85 13 [1,5,12,8,0,10,4,3,0,9,2] [] [] t176330 = true := by
  decide +kernel
def t176329 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176329_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,4,3,0,9,2] [12] [] t176329 = true := by
  decide +kernel
def t176328 : CertTree := (.conflictDup 1 4 8 11)
theorem t176328_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,4,3,12,9,2] [] [] t176328 = true := by
  decide +kernel
def t176327 : CertTree := (.conflictDup 0 3 5 7)
theorem t176327_ok : checkTreeNode 12 85 13 [1,5,10,8,0,12,4,3,0,9,2] [] [] t176327 = true := by
  decide +kernel
def t176326 : CertTree := (.branch false t196467 [(5,t196468),(8,t196469)])
theorem t176326_ok : checkTreeNode 12 85 13 [1,5,10,8,12,0,4,3,0,9,2] [] [] t176326 = true := by
  dsimp only [t176326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196467_ok,t196468_ok,t196469_ok]
  decide +kernel
def t176325 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176325_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,4,3,0,9,2] [12] [] t176325 = true := by
  decide +kernel
def t142961 : CertTree := (.dual 10003 [(714,p 0x990628d2c418820c2),(715,p 0x88e628d2c418820c2)] [])
theorem t142961_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,4,3,11,8,2] [] [] t142961 = true := by
  decide +kernel
def t142960 : CertTree := (.branch false t176369 [(2,t176370),(3,t176371),(8,t176372)])
theorem t142960_ok : checkTreeNode 12 85 12 [1,5,0,0,9,11,4,3,0,8,2] [] [] t142960 = true := by
  dsimp only [t142960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176369_ok,t176370_ok,t176371_ok,t176372_ok]
  decide +kernel
def t142959 : CertTree := (.branch false t176365 [(2,t176366),(5,t176367),(8,t176368)])
theorem t142959_ok : checkTreeNode 12 85 12 [1,5,0,11,9,0,4,3,0,8,2] [] [] t142959 = true := by
  dsimp only [t142959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176365_ok,t176366_ok,t176367_ok,t176368_ok]
  decide +kernel
def t142958 : CertTree := (.branch false t176361 [(3,t176362),(5,t176363),(8,t176364)])
theorem t142958_ok : checkTreeNode 12 85 12 [1,5,11,0,9,0,4,3,0,8,2] [] [] t142958 = true := by
  dsimp only [t142958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176361_ok,t176362_ok,t176363_ok,t176364_ok]
  decide +kernel
def t142957 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t142957_ok : checkTreeNode 12 85 12 [1,5,0,0,9,0,4,3,0,8,2] [11] [] t142957 = true := by
  decide +kernel
def t142956 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t142956_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,4,3,11,8,2] [] [] t142956 = true := by
  decide +kernel
def t142955 : CertTree := (.branch false t176357 [(2,t176358),(4,t176359),(8,t176360)])
theorem t142955_ok : checkTreeNode 12 85 12 [1,5,0,9,0,11,4,3,0,8,2] [] [] t142955 = true := by
  dsimp only [t142955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176357_ok,t176358_ok,t176359_ok,t176360_ok]
  decide +kernel
def t142954 : CertTree := (.branch false t176353 [(2,t176354),(5,t176355),(8,t176356)])
theorem t142954_ok : checkTreeNode 12 85 12 [1,5,0,9,11,0,4,3,0,8,2] [] [] t142954 = true := by
  dsimp only [t142954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176353_ok,t176354_ok,t176355_ok,t176356_ok]
  decide +kernel
def t142953 : CertTree := (.branch false t176349 [(4,t176350),(5,t176351),(8,t176352)])
theorem t142953_ok : checkTreeNode 12 85 12 [1,5,11,9,0,0,4,3,0,8,2] [] [] t142953 = true := by
  dsimp only [t142953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176349_ok,t176350_ok,t176351_ok,t176352_ok]
  decide +kernel
def t142952 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t142952_ok : checkTreeNode 12 85 12 [1,5,0,9,0,0,4,3,0,8,2] [11] [] t142952 = true := by
  decide +kernel
def t142951 : CertTree := (.conflictDup 1 3 7 9)
theorem t142951_ok : checkTreeNode 12 85 12 [1,5,9,0,0,0,4,3,11,8,2] [] [] t142951 = true := by
  decide +kernel
def t142950 : CertTree := (.conflictDup 0 3 5 7)
theorem t142950_ok : checkTreeNode 12 85 12 [1,5,9,0,0,11,4,3,0,8,2] [] [] t142950 = true := by
  decide +kernel
def t142949 : CertTree := (.branch false t176345 [(3,t176346),(5,t176347),(8,t176348)])
theorem t142949_ok : checkTreeNode 12 85 12 [1,5,9,0,11,0,4,3,0,8,2] [] [] t142949 = true := by
  dsimp only [t142949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176345_ok,t176346_ok,t176347_ok,t176348_ok]
  decide +kernel
def t142948 : CertTree := (.branch false t176341 [(4,t176342),(5,t176343),(8,t176344)])
theorem t142948_ok : checkTreeNode 12 85 12 [1,5,9,11,0,0,4,3,0,8,2] [] [] t142948 = true := by
  dsimp only [t142948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176341_ok,t176342_ok,t176343_ok,t176344_ok]
  decide +kernel
def t142947 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t142947_ok : checkTreeNode 12 85 12 [1,5,9,0,0,0,4,3,0,8,2] [11] [] t142947 = true := by
  decide +kernel
def t142946 : CertTree := (.branch false t176337 [(2,t176338),(3,t176339),(8,t176340)])
theorem t142946_ok : checkTreeNode 12 85 12 [1,5,0,0,8,10,4,3,0,9,2] [] [] t142946 = true := by
  dsimp only [t142946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176337_ok,t176338_ok,t176339_ok,t176340_ok]
  decide +kernel
def t142945 : CertTree := (.branch false t176333 [(3,t176334),(5,t176335),(8,t176336)])
theorem t142945_ok : checkTreeNode 12 85 12 [1,5,10,0,8,0,4,3,0,9,2] [] [] t142945 = true := by
  dsimp only [t142945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176333_ok,t176334_ok,t176335_ok,t176336_ok]
  decide +kernel
def t142944 : CertTree := (.conflictDup 1 3 7 9)
theorem t142944_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,4,3,11,10,2] [] [] t142944 = true := by
  decide +kernel
def t142943 : CertTree := (.conflictDup 0 3 5 7)
theorem t142943_ok : checkTreeNode 12 85 12 [1,5,9,0,8,11,4,3,0,10,2] [] [] t142943 = true := by
  decide +kernel
def t142942 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c83144188)] [])
theorem t142942_ok : checkTreeNode 12 85 12 [1,5,9,11,8,0,4,3,0,10,2] [] [] t142942 = true := by
  decide +kernel
def t142941 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t142941_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,4,3,0,10,2] [11] [] t142941 = true := by
  decide +kernel
def t142940 : CertTree := (.branch false t176329 [(2,t176330),(4,t176331),(8,t176332)])
theorem t142940_ok : checkTreeNode 12 85 12 [1,5,0,8,0,10,4,3,0,9,2] [] [] t142940 = true := by
  dsimp only [t142940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176329_ok,t176330_ok,t176331_ok,t176332_ok]
  decide +kernel
def t142939 : CertTree := (.branch false t176325 [(4,t176326),(5,t176327),(8,t176328)])
theorem t142939_ok : checkTreeNode 12 85 12 [1,5,10,8,0,0,4,3,0,9,2] [] [] t142939 = true := by
  dsimp only [t142939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176325_ok,t176326_ok,t176327_ok,t176328_ok]
  decide +kernel
def t142938 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t142938_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,4,3,11,10,2] [] [] t142938 = true := by
  decide +kernel
def t142937 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c418820c2),(2,p 0x18c6)] [])
theorem t142937_ok : checkTreeNode 12 85 12 [1,5,0,8,11,9,4,3,0,10,2] [] [] t142937 = true := by
  decide +kernel
def t142936 : CertTree := (.conflictDup 1 3 5 8)
theorem t142936_ok : checkTreeNode 12 85 12 [1,5,11,8,0,9,4,3,0,10,2] [] [] t142936 = true := by
  decide +kernel
def t142935 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142935_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,4,3,0,10,2] [11] [] t142935 = true := by
  decide +kernel
def t142934 : CertTree := (.conflictDup 0 4 8 11)
theorem t142934_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,4,3,11,10,2] [] [] t142934 = true := by
  decide +kernel
def t142933 : CertTree := (.conflictDup 0 3 5 7)
theorem t142933_ok : checkTreeNode 12 85 12 [1,5,9,8,0,11,4,3,0,10,2] [] [] t142933 = true := by
  decide +kernel
def t142932 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c83144188)] [])
theorem t142932_ok : checkTreeNode 12 85 12 [1,5,9,8,11,0,4,3,0,10,2] [] [] t142932 = true := by
  decide +kernel
def t142931 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t142931_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,4,3,0,10,2] [11] [] t142931 = true := by
  decide +kernel
def t142930 : CertTree := (.conflictDup 0 3 7 9)
theorem t142930_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,4,3,11,10,2] [] [] t142930 = true := by
  decide +kernel
def t142929 : CertTree := (.dual 10000 [(3333,p 0x992940949c2108),(6667,p 0x2108)] [])
theorem t142929_ok : checkTreeNode 12 85 12 [1,5,8,0,9,11,4,3,0,10,2] [] [] t142929 = true := by
  decide +kernel
def t142928 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c83143988),(1,p 0x318c)] [])
theorem t142928_ok : checkTreeNode 12 85 12 [1,5,8,11,9,0,4,3,0,10,2] [] [] t142928 = true := by
  decide +kernel
def t142927 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t142927_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,4,3,0,10,2] [11] [] t142927 = true := by
  decide +kernel
def t142926 : CertTree := (.conflictDup 0 4 8 11)
theorem t142926_ok : checkTreeNode 12 85 12 [1,5,8,9,0,0,4,3,11,10,2] [] [] t142926 = true := by
  decide +kernel
def t142925 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t142925_ok : checkTreeNode 12 85 12 [1,5,8,9,0,11,4,3,0,10,2] [] [] t142925 = true := by
  decide +kernel
def t142924 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c83143988),(1,p 0x318c)] [])
theorem t142924_ok : checkTreeNode 12 85 12 [1,5,8,9,11,0,4,3,0,10,2] [] [] t142924 = true := by
  decide +kernel
def t142923 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t142923_ok : checkTreeNode 12 85 12 [1,5,8,9,0,0,4,3,0,10,2] [11] [] t142923 = true := by
  decide +kernel
def t103807 : CertTree := (.branch false t142957 [(2,t142958),(3,t142959),(5,t142960),(8,t142961)])
theorem t103807_ok : checkTreeNode 12 85 11 [1,5,0,0,9,0,4,3,0,8,2] [] [] t103807 = true := by
  dsimp only [t103807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142957_ok,t142958_ok,t142959_ok,t142960_ok,t142961_ok]
  decide +kernel
def t103806 : CertTree := (.branch false t142952 [(2,t142953),(4,t142954),(5,t142955),(8,t142956)])
theorem t103806_ok : checkTreeNode 12 85 11 [1,5,0,9,0,0,4,3,0,8,2] [] [] t103806 = true := by
  dsimp only [t103806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142952_ok,t142953_ok,t142954_ok,t142955_ok,t142956_ok]
  decide +kernel
def t103805 : CertTree := (.branch false t142947 [(3,t142948),(4,t142949),(5,t142950),(8,t142951)])
theorem t103805_ok : checkTreeNode 12 85 11 [1,5,9,0,0,0,4,3,0,8,2] [] [] t103805 = true := by
  dsimp only [t103805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142947_ok,t142948_ok,t142949_ok,t142950_ok,t142951_ok]
  decide +kernel
def t103804 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t103804_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,4,3,10,9,2] [] [] t103804 = true := by
  decide +kernel
def t103803 : CertTree := (.advance 9 11 t142946)
theorem t103803_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,4,3,0,9,2] [] [] t103803 = true := by
  dsimp only [t103803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142946_ok]
  decide +kernel
def t103802 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831441882c518828c2)] [])
theorem t103802_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,4,3,0,9,2] [] [] t103802 = true := by
  decide +kernel
def t103801 : CertTree := (.advance 9 11 t142945)
theorem t103801_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,4,3,0,9,2] [] [] t103801 = true := by
  dsimp only [t103801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142945_ok]
  decide +kernel
def t103800 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t103800_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,4,3,0,9,2] [10] [] t103800 = true := by
  decide +kernel
def t103799 : CertTree := (.branch false t142941 [(3,t142942),(5,t142943),(8,t142944)])
theorem t103799_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,4,3,0,10,2] [] [] t103799 = true := by
  dsimp only [t103799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142941_ok,t142942_ok,t142943_ok,t142944_ok]
  decide +kernel
def t103798 : CertTree := (.dual 10000 [(1111,p 0xb96a48b5205a8e4c831468a41852082902),(556,p 0xb528398c)] [])
theorem t103798_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,4,3,10,0,2] [] [] t103798 = true := by
  decide +kernel
def t103797 : CertTree := (.conflictDup 1 3 5 7)
theorem t103797_ok : checkTreeNode 12 85 11 [1,5,9,0,8,10,4,3,0,0,2] [] [] t103797 = true := by
  decide +kernel
def t103796 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t103796_ok : checkTreeNode 12 85 11 [1,5,9,10,8,0,4,3,0,0,2] [] [] t103796 = true := by
  decide +kernel
def t103795 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t103795_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,4,3,0,0,2] [10] [] t103795 = true := by
  decide +kernel
def t103794 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t103794_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,4,3,10,9,2] [] [] t103794 = true := by
  decide +kernel
def t103793 : CertTree := (.advance 9 11 t142940)
theorem t103793_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,4,3,0,9,2] [] [] t103793 = true := by
  dsimp only [t103793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142940_ok]
  decide +kernel
def t103792 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831441882c518828c2)] [])
theorem t103792_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,4,3,0,9,2] [] [] t103792 = true := by
  decide +kernel
def t103791 : CertTree := (.advance 9 11 t142939)
theorem t103791_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,4,3,0,9,2] [] [] t103791 = true := by
  dsimp only [t103791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142939_ok]
  decide +kernel
def t103790 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t103790_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,4,3,0,9,2] [10] [] t103790 = true := by
  decide +kernel
def t103789 : CertTree := (.branch false t142935 [(2,t142936),(4,t142937),(8,t142938)])
theorem t103789_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,4,3,0,10,2] [] [] t103789 = true := by
  dsimp only [t103789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142935_ok,t142936_ok,t142937_ok,t142938_ok]
  decide +kernel
def t103788 : CertTree := (.conflictDup 5 7 7 9)
theorem t103788_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,4,3,10,0,2] [] [] t103788 = true := by
  decide +kernel
def t103787 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t103787_ok : checkTreeNode 12 85 11 [1,5,0,8,10,9,4,3,0,0,2] [] [] t103787 = true := by
  decide +kernel
def t103786 : CertTree := (.conflictDup 0 3 5 8)
theorem t103786_ok : checkTreeNode 12 85 11 [1,5,10,8,0,9,4,3,0,0,2] [] [] t103786 = true := by
  decide +kernel
def t103785 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t103785_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,4,3,0,0,2] [10] [] t103785 = true := by
  decide +kernel
def t103784 : CertTree := (.branch false t142931 [(4,t142932),(5,t142933),(8,t142934)])
theorem t103784_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,4,3,0,10,2] [] [] t103784 = true := by
  dsimp only [t103784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142931_ok,t142932_ok,t142933_ok,t142934_ok]
  decide +kernel
def t103783 : CertTree := (.conflictDup 2 4 6 9)
theorem t103783_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,4,3,10,0,2] [] [] t103783 = true := by
  decide +kernel
def t103782 : CertTree := (.conflictDup 2 4 5 8)
theorem t103782_ok : checkTreeNode 12 85 11 [1,5,9,8,0,10,4,3,0,0,2] [] [] t103782 = true := by
  decide +kernel
def t103781 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t103781_ok : checkTreeNode 12 85 11 [1,5,9,8,10,0,4,3,0,0,2] [] [] t103781 = true := by
  decide +kernel
def t103780 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4d11ca40c51852882942),(1,p 0x5d72d281293913c62902946),(2,p 0x175cb4a089e3148),(3,p 0x5cb4a479a2948),(1,p 0x2d4a1a294a)] [])
theorem t103780_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,4,3,0,0,2] [10] [] t103780 = true := by
  decide +kernel
def t103779 : CertTree := (.branch false t142927 [(3,t142928),(5,t142929),(8,t142930)])
theorem t103779_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,4,3,0,10,2] [] [] t103779 = true := by
  dsimp only [t103779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142927_ok,t142928_ok,t142929_ok,t142930_ok]
  decide +kernel
def t103778 : CertTree := (.conflictDup 1 3 7 9)
theorem t103778_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,4,3,10,0,2] [] [] t103778 = true := by
  decide +kernel
def t103777 : CertTree := (.conflictDup 0 3 5 7)
theorem t103777_ok : checkTreeNode 12 85 11 [1,5,8,0,9,10,4,3,0,0,2] [] [] t103777 = true := by
  decide +kernel
def t103776 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t103776_ok : checkTreeNode 12 85 11 [1,5,8,10,9,0,4,3,0,0,2] [] [] t103776 = true := by
  decide +kernel
def t103775 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t103775_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,4,3,0,0,2] [10] [] t103775 = true := by
  decide +kernel
def t103774 : CertTree := (.branch false t142923 [(4,t142924),(5,t142925),(8,t142926)])
theorem t103774_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,4,3,0,10,2] [] [] t103774 = true := by
  dsimp only [t103774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142923_ok,t142924_ok,t142925_ok,t142926_ok]
  decide +kernel
def t103773 : CertTree := (.conflictDup 1 3 7 9)
theorem t103773_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,4,3,10,0,2] [] [] t103773 = true := by
  decide +kernel
def t103772 : CertTree := (.conflictDup 2 4 5 8)
theorem t103772_ok : checkTreeNode 12 85 11 [1,5,8,9,0,10,4,3,0,0,2] [] [] t103772 = true := by
  decide +kernel
def t103771 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t103771_ok : checkTreeNode 12 85 11 [1,5,8,9,10,0,4,3,0,0,2] [] [] t103771 = true := by
  decide +kernel
def t103770 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4d11ca40c51852882942),(1,p 0x5d72d281293913c62902946),(2,p 0x175cb4a089e3148),(3,p 0x5cb4a479a2948),(1,p 0x2d4a1a294a)] [])
theorem t103770_ok : checkTreeNode 12 85 11 [1,5,8,9,0,0,4,3,0,0,2] [10] [] t103770 = true := by
  decide +kernel
def t65906 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t65906_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,4,3,9,8,2] [] [] t65906 = true := by
  decide +kernel
def t65905 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c44d2c418820c2),(3,p 0x59218c6)] [])
theorem t65905_ok : checkTreeNode 12 85 10 [1,5,0,0,0,9,4,3,0,8,2] [] [] t65905 = true := by
  decide +kernel
def t65904 : CertTree := (.advance 9 11 t103807)
theorem t65904_ok : checkTreeNode 12 85 10 [1,5,0,0,9,0,4,3,0,8,2] [] [] t65904 = true := by
  dsimp only [t65904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103807_ok]
  decide +kernel
def t65903 : CertTree := (.advance 9 11 t103806)
theorem t65903_ok : checkTreeNode 12 85 10 [1,5,0,9,0,0,4,3,0,8,2] [] [] t65903 = true := by
  dsimp only [t65903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103806_ok]
  decide +kernel
def t65902 : CertTree := (.advance 9 11 t103805)
theorem t65902_ok : checkTreeNode 12 85 10 [1,5,9,0,0,0,4,3,0,8,2] [] [] t65902 = true := by
  dsimp only [t65902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103805_ok]
  decide +kernel
def t65901 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t65901_ok : checkTreeNode 12 85 10 [1,5,0,0,0,0,4,3,0,8,2] [9] [] t65901 = true := by
  decide +kernel
def t65900 : CertTree := (.branch false t103800 [(2,t103801),(3,t103802),(5,t103803),(8,t103804)])
theorem t65900_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,4,3,0,9,2] [] [] t65900 = true := by
  dsimp only [t65900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103800_ok,t103801_ok,t103802_ok,t103803_ok,t103804_ok]
  decide +kernel
def t65899 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c992628d2c518828c2)] [])
theorem t65899_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,4,3,9,0,2] [] [] t65899 = true := by
  decide +kernel
def t65898 : CertTree := (.dual 9999 [(147,p 0x175cb4a05a4e292612929134518828c2),(441,p 0x175cb4a05a4e29261292912c518828c2),(147,p 0xbae5a502d271293112c518828c2),(736,p 0x2e99294091c318818c2),(1029,p 0x2d4a1218c6)] [])
theorem t65898_ok : checkTreeNode 12 85 10 [1,5,0,0,8,9,4,3,0,0,2] [] [] t65898 = true := by
  decide +kernel
def t65897 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t65897_ok : checkTreeNode 12 85 10 [1,5,0,9,8,0,4,3,0,0,2] [] [] t65897 = true := by
  decide +kernel
def t65896 : CertTree := (.branch false t103795 [(3,t103796),(5,t103797),(8,t103798),(9,t103799)])
theorem t65896_ok : checkTreeNode 12 85 10 [1,5,9,0,8,0,4,3,0,0,2] [] [] t65896 = true := by
  dsimp only [t65896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103795_ok,t103796_ok,t103797_ok,t103798_ok,t103799_ok]
  decide +kernel
def t65895 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t65895_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,4,3,0,0,2] [9] [] t65895 = true := by
  decide +kernel
def t65894 : CertTree := (.branch false t103790 [(2,t103791),(4,t103792),(5,t103793),(8,t103794)])
theorem t65894_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,4,3,0,9,2] [] [] t65894 = true := by
  dsimp only [t65894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103790_ok,t103791_ok,t103792_ok,t103793_ok,t103794_ok]
  decide +kernel
def t65893 : CertTree := (.dual 10002 [(680,p 0x172d4916a40b51c9a2394834518828c2),(194,p 0x172d4916a40b51c9a239482c418820c2),(97,p 0x172d4916a40b51c99a29482c418820c2),(194,p 0x172d4916a40b51c99a294824418820c2)] [])
theorem t65893_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,4,3,9,0,2] [] [] t65893 = true := by
  decide +kernel
def t65892 : CertTree := (.branch false t103785 [(2,t103786),(4,t103787),(8,t103788),(9,t103789)])
theorem t65892_ok : checkTreeNode 12 85 10 [1,5,0,8,0,9,4,3,0,0,2] [] [] t65892 = true := by
  dsimp only [t65892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103785_ok,t103786_ok,t103787_ok,t103788_ok,t103789_ok]
  decide +kernel
def t65891 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t65891_ok : checkTreeNode 12 85 10 [1,5,0,8,9,0,4,3,0,0,2] [] [] t65891 = true := by
  decide +kernel
def t65890 : CertTree := (.branch false t103780 [(4,t103781),(5,t103782),(8,t103783),(9,t103784)])
theorem t65890_ok : checkTreeNode 12 85 10 [1,5,9,8,0,0,4,3,0,0,2] [] [] t65890 = true := by
  dsimp only [t65890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103780_ok,t103781_ok,t103782_ok,t103783_ok,t103784_ok]
  decide +kernel
def t65889 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t65889_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,4,3,0,0,2] [9] [] t65889 = true := by
  decide +kernel
def t65888 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t65888_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,4,3,0,9,2] [] [] t65888 = true := by
  decide +kernel
def t65887 : CertTree := (.dual 9998 [(526,p 0x172d4916a40b51c9a278c41852082902),(181,p 0x172d4916a40b51c9a258a41852082902),(115,p 0x172d4916a40b51c9a258a41842082102),(181,p 0x172d4916a40b51c8a258a41842082102),(148,p 0x2d4a225922106),(148,p 0xb5288962108),(543,p 0xb5286962108),(148,p 0x2d4a1a294a)] [])
theorem t65887_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,4,3,9,0,2] [] [] t65887 = true := by
  decide +kernel
def t65886 : CertTree := (.conflictDup 1 3 5 7)
theorem t65886_ok : checkTreeNode 12 85 10 [1,5,8,0,0,9,4,3,0,0,2] [] [] t65886 = true := by
  decide +kernel
def t65885 : CertTree := (.branch false t103775 [(3,t103776),(5,t103777),(8,t103778),(9,t103779)])
theorem t65885_ok : checkTreeNode 12 85 10 [1,5,8,0,9,0,4,3,0,0,2] [] [] t65885 = true := by
  dsimp only [t65885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103775_ok,t103776_ok,t103777_ok,t103778_ok,t103779_ok]
  decide +kernel
def t65884 : CertTree := (.branch false t103770 [(4,t103771),(5,t103772),(8,t103773),(9,t103774)])
theorem t65884_ok : checkTreeNode 12 85 10 [1,5,8,9,0,0,4,3,0,0,2] [] [] t65884 = true := by
  dsimp only [t65884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103770_ok,t103771_ok,t103772_ok,t103773_ok,t103774_ok]
  decide +kernel
def t65883 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a278c41852082902),(1,p 0x2eb96940949c89e68a41842082102),(2,p 0x175cb4a089e68841842082102),(3,p 0x5cb4a479a2908),(1,p 0xb5286962108)] [])
theorem t65883_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,4,3,0,0,2] [9] [] t65883 = true := by
  decide +kernel
def t35385 : CertTree := (.branch false t65901 [(2,t65902),(3,t65903),(4,t65904),(5,t65905),(8,t65906)])
theorem t35385_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,4,3,0,8,2] [] [] t35385 = true := by
  dsimp only [t35385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65901_ok,t65902_ok,t65903_ok,t65904_ok,t65905_ok,t65906_ok]
  decide +kernel
def t35384 : CertTree := (.dual 10001 [(88,p 0x2e5a922d4816a3974d134518828c2),(131,p 0x2e5a922d4816a3934cf34518828c2),(307,p 0x2e5a922d4816a39344f34518828c2),(88,p 0x2e5a922d4816a39344f2c418820c2),(132,p 0x2e5a922d4816a39344d2c418820c2),(350,p 0x2e5a922d4816a3913cb2c418820c2),(132,p 0x2e5a922d4816a3913cb24318818c2)] [])
theorem t35384_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,4,3,8,0,2] [] [] t35384 = true := by
  decide +kernel
def t35383 : CertTree := (.dual 10000 [(227,p 0x2eb96940b49c4a4c4512c518828c2),(682,p 0x2eb96940b49c4a4c4512c418820c2),(909,p 0x2e4a522c91c318818c2),(455,p 0xb52859218c6)] [])
theorem t35383_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,4,3,0,0,2] [] [] t35383 = true := by
  decide +kernel
def t35382 : CertTree := (.branch false t65895 [(2,t65896),(3,t65897),(5,t65898),(8,t65899),(9,t65900)])
theorem t35382_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,4,3,0,0,2] [] [] t35382 = true := by
  dsimp only [t35382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65895_ok,t65896_ok,t65897_ok,t65898_ok,t65899_ok,t65900_ok]
  decide +kernel
def t35381 : CertTree := (.branch false t65889 [(2,t65890),(4,t65891),(5,t65892),(8,t65893),(9,t65894)])
theorem t35381_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,4,3,0,0,2] [] [] t35381 = true := by
  dsimp only [t35381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65889_ok,t65890_ok,t65891_ok,t65892_ok,t65893_ok,t65894_ok]
  decide +kernel
def t35380 : CertTree := (.branch false t65883 [(3,t65884),(4,t65885),(5,t65886),(8,t65887),(9,t65888)])
theorem t35380_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,4,3,0,0,2] [] [] t35380 = true := by
  dsimp only [t35380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65883_ok,t65884_ok,t65885_ok,t65886_ok,t65887_ok,t65888_ok]
  decide +kernel
def t35379 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t35379_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,4,3,0,0,2] [8] [] t35379 = true := by
  decide +kernel
def t17923 : CertTree := (.branch false t35379 [(2,t35380),(3,t35381),(4,t35382),(5,t35383),(8,t35384),(9,t35385)])
theorem t17923_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,4,3,0,0,2] [] [] t17923 = true := by
  dsimp only [t17923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35379_ok,t35380_ok,t35381_ok,t35382_ok,t35383_ok,t35384_ok,t35385_ok]
  decide +kernel
def t8396 : CertTree := (.advance 6 8 t17923)
theorem t8396_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,4,3,0,0,2] [] [] t8396 = true := by
  dsimp only [t8396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17923_ok]
  decide +kernel
def t3158 : CertTree := (.advance 0 2 t8396)
theorem t3158_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,4,3,0,0,2] [] [] t3158 = true := by
  dsimp only [t3158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8396_ok]
  decide +kernel
end Pure12L85
