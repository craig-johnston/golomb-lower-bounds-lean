import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201865 : CertTree := (.conflictDup 0 4 7 10)
theorem t201865_ok : checkTreeNode 12 85 15 [1,2,14,7,10,12,8,13,6,5,4] [] [] t201865 = true := by
  decide +kernel
def t201864 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201864_ok : checkTreeNode 12 85 15 [1,2,0,7,10,12,8,13,6,5,4] [14] [] t201864 = true := by
  decide +kernel
def t187378 : CertTree := (.conflictDup 3 5 6 8)
theorem t187378_ok : checkTreeNode 12 85 14 [1,2,0,12,8,10,7,13,6,5,4] [] [] t187378 = true := by
  decide +kernel
def t187377 : CertTree := (.conflictDup 1 3 8 11)
theorem t187377_ok : checkTreeNode 12 85 14 [1,2,13,12,8,10,7,0,6,5,4] [] [] t187377 = true := by
  decide +kernel
def t187376 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187376_ok : checkTreeNode 12 85 14 [1,2,0,12,8,10,7,0,6,5,4] [13] [] t187376 = true := by
  decide +kernel
def t187375 : CertTree := (.conflictDup 5 7 7 9)
theorem t187375_ok : checkTreeNode 12 85 14 [1,2,0,10,8,12,7,13,6,5,4] [] [] t187375 = true := by
  decide +kernel
def t187374 : CertTree := (.conflictDup 1 3 8 11)
theorem t187374_ok : checkTreeNode 12 85 14 [1,2,13,10,8,12,7,0,6,5,4] [] [] t187374 = true := by
  decide +kernel
def t187373 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187373_ok : checkTreeNode 12 85 14 [1,2,0,10,8,12,7,0,6,5,4] [13] [] t187373 = true := by
  decide +kernel
def t187372 : CertTree := (.conflictDup 4 6 7 10)
theorem t187372_ok : checkTreeNode 12 85 14 [1,2,0,8,13,10,7,12,6,5,4] [] [] t187372 = true := by
  decide +kernel
def t187371 : CertTree := (.conflictDup 1 3 8 11)
theorem t187371_ok : checkTreeNode 12 85 14 [1,2,13,8,0,10,7,12,6,5,4] [] [] t187371 = true := by
  decide +kernel
def t187370 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187370_ok : checkTreeNode 12 85 14 [1,2,0,8,0,10,7,12,6,5,4] [13] [] t187370 = true := by
  decide +kernel
def t187369 : CertTree := (.conflictDup 3 5 6 8)
theorem t187369_ok : checkTreeNode 12 85 14 [1,2,0,8,12,10,7,13,6,5,4] [] [] t187369 = true := by
  decide +kernel
def t187368 : CertTree := (.conflictDup 1 3 8 11)
theorem t187368_ok : checkTreeNode 12 85 14 [1,2,13,8,12,10,7,0,6,5,4] [] [] t187368 = true := by
  decide +kernel
def t187367 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187367_ok : checkTreeNode 12 85 14 [1,2,0,8,12,10,7,0,6,5,4] [13] [] t187367 = true := by
  decide +kernel
def t187366 : CertTree := (.conflictDup 5 7 7 9)
theorem t187366_ok : checkTreeNode 12 85 14 [1,2,0,8,10,12,7,13,6,5,4] [] [] t187366 = true := by
  decide +kernel
def t187365 : CertTree := (.conflictDup 1 3 8 11)
theorem t187365_ok : checkTreeNode 12 85 14 [1,2,13,8,10,12,7,0,6,5,4] [] [] t187365 = true := by
  decide +kernel
def t187364 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187364_ok : checkTreeNode 12 85 14 [1,2,0,8,10,12,7,0,6,5,4] [13] [] t187364 = true := by
  decide +kernel
def t187363 : CertTree := (.conflictDup 3 5 7 10)
theorem t187363_ok : checkTreeNode 12 85 14 [1,2,0,8,13,7,12,10,6,5,4] [] [] t187363 = true := by
  decide +kernel
def t187362 : CertTree := (.conflictDup 1 3 8 11)
theorem t187362_ok : checkTreeNode 12 85 14 [1,2,13,8,0,7,12,10,6,5,4] [] [] t187362 = true := by
  decide +kernel
def t187361 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187361_ok : checkTreeNode 12 85 14 [1,2,0,8,0,7,12,10,6,5,4] [13] [] t187361 = true := by
  decide +kernel
def t187360 : CertTree := (.conflictDup 3 5 5 7)
theorem t187360_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,13,10,6,5,4] [] [] t187360 = true := by
  decide +kernel
def t187359 : CertTree := (.conflictDup 1 3 8 11)
theorem t187359_ok : checkTreeNode 12 85 14 [1,2,13,8,12,7,0,10,6,5,4] [] [] t187359 = true := by
  decide +kernel
def t187358 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187358_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,0,10,6,5,4] [13] [] t187358 = true := by
  decide +kernel
def t187357 : CertTree := (.conflictDup 3 6 6 9)
theorem t187357_ok : checkTreeNode 12 85 14 [1,2,0,8,13,7,10,12,6,5,4] [] [] t187357 = true := by
  decide +kernel
def t187356 : CertTree := (.conflictDup 1 3 8 11)
theorem t187356_ok : checkTreeNode 12 85 14 [1,2,13,8,0,7,10,12,6,5,4] [] [] t187356 = true := by
  decide +kernel
def t187355 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187355_ok : checkTreeNode 12 85 14 [1,2,0,8,0,7,10,12,6,5,4] [13] [] t187355 = true := by
  decide +kernel
def t187354 : CertTree := (.conflictDup 4 6 7 9)
theorem t187354_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,10,13,6,5,4] [] [] t187354 = true := by
  decide +kernel
def t187353 : CertTree := (.conflictDup 1 3 8 11)
theorem t187353_ok : checkTreeNode 12 85 14 [1,2,13,8,12,7,10,0,6,5,4] [] [] t187353 = true := by
  decide +kernel
def t187352 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187352_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,10,0,6,5,4] [13] [] t187352 = true := by
  decide +kernel
def t187351 : CertTree := (.conflictDup 5 7 7 9)
theorem t187351_ok : checkTreeNode 12 85 14 [1,2,0,8,10,7,12,13,6,5,4] [] [] t187351 = true := by
  decide +kernel
def t187350 : CertTree := (.conflictDup 1 3 8 11)
theorem t187350_ok : checkTreeNode 12 85 14 [1,2,13,8,10,7,12,0,6,5,4] [] [] t187350 = true := by
  decide +kernel
def t187349 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187349_ok : checkTreeNode 12 85 14 [1,2,0,8,10,7,12,0,6,5,4] [13] [] t187349 = true := by
  decide +kernel
def t187348 : CertTree := (.conflictDup 3 5 7 9)
theorem t187348_ok : checkTreeNode 12 85 14 [1,2,0,12,7,10,8,13,6,5,4] [] [] t187348 = true := by
  decide +kernel
def t187347 : CertTree := (.conflictDup 1 3 8 11)
theorem t187347_ok : checkTreeNode 12 85 14 [1,2,13,12,7,10,8,0,6,5,4] [] [] t187347 = true := by
  decide +kernel
def t187346 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187346_ok : checkTreeNode 12 85 14 [1,2,0,12,7,10,8,0,6,5,4] [13] [] t187346 = true := by
  decide +kernel
def t187345 : CertTree := (.conflictDup 4 6 6 8)
theorem t187345_ok : checkTreeNode 12 85 14 [1,2,0,10,7,13,8,12,6,5,4] [] [] t187345 = true := by
  decide +kernel
def t187344 : CertTree := (.conflictDup 1 3 8 11)
theorem t187344_ok : checkTreeNode 12 85 14 [1,2,13,10,7,0,8,12,6,5,4] [] [] t187344 = true := by
  decide +kernel
def t187343 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187343_ok : checkTreeNode 12 85 14 [1,2,0,10,7,0,8,12,6,5,4] [13] [] t187343 = true := by
  decide +kernel
def t187342 : CertTree := (.conflictDup 4 6 7 9)
theorem t187342_ok : checkTreeNode 12 85 14 [1,2,0,10,7,12,8,13,6,5,4] [] [] t187342 = true := by
  decide +kernel
def t187341 : CertTree := (.conflictDup 1 3 8 11)
theorem t187341_ok : checkTreeNode 12 85 14 [1,2,13,10,7,12,8,0,6,5,4] [] [] t187341 = true := by
  decide +kernel
def t187340 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187340_ok : checkTreeNode 12 85 14 [1,2,0,10,7,12,8,0,6,5,4] [13] [] t187340 = true := by
  decide +kernel
def t187339 : CertTree := (.conflictDup 3 5 7 9)
theorem t187339_ok : checkTreeNode 12 85 14 [1,2,0,7,12,10,8,13,6,5,4] [] [] t187339 = true := by
  decide +kernel
def t187338 : CertTree := (.conflictDup 1 3 8 11)
theorem t187338_ok : checkTreeNode 12 85 14 [1,2,13,7,12,10,8,0,6,5,4] [] [] t187338 = true := by
  decide +kernel
def t187337 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187337_ok : checkTreeNode 12 85 14 [1,2,0,7,12,10,8,0,6,5,4] [13] [] t187337 = true := by
  decide +kernel
def t187336 : CertTree := (.conflictDup 4 6 7 10)
theorem t187336_ok : checkTreeNode 12 85 14 [1,2,0,7,10,13,8,12,6,5,4] [] [] t187336 = true := by
  decide +kernel
def t187335 : CertTree := (.conflictDup 1 3 8 11)
theorem t187335_ok : checkTreeNode 12 85 14 [1,2,13,7,10,0,8,12,6,5,4] [] [] t187335 = true := by
  decide +kernel
def t187334 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187334_ok : checkTreeNode 12 85 14 [1,2,0,7,10,0,8,12,6,5,4] [13] [] t187334 = true := by
  decide +kernel
def t187333 : CertTree := (.branch false t201864 [(2,t201865)])
theorem t187333_ok : checkTreeNode 12 85 14 [1,2,0,7,10,12,8,13,6,5,4] [] [] t187333 = true := by
  dsimp only [t187333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201864_ok,t201865_ok]
  decide +kernel
def t187332 : CertTree := (.conflictDup 1 3 8 11)
theorem t187332_ok : checkTreeNode 12 85 14 [1,2,13,7,10,12,8,0,6,5,4] [] [] t187332 = true := by
  decide +kernel
def t187331 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187331_ok : checkTreeNode 12 85 14 [1,2,0,7,10,12,8,0,6,5,4] [13] [] t187331 = true := by
  decide +kernel
def t187330 : CertTree := (.conflictDup 3 5 7 9)
theorem t187330_ok : checkTreeNode 12 85 14 [1,2,0,7,12,8,10,13,6,5,4] [] [] t187330 = true := by
  decide +kernel
def t187329 : CertTree := (.conflictDup 1 3 8 11)
theorem t187329_ok : checkTreeNode 12 85 14 [1,2,13,7,12,8,10,0,6,5,4] [] [] t187329 = true := by
  decide +kernel
def t187328 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187328_ok : checkTreeNode 12 85 14 [1,2,0,7,12,8,10,0,6,5,4] [13] [] t187328 = true := by
  decide +kernel
def t187327 : CertTree := (.conflictDup 3 6 6 8)
theorem t187327_ok : checkTreeNode 12 85 14 [1,2,0,7,10,8,12,13,6,5,4] [] [] t187327 = true := by
  decide +kernel
def t187326 : CertTree := (.conflictDup 1 3 8 11)
theorem t187326_ok : checkTreeNode 12 85 14 [1,2,13,7,10,8,12,0,6,5,4] [] [] t187326 = true := by
  decide +kernel
def t187325 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187325_ok : checkTreeNode 12 85 14 [1,2,0,7,10,8,12,0,6,5,4] [13] [] t187325 = true := by
  decide +kernel
def t159784 : CertTree := (.conflictDup 4 6 7 9)
theorem t159784_ok : checkTreeNode 12 85 13 [1,2,0,0,8,10,7,12,6,5,4] [] [] t159784 = true := by
  decide +kernel
def t159783 : CertTree := (.branch false t187376 [(2,t187377),(7,t187378)])
theorem t159783_ok : checkTreeNode 12 85 13 [1,2,0,12,8,10,7,0,6,5,4] [] [] t159783 = true := by
  dsimp only [t159783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187376_ok,t187377_ok,t187378_ok]
  decide +kernel
def t159782 : CertTree := (.conflictDup 0 3 8 11)
theorem t159782_ok : checkTreeNode 12 85 13 [1,2,12,0,8,10,7,0,6,5,4] [] [] t159782 = true := by
  decide +kernel
def t159781 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t159781_ok : checkTreeNode 12 85 13 [1,2,0,0,8,10,7,0,6,5,4] [12] [] t159781 = true := by
  decide +kernel
def t159780 : CertTree := (.conflictDup 3 5 7 9)
theorem t159780_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,7,12,6,5,4] [] [] t159780 = true := by
  decide +kernel
def t159779 : CertTree := (.branch false t187373 [(2,t187374),(7,t187375)])
theorem t159779_ok : checkTreeNode 12 85 13 [1,2,0,10,8,12,7,0,6,5,4] [] [] t159779 = true := by
  dsimp only [t159779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187373_ok,t187374_ok,t187375_ok]
  decide +kernel
def t159778 : CertTree := (.conflictDup 0 3 8 11)
theorem t159778_ok : checkTreeNode 12 85 13 [1,2,12,10,8,0,7,0,6,5,4] [] [] t159778 = true := by
  decide +kernel
def t159777 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t159777_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,7,0,6,5,4] [12] [] t159777 = true := by
  decide +kernel
def t159776 : CertTree := (.branch false t187370 [(2,t187371),(4,t187372)])
theorem t159776_ok : checkTreeNode 12 85 13 [1,2,0,8,0,10,7,12,6,5,4] [] [] t159776 = true := by
  dsimp only [t159776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187370_ok,t187371_ok,t187372_ok]
  decide +kernel
def t159775 : CertTree := (.branch false t187367 [(2,t187368),(7,t187369)])
theorem t159775_ok : checkTreeNode 12 85 13 [1,2,0,8,12,10,7,0,6,5,4] [] [] t159775 = true := by
  dsimp only [t159775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187367_ok,t187368_ok,t187369_ok]
  decide +kernel
def t159774 : CertTree := (.conflictDup 0 3 8 11)
theorem t159774_ok : checkTreeNode 12 85 13 [1,2,12,8,0,10,7,0,6,5,4] [] [] t159774 = true := by
  decide +kernel
def t159773 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159773_ok : checkTreeNode 12 85 13 [1,2,0,8,0,10,7,0,6,5,4] [12] [] t159773 = true := by
  decide +kernel
def t159772 : CertTree := (.conflictDup 3 5 7 9)
theorem t159772_ok : checkTreeNode 12 85 13 [1,2,0,8,10,0,7,12,6,5,4] [] [] t159772 = true := by
  decide +kernel
def t159771 : CertTree := (.branch false t187364 [(2,t187365),(7,t187366)])
theorem t159771_ok : checkTreeNode 12 85 13 [1,2,0,8,10,12,7,0,6,5,4] [] [] t159771 = true := by
  dsimp only [t159771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187364_ok,t187365_ok,t187366_ok]
  decide +kernel
def t159770 : CertTree := (.conflictDup 0 3 8 11)
theorem t159770_ok : checkTreeNode 12 85 13 [1,2,12,8,10,0,7,0,6,5,4] [] [] t159770 = true := by
  decide +kernel
def t159769 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t159769_ok : checkTreeNode 12 85 13 [1,2,0,8,10,0,7,0,6,5,4] [12] [] t159769 = true := by
  decide +kernel
def t159768 : CertTree := (.branch false t187361 [(2,t187362),(4,t187363)])
theorem t159768_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,12,10,6,5,4] [] [] t159768 = true := by
  dsimp only [t159768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187361_ok,t187362_ok,t187363_ok]
  decide +kernel
def t159767 : CertTree := (.branch false t187358 [(2,t187359),(6,t187360)])
theorem t159767_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,0,10,6,5,4] [] [] t159767 = true := by
  dsimp only [t159767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187358_ok,t187359_ok,t187360_ok]
  decide +kernel
def t159766 : CertTree := (.conflictDup 0 3 8 11)
theorem t159766_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,0,10,6,5,4] [] [] t159766 = true := by
  decide +kernel
def t159765 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t159765_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,0,10,6,5,4] [12] [] t159765 = true := by
  decide +kernel
def t159764 : CertTree := (.branch false t187355 [(2,t187356),(4,t187357)])
theorem t159764_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,10,12,6,5,4] [] [] t159764 = true := by
  dsimp only [t159764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187355_ok,t187356_ok,t187357_ok]
  decide +kernel
def t159763 : CertTree := (.branch false t187352 [(2,t187353),(7,t187354)])
theorem t159763_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,10,0,6,5,4] [] [] t159763 = true := by
  dsimp only [t159763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187352_ok,t187353_ok,t187354_ok]
  decide +kernel
def t159762 : CertTree := (.conflictDup 0 3 8 11)
theorem t159762_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,10,0,6,5,4] [] [] t159762 = true := by
  decide +kernel
def t159761 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159761_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,10,0,6,5,4] [12] [] t159761 = true := by
  decide +kernel
def t159760 : CertTree := (.conflictDup 3 5 7 9)
theorem t159760_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,0,12,6,5,4] [] [] t159760 = true := by
  decide +kernel
def t159759 : CertTree := (.branch false t187349 [(2,t187350),(7,t187351)])
theorem t159759_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,12,0,6,5,4] [] [] t159759 = true := by
  dsimp only [t159759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187349_ok,t187350_ok,t187351_ok]
  decide +kernel
def t159758 : CertTree := (.conflictDup 0 3 8 11)
theorem t159758_ok : checkTreeNode 12 85 13 [1,2,12,8,10,7,0,0,6,5,4] [] [] t159758 = true := by
  decide +kernel
def t159757 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t159757_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,0,0,6,5,4] [12] [] t159757 = true := by
  decide +kernel
def t159756 : CertTree := (.conflictDup 5 7 7 9)
theorem t159756_ok : checkTreeNode 12 85 13 [1,2,0,0,7,10,8,12,6,5,4] [] [] t159756 = true := by
  decide +kernel
def t159755 : CertTree := (.branch false t187346 [(2,t187347),(7,t187348)])
theorem t159755_ok : checkTreeNode 12 85 13 [1,2,0,12,7,10,8,0,6,5,4] [] [] t159755 = true := by
  dsimp only [t159755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187346_ok,t187347_ok,t187348_ok]
  decide +kernel
def t159754 : CertTree := (.conflictDup 0 3 8 11)
theorem t159754_ok : checkTreeNode 12 85 13 [1,2,12,0,7,10,8,0,6,5,4] [] [] t159754 = true := by
  decide +kernel
def t159753 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t159753_ok : checkTreeNode 12 85 13 [1,2,0,0,7,10,8,0,6,5,4] [12] [] t159753 = true := by
  decide +kernel
def t159752 : CertTree := (.branch false t187343 [(2,t187344),(5,t187345)])
theorem t159752_ok : checkTreeNode 12 85 13 [1,2,0,10,7,0,8,12,6,5,4] [] [] t159752 = true := by
  dsimp only [t159752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187343_ok,t187344_ok,t187345_ok]
  decide +kernel
def t159751 : CertTree := (.branch false t187340 [(2,t187341),(7,t187342)])
theorem t159751_ok : checkTreeNode 12 85 13 [1,2,0,10,7,12,8,0,6,5,4] [] [] t159751 = true := by
  dsimp only [t159751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187340_ok,t187341_ok,t187342_ok]
  decide +kernel
def t159750 : CertTree := (.conflictDup 0 3 8 11)
theorem t159750_ok : checkTreeNode 12 85 13 [1,2,12,10,7,0,8,0,6,5,4] [] [] t159750 = true := by
  decide +kernel
def t159749 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t159749_ok : checkTreeNode 12 85 13 [1,2,0,10,7,0,8,0,6,5,4] [12] [] t159749 = true := by
  decide +kernel
def t159748 : CertTree := (.conflictDup 5 7 7 9)
theorem t159748_ok : checkTreeNode 12 85 13 [1,2,0,7,0,10,8,12,6,5,4] [] [] t159748 = true := by
  decide +kernel
def t159747 : CertTree := (.branch false t187337 [(2,t187338),(7,t187339)])
theorem t159747_ok : checkTreeNode 12 85 13 [1,2,0,7,12,10,8,0,6,5,4] [] [] t159747 = true := by
  dsimp only [t159747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187337_ok,t187338_ok,t187339_ok]
  decide +kernel
def t159746 : CertTree := (.conflictDup 0 3 8 11)
theorem t159746_ok : checkTreeNode 12 85 13 [1,2,12,7,0,10,8,0,6,5,4] [] [] t159746 = true := by
  decide +kernel
def t159745 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159745_ok : checkTreeNode 12 85 13 [1,2,0,7,0,10,8,0,6,5,4] [12] [] t159745 = true := by
  decide +kernel
def t159744 : CertTree := (.branch false t187334 [(2,t187335),(5,t187336)])
theorem t159744_ok : checkTreeNode 12 85 13 [1,2,0,7,10,0,8,12,6,5,4] [] [] t159744 = true := by
  dsimp only [t159744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187334_ok,t187335_ok,t187336_ok]
  decide +kernel
def t159743 : CertTree := (.branch false t187331 [(2,t187332),(7,t187333)])
theorem t159743_ok : checkTreeNode 12 85 13 [1,2,0,7,10,12,8,0,6,5,4] [] [] t159743 = true := by
  dsimp only [t159743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187331_ok,t187332_ok,t187333_ok]
  decide +kernel
def t159742 : CertTree := (.conflictDup 0 3 8 11)
theorem t159742_ok : checkTreeNode 12 85 13 [1,2,12,7,10,0,8,0,6,5,4] [] [] t159742 = true := by
  decide +kernel
def t159741 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t159741_ok : checkTreeNode 12 85 13 [1,2,0,7,10,0,8,0,6,5,4] [12] [] t159741 = true := by
  decide +kernel
def t159740 : CertTree := (.conflictDup 5 7 7 9)
theorem t159740_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,10,12,6,5,4] [] [] t159740 = true := by
  decide +kernel
def t159739 : CertTree := (.branch false t187328 [(2,t187329),(7,t187330)])
theorem t159739_ok : checkTreeNode 12 85 13 [1,2,0,7,12,8,10,0,6,5,4] [] [] t159739 = true := by
  dsimp only [t159739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187328_ok,t187329_ok,t187330_ok]
  decide +kernel
def t159738 : CertTree := (.conflictDup 0 3 8 11)
theorem t159738_ok : checkTreeNode 12 85 13 [1,2,12,7,0,8,10,0,6,5,4] [] [] t159738 = true := by
  decide +kernel
def t159737 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159737_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,10,0,6,5,4] [12] [] t159737 = true := by
  decide +kernel
def t159736 : CertTree := (.conflictDup 4 6 7 9)
theorem t159736_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,0,12,6,5,4] [] [] t159736 = true := by
  decide +kernel
def t159735 : CertTree := (.branch false t187325 [(2,t187326),(7,t187327)])
theorem t159735_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,12,0,6,5,4] [] [] t159735 = true := by
  dsimp only [t159735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187325_ok,t187326_ok,t187327_ok]
  decide +kernel
def t159734 : CertTree := (.conflictDup 0 3 8 11)
theorem t159734_ok : checkTreeNode 12 85 13 [1,2,12,7,10,8,0,0,6,5,4] [] [] t159734 = true := by
  decide +kernel
def t159733 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t159733_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,0,0,6,5,4] [12] [] t159733 = true := by
  decide +kernel
def t121119 : CertTree := (.branch false t159781 [(2,t159782),(3,t159783),(7,t159784)])
theorem t121119_ok : checkTreeNode 12 85 12 [1,2,0,0,8,10,7,0,6,5,4] [] [] t121119 = true := by
  dsimp only [t121119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159781_ok,t159782_ok,t159783_ok,t159784_ok]
  decide +kernel
def t121118 : CertTree := (.branch false t159777 [(2,t159778),(5,t159779),(7,t159780)])
theorem t121118_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,7,0,6,5,4] [] [] t121118 = true := by
  dsimp only [t121118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159777_ok,t159778_ok,t159779_ok,t159780_ok]
  decide +kernel
def t121117 : CertTree := (.branch false t159773 [(2,t159774),(4,t159775),(7,t159776)])
theorem t121117_ok : checkTreeNode 12 85 12 [1,2,0,8,0,10,7,0,6,5,4] [] [] t121117 = true := by
  dsimp only [t121117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159773_ok,t159774_ok,t159775_ok,t159776_ok]
  decide +kernel
def t121116 : CertTree := (.branch false t159769 [(2,t159770),(5,t159771),(7,t159772)])
theorem t121116_ok : checkTreeNode 12 85 12 [1,2,0,8,10,0,7,0,6,5,4] [] [] t121116 = true := by
  dsimp only [t121116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159769_ok,t159770_ok,t159771_ok,t159772_ok]
  decide +kernel
def t121115 : CertTree := (.branch false t159765 [(2,t159766),(4,t159767),(6,t159768)])
theorem t121115_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,0,10,6,5,4] [] [] t121115 = true := by
  dsimp only [t121115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159765_ok,t159766_ok,t159767_ok,t159768_ok]
  decide +kernel
def t121114 : CertTree := (.branch false t159761 [(2,t159762),(4,t159763),(7,t159764)])
theorem t121114_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,10,0,6,5,4] [] [] t121114 = true := by
  dsimp only [t121114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159761_ok,t159762_ok,t159763_ok,t159764_ok]
  decide +kernel
def t121113 : CertTree := (.branch false t159757 [(2,t159758),(6,t159759),(7,t159760)])
theorem t121113_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,0,0,6,5,4] [] [] t121113 = true := by
  dsimp only [t121113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159757_ok,t159758_ok,t159759_ok,t159760_ok]
  decide +kernel
def t121112 : CertTree := (.branch false t159753 [(2,t159754),(3,t159755),(7,t159756)])
theorem t121112_ok : checkTreeNode 12 85 12 [1,2,0,0,7,10,8,0,6,5,4] [] [] t121112 = true := by
  dsimp only [t121112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159753_ok,t159754_ok,t159755_ok,t159756_ok]
  decide +kernel
def t121111 : CertTree := (.branch false t159749 [(2,t159750),(5,t159751),(7,t159752)])
theorem t121111_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,8,0,6,5,4] [] [] t121111 = true := by
  dsimp only [t121111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159749_ok,t159750_ok,t159751_ok,t159752_ok]
  decide +kernel
def t121110 : CertTree := (.branch false t159745 [(2,t159746),(4,t159747),(7,t159748)])
theorem t121110_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,8,0,6,5,4] [] [] t121110 = true := by
  dsimp only [t121110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159745_ok,t159746_ok,t159747_ok,t159748_ok]
  decide +kernel
def t121109 : CertTree := (.branch false t159741 [(2,t159742),(5,t159743),(7,t159744)])
theorem t121109_ok : checkTreeNode 12 85 12 [1,2,0,7,10,0,8,0,6,5,4] [] [] t121109 = true := by
  dsimp only [t121109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159741_ok,t159742_ok,t159743_ok,t159744_ok]
  decide +kernel
def t121108 : CertTree := (.branch false t159737 [(2,t159738),(4,t159739),(7,t159740)])
theorem t121108_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,10,0,6,5,4] [] [] t121108 = true := by
  dsimp only [t121108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159737_ok,t159738_ok,t159739_ok,t159740_ok]
  decide +kernel
def t121107 : CertTree := (.branch false t159733 [(2,t159734),(6,t159735),(7,t159736)])
theorem t121107_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,0,0,6,5,4] [] [] t121107 = true := by
  dsimp only [t121107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159733_ok,t159734_ok,t159735_ok,t159736_ok]
  decide +kernel
def t84098 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84098_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,10,9,8,7,5] [] [] t84098 = true := by
  decide +kernel
def t84097 : CertTree := (.conflictDup 3 5 9 11)
theorem t84097_ok : checkTreeNode 12 85 11 [1,3,0,2,10,6,0,9,8,7,5] [] [] t84097 = true := by
  decide +kernel
def t84096 : CertTree := (.conflictDup 2 4 9 11)
theorem t84096_ok : checkTreeNode 12 85 11 [1,3,10,2,0,6,0,9,8,7,5] [] [] t84096 = true := by
  decide +kernel
def t84095 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84095_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,0,9,8,7,5] [10] [] t84095 = true := by
  decide +kernel
def t84094 : CertTree := (.conflictDup 5 7 8 10)
theorem t84094_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,10,8,9,7,5] [] [] t84094 = true := by
  decide +kernel
def t84093 : CertTree := (.conflictDup 3 5 9 11)
theorem t84093_ok : checkTreeNode 12 85 11 [1,3,0,2,10,6,0,8,9,7,5] [] [] t84093 = true := by
  decide +kernel
def t84092 : CertTree := (.conflictDup 2 4 9 11)
theorem t84092_ok : checkTreeNode 12 85 11 [1,3,10,2,0,6,0,8,9,7,5] [] [] t84092 = true := by
  decide +kernel
def t84091 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84091_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,0,8,9,7,5] [10] [] t84091 = true := by
  decide +kernel
def t84090 : CertTree := (.conflictDup 6 8 8 10)
theorem t84090_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,9,8,10,7,5] [] [] t84090 = true := by
  decide +kernel
def t84089 : CertTree := (.conflictDup 3 5 9 11)
theorem t84089_ok : checkTreeNode 12 85 11 [1,3,0,2,10,6,9,8,0,7,5] [] [] t84089 = true := by
  decide +kernel
def t84088 : CertTree := (.conflictDup 2 4 9 11)
theorem t84088_ok : checkTreeNode 12 85 11 [1,3,10,2,0,6,9,8,0,7,5] [] [] t84088 = true := by
  decide +kernel
def t84087 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84087_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,9,8,0,7,5] [10] [] t84087 = true := by
  decide +kernel
def t84086 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84086_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,8,10,9,7,5] [] [] t84086 = true := by
  decide +kernel
def t84085 : CertTree := (.conflictDup 3 5 9 11)
theorem t84085_ok : checkTreeNode 12 85 11 [1,3,0,2,10,6,8,0,9,7,5] [] [] t84085 = true := by
  decide +kernel
def t84084 : CertTree := (.conflictDup 2 4 9 11)
theorem t84084_ok : checkTreeNode 12 85 11 [1,3,10,2,0,6,8,0,9,7,5] [] [] t84084 = true := by
  decide +kernel
def t84083 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84083_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,8,0,9,7,5] [10] [] t84083 = true := by
  decide +kernel
def t84082 : CertTree := (.conflictDup 6 8 8 10)
theorem t84082_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,8,9,10,7,5] [] [] t84082 = true := by
  decide +kernel
def t84081 : CertTree := (.conflictDup 3 5 9 11)
theorem t84081_ok : checkTreeNode 12 85 11 [1,3,0,2,10,6,8,9,0,7,5] [] [] t84081 = true := by
  decide +kernel
def t84080 : CertTree := (.conflictDup 2 4 9 11)
theorem t84080_ok : checkTreeNode 12 85 11 [1,3,10,2,0,6,8,9,0,7,5] [] [] t84080 = true := by
  decide +kernel
def t84079 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84079_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,8,9,0,7,5] [10] [] t84079 = true := by
  decide +kernel
def t84078 : CertTree := (.conflictDup 5 7 7 9)
theorem t84078_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,10,9,7,8,5] [] [] t84078 = true := by
  decide +kernel
def t84077 : CertTree := (.conflictDup 4 6 7 9)
theorem t84077_ok : checkTreeNode 12 85 11 [1,3,0,2,10,6,0,9,7,8,5] [] [] t84077 = true := by
  decide +kernel
def t84076 : CertTree := (.conflictDup 1 3 9 11)
theorem t84076_ok : checkTreeNode 12 85 11 [1,3,10,2,0,6,0,9,7,8,5] [] [] t84076 = true := by
  decide +kernel
def t84075 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84075_ok : checkTreeNode 12 85 11 [1,3,0,2,0,6,0,9,7,8,5] [10] [] t84075 = true := by
  decide +kernel
def t83805 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t83805_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,7,10,6,5,4] [] [] t83805 = true := by
  decide +kernel
def t83804 : CertTree := (.advance 8 10 t121119)
theorem t83804_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,7,0,6,5,4] [] [] t83804 = true := by
  dsimp only [t83804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121119_ok]
  decide +kernel
def t83803 : CertTree := (.advance 8 10 t121118)
theorem t83803_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,7,0,6,5,4] [] [] t83803 = true := by
  dsimp only [t83803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121118_ok]
  decide +kernel
def t83802 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t83802_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,7,0,6,5,4] [] [] t83802 = true := by
  decide +kernel
def t83801 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t83801_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,7,0,6,5,4] [10] [] t83801 = true := by
  decide +kernel
def t83800 : CertTree := (.dual 10002 [(1667,p 0x79a294824418820c2),(5000,p 0x1a294a)] [])
theorem t83800_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,7,10,6,5,4] [] [] t83800 = true := by
  decide +kernel
def t83799 : CertTree := (.advance 8 10 t121117)
theorem t83799_ok : checkTreeNode 12 85 11 [1,2,0,8,0,10,7,0,6,5,4] [] [] t83799 = true := by
  dsimp only [t83799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121117_ok]
  decide +kernel
def t83798 : CertTree := (.advance 8 10 t121116)
theorem t83798_ok : checkTreeNode 12 85 11 [1,2,0,8,10,0,7,0,6,5,4] [] [] t83798 = true := by
  dsimp only [t83798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121116_ok]
  decide +kernel
def t83797 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t83797_ok : checkTreeNode 12 85 11 [1,2,10,8,0,0,7,0,6,5,4] [] [] t83797 = true := by
  decide +kernel
def t83796 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t83796_ok : checkTreeNode 12 85 11 [1,2,0,8,0,0,7,0,6,5,4] [10] [] t83796 = true := by
  decide +kernel
def t83795 : CertTree := (.advance 8 10 t121115)
theorem t83795_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,10,6,5,4] [] [] t83795 = true := by
  dsimp only [t83795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121115_ok]
  decide +kernel
def t83794 : CertTree := (.advance 8 10 t121114)
theorem t83794_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,10,0,6,5,4] [] [] t83794 = true := by
  dsimp only [t83794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121114_ok]
  decide +kernel
def t83793 : CertTree := (.advance 8 10 t121113)
theorem t83793_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,0,0,6,5,4] [] [] t83793 = true := by
  dsimp only [t83793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121113_ok]
  decide +kernel
def t83792 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t83792_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,0,0,6,5,4] [] [] t83792 = true := by
  decide +kernel
def t83791 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t83791_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,0,6,5,4] [10] [] t83791 = true := by
  decide +kernel
def t83790 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t83790_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,8,10,6,5,4] [] [] t83790 = true := by
  decide +kernel
def t83789 : CertTree := (.advance 8 10 t121112)
theorem t83789_ok : checkTreeNode 12 85 11 [1,2,0,0,7,10,8,0,6,5,4] [] [] t83789 = true := by
  dsimp only [t83789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121112_ok]
  decide +kernel
def t83788 : CertTree := (.advance 8 10 t121111)
theorem t83788_ok : checkTreeNode 12 85 11 [1,2,0,10,7,0,8,0,6,5,4] [] [] t83788 = true := by
  dsimp only [t83788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121111_ok]
  decide +kernel
def t83787 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t83787_ok : checkTreeNode 12 85 11 [1,2,10,0,7,0,8,0,6,5,4] [] [] t83787 = true := by
  decide +kernel
def t83786 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t83786_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,8,0,6,5,4] [10] [] t83786 = true := by
  decide +kernel
def t83785 : CertTree := (.dual 10002 [(1667,p 0x79a294824418820c2),(5000,p 0x1a294a)] [])
theorem t83785_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,8,10,6,5,4] [] [] t83785 = true := by
  decide +kernel
def t83784 : CertTree := (.advance 8 10 t121110)
theorem t83784_ok : checkTreeNode 12 85 11 [1,2,0,7,0,10,8,0,6,5,4] [] [] t83784 = true := by
  dsimp only [t83784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121110_ok]
  decide +kernel
def t83783 : CertTree := (.advance 8 10 t121109)
theorem t83783_ok : checkTreeNode 12 85 11 [1,2,0,7,10,0,8,0,6,5,4] [] [] t83783 = true := by
  dsimp only [t83783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121109_ok]
  decide +kernel
def t83782 : CertTree := (.dual 10000 [(64,p 0x2e4a0e44f18a40c51852882942),(1019,p 0xb9283913c62902946),(63,p 0x99283913c62902946),(128,p 0x4c841c89e2948),(382,p 0x44841c79a2948),(446,p 0x21081a314a),(382,p 0x21081a294a)] [])
theorem t83782_ok : checkTreeNode 12 85 11 [1,2,10,7,0,0,8,0,6,5,4] [] [] t83782 = true := by
  decide +kernel
def t83781 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t83781_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,8,0,6,5,4] [10] [] t83781 = true := by
  decide +kernel
def t83780 : CertTree := (.dual 10002 [(833,p 0x1320e61a314824418820c2),(834,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t83780_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,0,10,6,5,4] [] [] t83780 = true := by
  decide +kernel
def t83779 : CertTree := (.advance 8 10 t121108)
theorem t83779_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,10,0,6,5,4] [] [] t83779 = true := by
  dsimp only [t83779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121108_ok]
  decide +kernel
def t83778 : CertTree := (.advance 8 10 t121107)
theorem t83778_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,0,0,6,5,4] [] [] t83778 = true := by
  dsimp only [t83778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121107_ok]
  decide +kernel
def t83777 : CertTree := (.dual 10000 [(64,p 0x2e990730f18a40c51852882942),(1019,p 0xba641cc3c62902946),(63,p 0x9a641cc3c62902946),(128,p 0x4d120e61e2948),(382,p 0x4511ce61a2948),(446,p 0x44739c314a),(382,p 0x44739c294a)] [])
theorem t83777_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,0,0,6,5,4] [] [] t83777 = true := by
  decide +kernel
def t83776 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t83776_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,0,0,6,5,4] [10] [] t83776 = true := by
  decide +kernel
def t48225 : CertTree := (.branch false t84095 [(2,t84096),(4,t84097),(6,t84098)])
theorem t48225_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,0,9,8,7,5] [] [] t48225 = true := by
  dsimp only [t48225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84095_ok,t84096_ok,t84097_ok,t84098_ok]
  decide +kernel
def t48224 : CertTree := (.conflictDup 5 7 8 10)
theorem t48224_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,9,0,8,7,5] [] [] t48224 = true := by
  decide +kernel
def t48223 : CertTree := (.conflictDup 4 6 8 10)
theorem t48223_ok : checkTreeNode 12 85 10 [1,3,0,2,9,6,0,0,8,7,5] [] [] t48223 = true := by
  decide +kernel
def t48222 : CertTree := (.conflictDup 1 3 9 11)
theorem t48222_ok : checkTreeNode 12 85 10 [1,3,9,2,0,6,0,0,8,7,5] [] [] t48222 = true := by
  decide +kernel
def t48221 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48221_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,0,0,8,7,5] [9] [] t48221 = true := by
  decide +kernel
def t48220 : CertTree := (.branch false t84091 [(2,t84092),(4,t84093),(6,t84094)])
theorem t48220_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,0,8,9,7,5] [] [] t48220 = true := by
  dsimp only [t48220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84091_ok,t84092_ok,t84093_ok,t84094_ok]
  decide +kernel
def t48219 : CertTree := (.branch false t84087 [(2,t84088),(4,t84089),(8,t84090)])
theorem t48219_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,9,8,0,7,5] [] [] t48219 = true := by
  dsimp only [t48219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84087_ok,t84088_ok,t84089_ok,t84090_ok]
  decide +kernel
def t48218 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t48218_ok : checkTreeNode 12 85 10 [1,3,0,2,9,6,0,8,0,7,5] [] [] t48218 = true := by
  decide +kernel
def t48217 : CertTree := (.conflictDup 1 3 9 11)
theorem t48217_ok : checkTreeNode 12 85 10 [1,3,9,2,0,6,0,8,0,7,5] [] [] t48217 = true := by
  decide +kernel
def t48216 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48216_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,0,8,0,7,5] [9] [] t48216 = true := by
  decide +kernel
def t48215 : CertTree := (.branch false t84083 [(2,t84084),(4,t84085),(7,t84086)])
theorem t48215_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,8,0,9,7,5] [] [] t48215 = true := by
  dsimp only [t48215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84083_ok,t84084_ok,t84085_ok,t84086_ok]
  decide +kernel
def t48214 : CertTree := (.branch false t84079 [(2,t84080),(4,t84081),(8,t84082)])
theorem t48214_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,8,9,0,7,5] [] [] t48214 = true := by
  dsimp only [t48214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84079_ok,t84080_ok,t84081_ok,t84082_ok]
  decide +kernel
def t48213 : CertTree := (.dual 9997 [(833,p 0x5d72907128308414420834618830c2),(834,p 0x264210)] [])
theorem t48213_ok : checkTreeNode 12 85 10 [1,3,0,2,9,6,8,0,0,7,5] [] [] t48213 = true := by
  decide +kernel
def t48212 : CertTree := (.conflictDup 1 3 9 11)
theorem t48212_ok : checkTreeNode 12 85 10 [1,3,9,2,0,6,8,0,0,7,5] [] [] t48212 = true := by
  decide +kernel
def t48211 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t48211_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,8,0,0,7,5] [9] [] t48211 = true := by
  decide +kernel
def t48210 : CertTree := (.branch false t84075 [(2,t84076),(4,t84077),(6,t84078)])
theorem t48210_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,0,9,7,8,5] [] [] t48210 = true := by
  dsimp only [t48210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84075_ok,t84076_ok,t84077_ok,t84078_ok]
  decide +kernel
def t48209 : CertTree := (.conflictDup 5 7 8 10)
theorem t48209_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,9,0,7,8,5] [] [] t48209 = true := by
  decide +kernel
def t48208 : CertTree := (.conflictDup 4 6 8 10)
theorem t48208_ok : checkTreeNode 12 85 10 [1,3,0,2,9,6,0,0,7,8,5] [] [] t48208 = true := by
  decide +kernel
def t48207 : CertTree := (.conflictDup 0 3 9 11)
theorem t48207_ok : checkTreeNode 12 85 10 [1,3,9,2,0,6,0,0,7,8,5] [] [] t48207 = true := by
  decide +kernel
def t48206 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t48206_ok : checkTreeNode 12 85 10 [1,3,0,2,0,6,0,0,7,8,5] [9] [] t48206 = true := by
  decide +kernel
def t47742 : CertTree := (.branch false t83801 [(2,t83802),(3,t83803),(5,t83804),(7,t83805)])
theorem t47742_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,0,6,5,4] [] [] t47742 = true := by
  dsimp only [t47742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83801_ok,t83802_ok,t83803_ok,t83804_ok,t83805_ok]
  decide +kernel
def t47741 : CertTree := (.branch false t83796 [(2,t83797),(4,t83798),(5,t83799),(7,t83800)])
theorem t47741_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,0,6,5,4] [] [] t47741 = true := by
  dsimp only [t47741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83796_ok,t83797_ok,t83798_ok,t83799_ok,t83800_ok]
  decide +kernel
def t47740 : CertTree := (.branch false t83791 [(2,t83792),(4,t83793),(6,t83794),(7,t83795)])
theorem t47740_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,0,6,5,4] [] [] t47740 = true := by
  dsimp only [t47740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83791_ok,t83792_ok,t83793_ok,t83794_ok,t83795_ok]
  decide +kernel
def t47739 : CertTree := (.branch false t83786 [(2,t83787),(3,t83788),(5,t83789),(7,t83790)])
theorem t47739_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,0,6,5,4] [] [] t47739 = true := by
  dsimp only [t47739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83786_ok,t83787_ok,t83788_ok,t83789_ok,t83790_ok]
  decide +kernel
def t47738 : CertTree := (.branch false t83781 [(2,t83782),(4,t83783),(5,t83784),(7,t83785)])
theorem t47738_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,0,6,5,4] [] [] t47738 = true := by
  dsimp only [t47738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83781_ok,t83782_ok,t83783_ok,t83784_ok,t83785_ok]
  decide +kernel
def t47737 : CertTree := (.branch false t83776 [(2,t83777),(4,t83778),(6,t83779),(7,t83780)])
theorem t47737_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,0,6,5,4] [] [] t47737 = true := by
  dsimp only [t47737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83776_ok,t83777_ok,t83778_ok,t83779_ok,t83780_ok]
  decide +kernel
def t24702 : CertTree := (.branch false t48221 [(2,t48222),(4,t48223),(6,t48224),(7,t48225)])
theorem t24702_ok : checkTreeNode 12 85 9 [1,3,0,2,0,6,0,0,8,7,5] [] [] t24702 = true := by
  dsimp only [t24702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48221_ok,t48222_ok,t48223_ok,t48224_ok,t48225_ok]
  decide +kernel
def t24701 : CertTree := (.branch false t48216 [(2,t48217),(4,t48218),(6,t48219),(8,t48220)])
theorem t24701_ok : checkTreeNode 12 85 9 [1,3,0,2,0,6,0,8,0,7,5] [] [] t24701 = true := by
  dsimp only [t24701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48216_ok,t48217_ok,t48218_ok,t48219_ok,t48220_ok]
  decide +kernel
def t24700 : CertTree := (.branch false t48211 [(2,t48212),(4,t48213),(7,t48214),(8,t48215)])
theorem t24700_ok : checkTreeNode 12 85 9 [1,3,0,2,0,6,8,0,0,7,5] [] [] t24700 = true := by
  dsimp only [t24700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48211_ok,t48212_ok,t48213_ok,t48214_ok,t48215_ok]
  decide +kernel
def t24699 : CertTree := (.dual 9997 [(208,p 0xbaeb94730839441c834618830c2),(625,p 0xbaea92730839439c834618830c2),(1042,p 0xaa239ce)] [])
theorem t24699_ok : checkTreeNode 12 85 9 [1,3,0,2,8,6,0,0,0,7,5] [] [] t24699 = true := by
  decide +kernel
def t24698 : CertTree := (.conflictDup 0 3 9 11)
theorem t24698_ok : checkTreeNode 12 85 9 [1,3,8,2,0,6,0,0,0,7,5] [] [] t24698 = true := by
  decide +kernel
def t24697 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t24697_ok : checkTreeNode 12 85 9 [1,3,0,2,0,6,0,0,0,7,5] [8] [] t24697 = true := by
  decide +kernel
def t24696 : CertTree := (.branch false t48206 [(2,t48207),(4,t48208),(6,t48209),(7,t48210)])
theorem t24696_ok : checkTreeNode 12 85 9 [1,3,0,2,0,6,0,0,7,8,5] [] [] t24696 = true := by
  dsimp only [t24696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48206_ok,t48207_ok,t48208_ok,t48209_ok,t48210_ok]
  decide +kernel
def t24695 : CertTree := (.dual 10002 [(286,p 0x172d4916a41728e626414834618830c2),(95,p 0x172d4916a41524e61e39482c418820c2),(762,p 0x172d4916a41320e61e31482c418820c2),(95,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t24695_ok : checkTreeNode 12 85 9 [1,3,0,2,0,6,0,8,7,0,5] [] [] t24695 = true := by
  decide +kernel
def t24694 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d492a4a0e21061e39482c418820c2),(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t24694_ok : checkTreeNode 12 85 9 [1,3,0,2,0,6,8,0,7,0,5] [] [] t24694 = true := by
  decide +kernel
def t24693 : CertTree := (.dual 9997 [(278,p 0x172d492eb94730939441c834618830c2),(555,p 0x172d492ea92730939439c834618830c2)] [])
theorem t24693_ok : checkTreeNode 12 85 9 [1,3,0,2,8,6,0,0,7,0,5] [] [] t24693 = true := by
  decide +kernel
def t24692 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t24692_ok : checkTreeNode 12 85 9 [1,3,8,2,0,6,0,0,7,0,5] [] [] t24692 = true := by
  decide +kernel
def t24691 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t24691_ok : checkTreeNode 12 85 9 [1,3,0,2,0,6,0,0,7,0,5] [8] [] t24691 = true := by
  decide +kernel
def t24344 : CertTree := (.conflictDup 6 8 8 11)
theorem t24344_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,8,6,5,4] [] [] t24344 = true := by
  decide +kernel
def t24343 : CertTree := (.conflictDup 5 7 8 11)
theorem t24343_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,0,6,5,4] [] [] t24343 = true := by
  decide +kernel
def t24342 : CertTree := (.advance 9 11 t47742)
theorem t24342_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,0,6,5,4] [] [] t24342 = true := by
  dsimp only [t24342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47742_ok]
  decide +kernel
def t24341 : CertTree := (.advance 9 11 t47741)
theorem t24341_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,0,6,5,4] [] [] t24341 = true := by
  dsimp only [t24341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47741_ok]
  decide +kernel
def t24340 : CertTree := (.conflictDup 0 3 8 10)
theorem t24340_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,0,6,5,4] [] [] t24340 = true := by
  decide +kernel
def t24339 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t24339_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,0,6,5,4] [8] [] t24339 = true := by
  decide +kernel
def t24338 : CertTree := (.dual 16 [(1,p 0x2641cc34d24418820c2),(1,p 0x2641cc34d24318818c2),(2,p 0x2239cc34b1c318818c2),(2,p 0x162108)] [])
theorem t24338_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,8,6,5,4] [] [] t24338 = true := by
  decide +kernel
def t24337 : CertTree := (.conflictDup 5 7 8 11)
theorem t24337_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,0,6,5,4] [] [] t24337 = true := by
  decide +kernel
def t24336 : CertTree := (.conflictDup 4 6 8 11)
theorem t24336_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,0,6,5,4] [] [] t24336 = true := by
  decide +kernel
def t24335 : CertTree := (.advance 9 11 t47740)
theorem t24335_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,0,6,5,4] [] [] t24335 = true := by
  dsimp only [t24335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47740_ok]
  decide +kernel
def t24334 : CertTree := (.conflictDup 0 3 8 10)
theorem t24334_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,0,6,5,4] [] [] t24334 = true := by
  decide +kernel
def t24333 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t24333_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,0,6,5,4] [8] [] t24333 = true := by
  decide +kernel
def t24332 : CertTree := (.dual 10000 [(3333,p 0x2278c628b1c318818c2),(3334,p 0x2108)] [])
theorem t24332_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,8,6,5,4] [] [] t24332 = true := by
  decide +kernel
def t24331 : CertTree := (.advance 9 11 t47739)
theorem t24331_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,0,6,5,4] [] [] t24331 = true := by
  dsimp only [t24331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47739_ok]
  decide +kernel
def t24330 : CertTree := (.conflictDup 4 6 8 11)
theorem t24330_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,0,6,5,4] [] [] t24330 = true := by
  decide +kernel
def t24329 : CertTree := (.conflictDup 3 5 8 11)
theorem t24329_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,0,6,5,4] [] [] t24329 = true := by
  decide +kernel
def t24328 : CertTree := (.conflictDup 0 3 8 10)
theorem t24328_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,0,6,5,4] [] [] t24328 = true := by
  decide +kernel
def t24327 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t24327_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,0,6,5,4] [8] [] t24327 = true := by
  decide +kernel
def t24326 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t24326_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,8,6,5,4] [] [] t24326 = true := by
  decide +kernel
def t24325 : CertTree := (.advance 9 11 t47738)
theorem t24325_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,0,6,5,4] [] [] t24325 = true := by
  dsimp only [t24325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47738_ok]
  decide +kernel
def t24324 : CertTree := (.advance 9 11 t47737)
theorem t24324_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,0,6,5,4] [] [] t24324 = true := by
  dsimp only [t24324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47737_ok]
  decide +kernel
def t24323 : CertTree := (.conflictDup 3 5 8 11)
theorem t24323_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,0,6,5,4] [] [] t24323 = true := by
  decide +kernel
def t24322 : CertTree := (.conflictDup 2 4 8 11)
theorem t24322_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,0,6,5,4] [] [] t24322 = true := by
  decide +kernel
def t24321 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t24321_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,0,6,5,4] [8] [] t24321 = true := by
  decide +kernel
def t11992 : CertTree := (.branch false t24697 [(2,t24698),(4,t24699),(6,t24700),(7,t24701),(8,t24702)])
theorem t11992_ok : checkTreeNode 12 85 8 [1,3,0,2,0,6,0,0,0,7,5] [] [] t11992 = true := by
  dsimp only [t11992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24697_ok,t24698_ok,t24699_ok,t24700_ok,t24701_ok,t24702_ok]
  decide +kernel
def t11991 : CertTree := (.branch false t24691 [(2,t24692),(4,t24693),(6,t24694),(7,t24695),(9,t24696)])
theorem t11991_ok : checkTreeNode 12 85 8 [1,3,0,2,0,6,0,0,7,0,5] [] [] t11991 = true := by
  dsimp only [t11991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24691_ok,t24692_ok,t24693_ok,t24694_ok,t24695_ok,t24696_ok]
  decide +kernel
def t11990 : CertTree := (.dual 25 [(1,p 0x2eb96941728e622414834618830c2),(1,p 0x2eb96941320e61e31482c418820c2),(1,p 0x2eb96941320e61e314824418820c2)] [])
theorem t11990_ok : checkTreeNode 12 85 8 [1,3,0,2,0,6,0,7,0,0,5] [] [] t11990 = true := by
  decide +kernel
def t11989 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t11989_ok : checkTreeNode 12 85 8 [1,3,0,2,0,6,7,0,0,0,5] [] [] t11989 = true := by
  decide +kernel
def t11988 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t11988_ok : checkTreeNode 12 85 8 [1,3,0,2,7,6,0,0,0,0,5] [] [] t11988 = true := by
  decide +kernel
def t11987 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t11987_ok : checkTreeNode 12 85 8 [1,3,7,2,0,6,0,0,0,0,5] [] [] t11987 = true := by
  decide +kernel
def t11986 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t11986_ok : checkTreeNode 12 85 8 [1,3,0,2,0,6,0,0,0,0,5] [7] [] t11986 = true := by
  decide +kernel
def t11504 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t11504_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,7,6,5,4] [] [] t11504 = true := by
  decide +kernel
def t11503 : CertTree := (.branch false t24339 [(2,t24340),(3,t24341),(4,t24342),(5,t24343),(7,t24344)])
theorem t11503_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,0,6,5,4] [] [] t11503 = true := by
  dsimp only [t11503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24339_ok,t24340_ok,t24341_ok,t24342_ok,t24343_ok,t24344_ok]
  decide +kernel
def t11502 : CertTree := (.branch false t24333 [(2,t24334),(3,t24335),(4,t24336),(6,t24337),(7,t24338)])
theorem t11502_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,0,6,5,4] [] [] t11502 = true := by
  dsimp only [t11502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24333_ok,t24334_ok,t24335_ok,t24336_ok,t24337_ok,t24338_ok]
  decide +kernel
def t11501 : CertTree := (.branch false t24327 [(2,t24328),(3,t24329),(5,t24330),(6,t24331),(7,t24332)])
theorem t11501_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,0,6,5,4] [] [] t11501 = true := by
  dsimp only [t11501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24327_ok,t24328_ok,t24329_ok,t24330_ok,t24331_ok,t24332_ok]
  decide +kernel
def t11500 : CertTree := (.branch false t24321 [(2,t24322),(4,t24323),(5,t24324),(6,t24325),(7,t24326)])
theorem t11500_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,0,6,5,4] [] [] t11500 = true := by
  dsimp only [t11500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24321_ok,t24322_ok,t24323_ok,t24324_ok,t24325_ok,t24326_ok]
  decide +kernel
def t11499 : CertTree := (.conflictDup 1 3 9 11)
theorem t11499_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,0,6,5,4] [] [] t11499 = true := by
  decide +kernel
def t11498 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t11498_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,0,6,5,4] [7] [] t11498 = true := by
  decide +kernel
def t4979 : CertTree := (.branch false t11986 [(2,t11987),(4,t11988),(6,t11989),(7,t11990),(8,t11991),(9,t11992)])
theorem t4979_ok : checkTreeNode 12 85 7 [1,3,0,2,0,6,0,0,0,0,5] [] [] t4979 = true := by
  dsimp only [t4979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11986_ok,t11987_ok,t11988_ok,t11989_ok,t11990_ok,t11991_ok,t11992_ok]
  decide +kernel
def t4978 : CertTree := (.dual 4999 [(345,p 0x5d75d74c8314398834518828c2),(172,p 0x5d75d344731439882c518828c2),(345,p 0x5494a4318c)] [])
theorem t4978_ok : checkTreeNode 12 85 7 [1,3,0,2,6,0,0,0,0,0,5] [] [] t4978 = true := by
  decide +kernel
def t4977 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t4977_ok : checkTreeNode 12 85 7 [1,3,6,2,0,0,0,0,0,0,5] [] [] t4977 = true := by
  decide +kernel
def t4976 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t4976_ok : checkTreeNode 12 85 7 [1,3,0,2,0,0,0,0,0,0,5] [6] [] t4976 = true := by
  decide +kernel
def t4603 : CertTree := (.branch false t11498 [(2,t11499),(3,t11500),(4,t11501),(5,t11502),(6,t11503),(7,t11504)])
theorem t4603_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,6,5,4] [] [] t4603 = true := by
  dsimp only [t4603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11498_ok,t11499_ok,t11500_ok,t11501_ok,t11502_ok,t11503_ok,t11504_ok]
  decide +kernel
end Pure12L85
