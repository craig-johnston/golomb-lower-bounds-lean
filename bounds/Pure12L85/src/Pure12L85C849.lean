import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209832 : CertTree := (.conflictDup 6 8 8 11)
theorem t209832_ok : checkTreeNode 12 85 16 [1,9,0,4,7,6,8,12,15,3,2] [] [] t209832 = true := by
  decide +kernel
def t209831 : CertTree := (.conflictDup 2 5 5 8)
theorem t209831_ok : checkTreeNode 12 85 16 [1,9,15,4,7,6,8,12,0,3,2] [] [] t209831 = true := by
  decide +kernel
def t209830 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209830_ok : checkTreeNode 12 85 16 [1,9,0,4,7,6,8,12,0,3,2] [15] [] t209830 = true := by
  decide +kernel
def t206548 : CertTree := (.conflictDup 3 5 7 9)
theorem t206548_ok : checkTreeNode 12 85 15 [1,8,0,4,14,6,13,11,7,3,2] [] [] t206548 = true := by
  decide +kernel
def t206547 : CertTree := (.conflictDup 0 3 7 11)
theorem t206547_ok : checkTreeNode 12 85 15 [1,8,14,4,0,6,13,11,7,3,2] [] [] t206547 = true := by
  decide +kernel
def t206546 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206546_ok : checkTreeNode 12 85 15 [1,8,0,4,0,6,13,11,7,3,2] [14] [] t206546 = true := by
  decide +kernel
def t206545 : CertTree := (.conflictDup 4 6 7 9)
theorem t206545_ok : checkTreeNode 12 85 15 [1,8,0,4,14,6,11,13,7,3,2] [] [] t206545 = true := by
  decide +kernel
def t206544 : CertTree := (.conflictDup 0 3 7 10)
theorem t206544_ok : checkTreeNode 12 85 15 [1,8,14,4,0,6,11,13,7,3,2] [] [] t206544 = true := by
  decide +kernel
def t206543 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206543_ok : checkTreeNode 12 85 15 [1,8,0,4,0,6,11,13,7,3,2] [14] [] t206543 = true := by
  decide +kernel
def t206542 : CertTree := (.conflictDup 3 6 8 10)
theorem t206542_ok : checkTreeNode 12 85 15 [1,9,0,4,7,6,12,8,14,3,2] [] [] t206542 = true := by
  decide +kernel
def t206541 : CertTree := (.conflictDup 2 4 5 7)
theorem t206541_ok : checkTreeNode 12 85 15 [1,9,14,4,7,6,12,8,0,3,2] [] [] t206541 = true := by
  decide +kernel
def t206540 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206540_ok : checkTreeNode 12 85 15 [1,9,0,4,7,6,12,8,0,3,2] [14] [] t206540 = true := by
  decide +kernel
def t206539 : CertTree := (.branch false t209830 [(2,t209831),(8,t209832)])
theorem t206539_ok : checkTreeNode 12 85 15 [1,9,0,4,7,6,8,12,0,3,2] [] [] t206539 = true := by
  dsimp only [t206539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209830_ok,t209831_ok,t209832_ok]
  decide +kernel
def t206538 : CertTree := (.conflictDup 3 6 8 10)
theorem t206538_ok : checkTreeNode 12 85 15 [1,8,0,4,7,6,12,10,14,3,2] [] [] t206538 = true := by
  decide +kernel
def t206537 : CertTree := (.conflictDup 1 3 6 8)
theorem t206537_ok : checkTreeNode 12 85 15 [1,8,14,4,7,6,12,10,0,3,2] [] [] t206537 = true := by
  decide +kernel
def t206536 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206536_ok : checkTreeNode 12 85 15 [1,8,0,4,7,6,12,10,0,3,2] [14] [] t206536 = true := by
  decide +kernel
def t206535 : CertTree := (.conflictDup 3 6 8 10)
theorem t206535_ok : checkTreeNode 12 85 15 [1,8,0,4,7,6,10,12,14,3,2] [] [] t206535 = true := by
  decide +kernel
def t206534 : CertTree := (.conflictDup 1 3 6 8)
theorem t206534_ok : checkTreeNode 12 85 15 [1,8,14,4,7,6,10,12,0,3,2] [] [] t206534 = true := by
  decide +kernel
def t206533 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206533_ok : checkTreeNode 12 85 15 [1,8,0,4,7,6,10,12,0,3,2] [14] [] t206533 = true := by
  decide +kernel
def t197238 : CertTree := (.branch false t206546 [(2,t206547),(4,t206548)])
theorem t197238_ok : checkTreeNode 12 85 14 [1,8,0,4,0,6,13,11,7,3,2] [] [] t197238 = true := by
  dsimp only [t197238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206546_ok,t206547_ok,t206548_ok]
  decide +kernel
def t197237 : CertTree := (.conflictDup 3 6 7 11)
theorem t197237_ok : checkTreeNode 12 85 14 [1,8,0,4,13,6,0,11,7,3,2] [] [] t197237 = true := by
  decide +kernel
def t197236 : CertTree := (.conflictDup 1 3 7 10)
theorem t197236_ok : checkTreeNode 12 85 14 [1,8,13,4,0,6,0,11,7,3,2] [] [] t197236 = true := by
  decide +kernel
def t197235 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t197235_ok : checkTreeNode 12 85 14 [1,8,0,4,0,6,0,11,7,3,2] [13] [] t197235 = true := by
  decide +kernel
def t197234 : CertTree := (.branch false t206543 [(2,t206544),(4,t206545)])
theorem t197234_ok : checkTreeNode 12 85 14 [1,8,0,4,0,6,11,13,7,3,2] [] [] t197234 = true := by
  dsimp only [t197234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206543_ok,t206544_ok,t206545_ok]
  decide +kernel
def t197233 : CertTree := (.conflictDup 3 5 5 7)
theorem t197233_ok : checkTreeNode 12 85 14 [1,8,0,4,13,6,11,0,7,3,2] [] [] t197233 = true := by
  decide +kernel
def t197232 : CertTree := (.conflictDup 2 4 5 7)
theorem t197232_ok : checkTreeNode 12 85 14 [1,8,13,4,0,6,11,0,7,3,2] [] [] t197232 = true := by
  decide +kernel
def t197231 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t197231_ok : checkTreeNode 12 85 14 [1,8,0,4,0,6,11,0,7,3,2] [13] [] t197231 = true := by
  decide +kernel
def t197230 : CertTree := (.conflictDup 3 6 8 11)
theorem t197230_ok : checkTreeNode 12 85 14 [1,10,0,4,8,6,9,7,13,3,2] [] [] t197230 = true := by
  decide +kernel
def t197229 : CertTree := (.conflictDup 1 3 4 7)
theorem t197229_ok : checkTreeNode 12 85 14 [1,10,13,4,8,6,9,7,0,3,2] [] [] t197229 = true := by
  decide +kernel
def t197228 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197228_ok : checkTreeNode 12 85 14 [1,10,0,4,8,6,9,7,0,3,2] [13] [] t197228 = true := by
  decide +kernel
def t197227 : CertTree := (.branch false t206540 [(2,t206541),(8,t206542)])
theorem t197227_ok : checkTreeNode 12 85 14 [1,9,0,4,7,6,12,8,0,3,2] [] [] t197227 = true := by
  dsimp only [t197227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206540_ok,t206541_ok,t206542_ok]
  decide +kernel
def t197226 : CertTree := (.advance 5 7 t206539)
theorem t197226_ok : checkTreeNode 12 85 14 [1,9,0,4,7,6,8,12,0,3,2] [] [] t197226 = true := by
  dsimp only [t197226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206539_ok]
  decide +kernel
def t197225 : CertTree := (.branch false t206536 [(2,t206537),(8,t206538)])
theorem t197225_ok : checkTreeNode 12 85 14 [1,8,0,4,7,6,12,10,0,3,2] [] [] t197225 = true := by
  dsimp only [t197225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206536_ok,t206537_ok,t206538_ok]
  decide +kernel
def t197224 : CertTree := (.branch false t206533 [(2,t206534),(8,t206535)])
theorem t197224_ok : checkTreeNode 12 85 14 [1,8,0,4,7,6,10,12,0,3,2] [] [] t197224 = true := by
  dsimp only [t197224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206533_ok,t206534_ok,t206535_ok]
  decide +kernel
def t177368 : CertTree := (.branch false t197235 [(2,t197236),(4,t197237),(6,t197238)])
theorem t177368_ok : checkTreeNode 12 85 13 [1,8,0,4,0,6,0,11,7,3,2] [] [] t177368 = true := by
  dsimp only [t177368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197235_ok,t197236_ok,t197237_ok,t197238_ok]
  decide +kernel
def t177367 : CertTree := (.branch false t197231 [(2,t197232),(4,t197233),(7,t197234)])
theorem t177367_ok : checkTreeNode 12 85 13 [1,8,0,4,0,6,11,0,7,3,2] [] [] t177367 = true := by
  dsimp only [t177367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197231_ok,t197232_ok,t197233_ok,t197234_ok]
  decide +kernel
def t177366 : CertTree := (.conflictDup 6 8 8 10)
theorem t177366_ok : checkTreeNode 12 85 13 [1,10,9,4,0,6,8,7,12,3,2] [] [] t177366 = true := by
  decide +kernel
def t177365 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c)] [])
theorem t177365_ok : checkTreeNode 12 85 13 [1,10,9,4,12,6,8,7,0,3,2] [] [] t177365 = true := by
  decide +kernel
def t177364 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t177364_ok : checkTreeNode 12 85 13 [1,10,9,4,0,6,8,7,0,3,2] [12] [] t177364 = true := by
  decide +kernel
def t177363 : CertTree := (.branch false t197228 [(2,t197229),(8,t197230)])
theorem t177363_ok : checkTreeNode 12 85 13 [1,10,0,4,8,6,9,7,0,3,2] [] [] t177363 = true := by
  dsimp only [t177363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197228_ok,t197229_ok,t197230_ok]
  decide +kernel
def t177362 : CertTree := (.conflictDup 5 7 8 11)
theorem t177362_ok : checkTreeNode 12 85 13 [1,8,0,4,10,6,11,7,12,3,2] [] [] t177362 = true := by
  decide +kernel
def t177361 : CertTree := (.conflictDup 1 4 5 8)
theorem t177361_ok : checkTreeNode 12 85 13 [1,8,12,4,10,6,11,7,0,3,2] [] [] t177361 = true := by
  decide +kernel
def t177360 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177360_ok : checkTreeNode 12 85 13 [1,8,0,4,10,6,11,7,0,3,2] [12] [] t177360 = true := by
  decide +kernel
def t177359 : CertTree := (.conflictDup 4 6 8 11)
theorem t177359_ok : checkTreeNode 12 85 13 [1,8,10,4,11,6,0,7,12,3,2] [] [] t177359 = true := by
  decide +kernel
def t177358 : CertTree := (.conflictDup 0 3 6 8)
theorem t177358_ok : checkTreeNode 12 85 13 [1,8,10,4,11,6,12,7,0,3,2] [] [] t177358 = true := by
  decide +kernel
def t177357 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177357_ok : checkTreeNode 12 85 13 [1,8,10,4,11,6,0,7,0,3,2] [12] [] t177357 = true := by
  decide +kernel
def t177356 : CertTree := (.conflictDup 3 5 8 11)
theorem t177356_ok : checkTreeNode 12 85 13 [1,8,0,4,12,6,7,10,11,3,2] [] [] t177356 = true := by
  decide +kernel
def t177355 : CertTree := (.conflictDup 2 4 8 11)
theorem t177355_ok : checkTreeNode 12 85 13 [1,8,12,4,0,6,7,10,11,3,2] [] [] t177355 = true := by
  decide +kernel
def t177354 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177354_ok : checkTreeNode 12 85 13 [1,8,0,4,0,6,7,10,11,3,2] [12] [] t177354 = true := by
  decide +kernel
def t177353 : CertTree := (.conflictDup 4 7 7 9)
theorem t177353_ok : checkTreeNode 12 85 13 [1,8,0,4,10,6,7,11,12,3,2] [] [] t177353 = true := by
  decide +kernel
def t177352 : CertTree := (.conflictDup 1 4 5 8)
theorem t177352_ok : checkTreeNode 12 85 13 [1,8,12,4,10,6,7,11,0,3,2] [] [] t177352 = true := by
  decide +kernel
def t177351 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177351_ok : checkTreeNode 12 85 13 [1,8,0,4,10,6,7,11,0,3,2] [12] [] t177351 = true := by
  decide +kernel
def t177350 : CertTree := (.conflictDup 3 6 8 11)
theorem t177350_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,0,8,12,3,2] [] [] t177350 = true := by
  decide +kernel
def t177349 : CertTree := (.advance 4 6 t197227)
theorem t177349_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,12,8,0,3,2] [] [] t177349 = true := by
  dsimp only [t177349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197227_ok]
  decide +kernel
def t177348 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t177348_ok : checkTreeNode 12 85 13 [1,9,12,4,7,6,0,8,0,3,2] [] [] t177348 = true := by
  decide +kernel
def t177347 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177347_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,0,8,0,3,2] [12] [] t177347 = true := by
  decide +kernel
def t177346 : CertTree := (.conflictDup 3 6 8 11)
theorem t177346_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,8,0,12,3,2] [] [] t177346 = true := by
  decide +kernel
def t177345 : CertTree := (.advance 4 6 t197226)
theorem t177345_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,8,12,0,3,2] [] [] t177345 = true := by
  dsimp only [t177345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197226_ok]
  decide +kernel
def t177344 : CertTree := (.conflictDup 1 3 4 7)
theorem t177344_ok : checkTreeNode 12 85 13 [1,9,12,4,7,6,8,0,0,3,2] [] [] t177344 = true := by
  decide +kernel
def t177343 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177343_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,8,0,0,3,2] [12] [] t177343 = true := by
  decide +kernel
def t177342 : CertTree := (.conflictDup 3 6 8 11)
theorem t177342_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,0,10,12,3,2] [] [] t177342 = true := by
  decide +kernel
def t177341 : CertTree := (.advance 4 6 t197225)
theorem t177341_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,12,10,0,3,2] [] [] t177341 = true := by
  dsimp only [t177341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197225_ok]
  decide +kernel
def t177340 : CertTree := (.dual 20 [(1,p 0x5cb4a0992730839441c8),(2,p 0x2e5a5044839839ca)] [])
theorem t177340_ok : checkTreeNode 12 85 13 [1,8,12,4,7,6,0,10,0,3,2] [] [] t177340 = true := by
  decide +kernel
def t177339 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177339_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,0,10,0,3,2] [12] [] t177339 = true := by
  decide +kernel
def t177338 : CertTree := (.conflictDup 3 6 8 11)
theorem t177338_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,10,0,12,3,2] [] [] t177338 = true := by
  decide +kernel
def t177337 : CertTree := (.advance 4 6 t197224)
theorem t177337_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,10,12,0,3,2] [] [] t177337 = true := by
  dsimp only [t177337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197224_ok]
  decide +kernel
def t177336 : CertTree := (.conflictDup 2 4 5 7)
theorem t177336_ok : checkTreeNode 12 85 13 [1,8,12,4,7,6,10,0,0,3,2] [] [] t177336 = true := by
  decide +kernel
def t177335 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177335_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,10,0,0,3,2] [12] [] t177335 = true := by
  decide +kernel
def t177334 : CertTree := (.conflictDup 0 3 8 11)
theorem t177334_ok : checkTreeNode 12 85 13 [1,9,7,4,0,6,8,0,12,3,2] [] [] t177334 = true := by
  decide +kernel
def t177333 : CertTree := (.conflictDup 1 4 6 8)
theorem t177333_ok : checkTreeNode 12 85 13 [1,9,7,4,0,6,8,12,0,3,2] [] [] t177333 = true := by
  decide +kernel
def t177332 : CertTree := (.conflictDup 1 3 3 5)
theorem t177332_ok : checkTreeNode 12 85 13 [1,9,7,4,12,6,8,0,0,3,2] [] [] t177332 = true := by
  decide +kernel
def t177331 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t177331_ok : checkTreeNode 12 85 13 [1,9,7,4,0,6,8,0,0,3,2] [12] [] t177331 = true := by
  decide +kernel
def t144397 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144397_ok : checkTreeNode 12 85 12 [1,0,9,4,0,6,8,11,7,3,2] [] [] t144397 = true := by
  decide +kernel
def t144396 : CertTree := (.dual 20 [(1,p 0x5cb41c5a0c2105122082),(7,p 0x21080a1082)] [])
theorem t144396_ok : checkTreeNode 12 85 12 [1,0,9,4,11,6,8,0,7,3,2] [] [] t144396 = true := by
  decide +kernel
def t144395 : CertTree := (.conflictDup 0 2 8 11)
theorem t144395_ok : checkTreeNode 12 85 12 [1,11,9,4,0,6,8,0,7,3,2] [] [] t144395 = true := by
  decide +kernel
def t144394 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t144394_ok : checkTreeNode 12 85 12 [1,0,9,4,0,6,8,0,7,3,2] [11] [] t144394 = true := by
  decide +kernel
def t144393 : CertTree := (.advance 8 11 t177368)
theorem t144393_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,0,11,7,3,2] [] [] t144393 = true := by
  dsimp only [t144393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177368_ok]
  decide +kernel
def t144392 : CertTree := (.advance 8 11 t177367)
theorem t144392_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,11,0,7,3,2] [] [] t144392 = true := by
  dsimp only [t144392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177367_ok]
  decide +kernel
def t144391 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t144391_ok : checkTreeNode 12 85 12 [1,8,0,4,11,6,0,0,7,3,2] [] [] t144391 = true := by
  decide +kernel
def t144390 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t144390_ok : checkTreeNode 12 85 12 [1,8,11,4,0,6,0,0,7,3,2] [] [] t144390 = true := by
  decide +kernel
def t144389 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t144389_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,0,0,7,3,2] [11] [] t144389 = true := by
  decide +kernel
def t144388 : CertTree := (.branch false t177364 [(4,t177365),(8,t177366)])
theorem t144388_ok : checkTreeNode 12 85 12 [1,10,9,4,0,6,8,7,0,3,2] [] [] t144388 = true := by
  dsimp only [t144388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177364_ok,t177365_ok,t177366_ok]
  decide +kernel
def t144387 : CertTree := (.conflictDup 5 7 8 10)
theorem t144387_ok : checkTreeNode 12 85 12 [1,9,0,4,0,6,8,7,11,3,2] [] [] t144387 = true := by
  decide +kernel
def t144386 : CertTree := (.conflictDup 3 5 6 8)
theorem t144386_ok : checkTreeNode 12 85 12 [1,9,0,4,11,6,8,7,0,3,2] [] [] t144386 = true := by
  decide +kernel
def t144385 : CertTree := (.conflictDup 2 4 6 8)
theorem t144385_ok : checkTreeNode 12 85 12 [1,9,11,4,0,6,8,7,0,3,2] [] [] t144385 = true := by
  decide +kernel
def t144384 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144384_ok : checkTreeNode 12 85 12 [1,9,0,4,0,6,8,7,0,3,2] [11] [] t144384 = true := by
  decide +kernel
def t144383 : CertTree := (.advance 3 5 t177363)
theorem t144383_ok : checkTreeNode 12 85 12 [1,10,0,4,8,6,9,7,0,3,2] [] [] t144383 = true := by
  dsimp only [t144383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177363_ok]
  decide +kernel
def t144382 : CertTree := (.conflictDup 4 6 8 10)
theorem t144382_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,0,7,11,3,2] [] [] t144382 = true := by
  decide +kernel
def t144381 : CertTree := (.conflictDup 3 6 6 8)
theorem t144381_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,11,7,0,3,2] [] [] t144381 = true := by
  decide +kernel
def t144380 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t144380_ok : checkTreeNode 12 85 12 [1,9,11,4,8,6,0,7,0,3,2] [] [] t144380 = true := by
  decide +kernel
def t144379 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144379_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,0,7,0,3,2] [11] [] t144379 = true := by
  decide +kernel
def t144378 : CertTree := (.conflictDup 1 4 7 10)
theorem t144378_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,0,7,11,3,2] [] [] t144378 = true := by
  decide +kernel
def t144377 : CertTree := (.conflictDup 0 3 6 8)
theorem t144377_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,11,7,0,3,2] [] [] t144377 = true := by
  decide +kernel
def t144376 : CertTree := (.conflictDup 1 3 4 6)
theorem t144376_ok : checkTreeNode 12 85 12 [1,9,8,4,11,6,0,7,0,3,2] [] [] t144376 = true := by
  decide +kernel
def t144375 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144375_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,0,7,0,3,2] [11] [] t144375 = true := by
  decide +kernel
def t144374 : CertTree := (.conflictDup 5 7 7 9)
theorem t144374_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,11,7,10,3,2] [] [] t144374 = true := by
  decide +kernel
def t144373 : CertTree := (.conflictDup 3 5 8 11)
theorem t144373_ok : checkTreeNode 12 85 12 [1,8,0,4,11,6,0,7,10,3,2] [] [] t144373 = true := by
  decide +kernel
def t144372 : CertTree := (.conflictDup 2 4 8 11)
theorem t144372_ok : checkTreeNode 12 85 12 [1,8,11,4,0,6,0,7,10,3,2] [] [] t144372 = true := by
  decide +kernel
def t144371 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144371_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,0,7,10,3,2] [11] [] t144371 = true := by
  decide +kernel
def t144370 : CertTree := (.conflictDup 5 7 8 11)
theorem t144370_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,10,7,11,3,2] [] [] t144370 = true := by
  decide +kernel
def t144369 : CertTree := (.conflictDup 4 6 6 8)
theorem t144369_ok : checkTreeNode 12 85 12 [1,8,0,4,11,6,10,7,0,3,2] [] [] t144369 = true := by
  decide +kernel
def t144368 : CertTree := (.conflictDup 1 4 5 8)
theorem t144368_ok : checkTreeNode 12 85 12 [1,8,11,4,0,6,10,7,0,3,2] [] [] t144368 = true := by
  decide +kernel
def t144367 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144367_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,10,7,0,3,2] [11] [] t144367 = true := by
  decide +kernel
def t144366 : CertTree := (.conflictDup 4 6 8 11)
theorem t144366_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,0,7,11,3,2] [] [] t144366 = true := by
  decide +kernel
def t144365 : CertTree := (.branch false t177360 [(2,t177361),(8,t177362)])
theorem t144365_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,11,7,0,3,2] [] [] t144365 = true := by
  dsimp only [t144365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177360_ok,t177361_ok,t177362_ok]
  decide +kernel
def t144364 : CertTree := (.conflictDup 0 3 3 6)
theorem t144364_ok : checkTreeNode 12 85 12 [1,8,11,4,10,6,0,7,0,3,2] [] [] t144364 = true := by
  decide +kernel
def t144363 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144363_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,0,7,0,3,2] [11] [] t144363 = true := by
  decide +kernel
def t144362 : CertTree := (.conflictDup 2 4 8 10)
theorem t144362_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,0,7,11,3,2] [] [] t144362 = true := by
  decide +kernel
def t144361 : CertTree := (.conflictDup 1 3 6 8)
theorem t144361_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,11,7,0,3,2] [] [] t144361 = true := by
  decide +kernel
def t144360 : CertTree := (.branch false t177357 [(6,t177358),(8,t177359)])
theorem t144360_ok : checkTreeNode 12 85 12 [1,8,10,4,11,6,0,7,0,3,2] [] [] t144360 = true := by
  dsimp only [t144360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177357_ok,t177358_ok,t177359_ok]
  decide +kernel
def t144359 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144359_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,0,7,0,3,2] [11] [] t144359 = true := by
  decide +kernel
def t144358 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t144358_ok : checkTreeNode 12 85 12 [1,9,0,4,0,6,7,8,11,3,2] [] [] t144358 = true := by
  decide +kernel
def t144357 : CertTree := (.conflictDup 3 5 6 8)
theorem t144357_ok : checkTreeNode 12 85 12 [1,9,0,4,11,6,7,8,0,3,2] [] [] t144357 = true := by
  decide +kernel
def t144356 : CertTree := (.conflictDup 2 4 6 8)
theorem t144356_ok : checkTreeNode 12 85 12 [1,9,11,4,0,6,7,8,0,3,2] [] [] t144356 = true := by
  decide +kernel
def t144355 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144355_ok : checkTreeNode 12 85 12 [1,9,0,4,0,6,7,8,0,3,2] [11] [] t144355 = true := by
  decide +kernel
def t144354 : CertTree := (.conflictDup 4 6 8 10)
theorem t144354_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,7,0,11,3,2] [] [] t144354 = true := by
  decide +kernel
def t144353 : CertTree := (.conflictDup 3 6 6 8)
theorem t144353_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,7,11,0,3,2] [] [] t144353 = true := by
  decide +kernel
def t144352 : CertTree := (.conflictDup 0 3 4 7)
theorem t144352_ok : checkTreeNode 12 85 12 [1,9,11,4,8,6,7,0,0,3,2] [] [] t144352 = true := by
  decide +kernel
def t144351 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144351_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,7,0,0,3,2] [11] [] t144351 = true := by
  decide +kernel
def t144350 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t144350_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,7,0,11,3,2] [] [] t144350 = true := by
  decide +kernel
def t144349 : CertTree := (.conflictDup 0 3 6 8)
theorem t144349_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,7,11,0,3,2] [] [] t144349 = true := by
  decide +kernel
def t144348 : CertTree := (.conflictDup 1 3 4 6)
theorem t144348_ok : checkTreeNode 12 85 12 [1,9,8,4,11,6,7,0,0,3,2] [] [] t144348 = true := by
  decide +kernel
def t144347 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t144347_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,7,0,0,3,2] [11] [] t144347 = true := by
  decide +kernel
def t144346 : CertTree := (.branch false t177354 [(2,t177355),(4,t177356)])
theorem t144346_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,7,10,11,3,2] [] [] t144346 = true := by
  dsimp only [t144346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177354_ok,t177355_ok,t177356_ok]
  decide +kernel
def t144345 : CertTree := (.conflictDup 4 6 6 8)
theorem t144345_ok : checkTreeNode 12 85 12 [1,8,0,4,11,6,7,10,0,3,2] [] [] t144345 = true := by
  decide +kernel
def t144344 : CertTree := (.conflictDup 1 4 5 8)
theorem t144344_ok : checkTreeNode 12 85 12 [1,8,11,4,0,6,7,10,0,3,2] [] [] t144344 = true := by
  decide +kernel
def t144343 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144343_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,7,10,0,3,2] [11] [] t144343 = true := by
  decide +kernel
def t144342 : CertTree := (.conflictDup 4 6 8 11)
theorem t144342_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,7,0,11,3,2] [] [] t144342 = true := by
  decide +kernel
def t144341 : CertTree := (.branch false t177351 [(2,t177352),(8,t177353)])
theorem t144341_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,7,11,0,3,2] [] [] t144341 = true := by
  dsimp only [t144341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177351_ok,t177352_ok,t177353_ok]
  decide +kernel
def t144340 : CertTree := (.conflictDup 1 4 4 7)
theorem t144340_ok : checkTreeNode 12 85 12 [1,8,11,4,10,6,7,0,0,3,2] [] [] t144340 = true := by
  decide +kernel
def t144339 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144339_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,7,0,0,3,2] [11] [] t144339 = true := by
  decide +kernel
def t144338 : CertTree := (.conflictDup 2 4 8 10)
theorem t144338_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,7,0,11,3,2] [] [] t144338 = true := by
  decide +kernel
def t144337 : CertTree := (.conflictDup 1 3 6 8)
theorem t144337_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,7,11,0,3,2] [] [] t144337 = true := by
  decide +kernel
def t144336 : CertTree := (.dual 3 [(1,p 0xba2420e)] [])
theorem t144336_ok : checkTreeNode 12 85 12 [1,8,10,4,11,6,7,0,0,3,2] [] [] t144336 = true := by
  decide +kernel
def t144335 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t144335_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,7,0,0,3,2] [11] [] t144335 = true := by
  decide +kernel
def t144334 : CertTree := (.branch false t177347 [(2,t177348),(6,t177349),(8,t177350)])
theorem t144334_ok : checkTreeNode 12 85 12 [1,9,0,4,7,6,0,8,0,3,2] [] [] t144334 = true := by
  dsimp only [t144334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177347_ok,t177348_ok,t177349_ok,t177350_ok]
  decide +kernel
def t144333 : CertTree := (.branch false t177343 [(2,t177344),(7,t177345),(8,t177346)])
theorem t144333_ok : checkTreeNode 12 85 12 [1,9,0,4,7,6,8,0,0,3,2] [] [] t144333 = true := by
  dsimp only [t144333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177343_ok,t177344_ok,t177345_ok,t177346_ok]
  decide +kernel
def t144332 : CertTree := (.branch false t177339 [(2,t177340),(6,t177341),(8,t177342)])
theorem t144332_ok : checkTreeNode 12 85 12 [1,8,0,4,7,6,0,10,0,3,2] [] [] t144332 = true := by
  dsimp only [t144332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177339_ok,t177340_ok,t177341_ok,t177342_ok]
  decide +kernel
def t144331 : CertTree := (.branch false t177335 [(2,t177336),(7,t177337),(8,t177338)])
theorem t144331_ok : checkTreeNode 12 85 12 [1,8,0,4,7,6,10,0,0,3,2] [] [] t144331 = true := by
  dsimp only [t144331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177335_ok,t177336_ok,t177337_ok,t177338_ok]
  decide +kernel
def t144330 : CertTree := (.branch false t177331 [(4,t177332),(7,t177333),(8,t177334)])
theorem t144330_ok : checkTreeNode 12 85 12 [1,9,7,4,0,6,8,0,0,3,2] [] [] t144330 = true := by
  dsimp only [t144330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177331_ok,t177332_ok,t177333_ok,t177334_ok]
  decide +kernel
def t105324 : CertTree := (.branch false t144394 [(1,t144395),(4,t144396),(7,t144397)])
theorem t105324_ok : checkTreeNode 12 85 11 [1,0,9,4,0,6,8,0,7,3,2] [] [] t105324 = true := by
  dsimp only [t105324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144394_ok,t144395_ok,t144396_ok,t144397_ok]
  decide +kernel
def t105323 : CertTree := (.branch false t144389 [(2,t144390),(4,t144391),(6,t144392),(7,t144393)])
theorem t105323_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,0,0,7,3,2] [] [] t105323 = true := by
  dsimp only [t105323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144389_ok,t144390_ok,t144391_ok,t144392_ok,t144393_ok]
  decide +kernel
def t105322 : CertTree := (.conflictDup 6 8 8 11)
theorem t105322_ok : checkTreeNode 12 85 11 [1,0,9,4,0,6,8,7,10,3,2] [] [] t105322 = true := by
  decide +kernel
def t105321 : CertTree := (.conflictDup 3 5 5 7)
theorem t105321_ok : checkTreeNode 12 85 11 [1,0,9,4,10,6,8,7,0,3,2] [] [] t105321 = true := by
  decide +kernel
def t105320 : CertTree := (.advance 0 2 t144388)
theorem t105320_ok : checkTreeNode 12 85 11 [1,10,9,4,0,6,8,7,0,3,2] [] [] t105320 = true := by
  dsimp only [t105320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144388_ok]
  decide +kernel
def t105319 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105319_ok : checkTreeNode 12 85 11 [1,0,9,4,0,6,8,7,0,3,2] [10] [] t105319 = true := by
  decide +kernel
def t105318 : CertTree := (.branch false t144384 [(2,t144385),(4,t144386),(8,t144387)])
theorem t105318_ok : checkTreeNode 12 85 11 [1,9,0,4,0,6,8,7,0,3,2] [] [] t105318 = true := by
  dsimp only [t105318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144384_ok,t144385_ok,t144386_ok,t144387_ok]
  decide +kernel
def t105317 : CertTree := (.conflictDup 5 7 8 11)
theorem t105317_ok : checkTreeNode 12 85 11 [1,0,0,4,8,6,9,7,10,3,2] [] [] t105317 = true := by
  decide +kernel
def t105316 : CertTree := (.conflictDup 2 5 5 8)
theorem t105316_ok : checkTreeNode 12 85 11 [1,0,10,4,8,6,9,7,0,3,2] [] [] t105316 = true := by
  decide +kernel
def t105315 : CertTree := (.advance 0 2 t144383)
theorem t105315_ok : checkTreeNode 12 85 11 [1,10,0,4,8,6,9,7,0,3,2] [] [] t105315 = true := by
  dsimp only [t105315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144383_ok]
  decide +kernel
def t105314 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t105314_ok : checkTreeNode 12 85 11 [1,0,0,4,8,6,9,7,0,3,2] [10] [] t105314 = true := by
  decide +kernel
def t105313 : CertTree := (.branch false t144379 [(2,t144380),(6,t144381),(8,t144382)])
theorem t105313_ok : checkTreeNode 12 85 11 [1,9,0,4,8,6,0,7,0,3,2] [] [] t105313 = true := by
  dsimp only [t105313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144379_ok,t144380_ok,t144381_ok,t144382_ok]
  decide +kernel
def t105312 : CertTree := (.conflictDup 5 7 8 11)
theorem t105312_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,9,7,10,3,2] [] [] t105312 = true := by
  decide +kernel
def t105311 : CertTree := (.conflictDup 4 6 6 8)
theorem t105311_ok : checkTreeNode 12 85 11 [1,0,8,4,10,6,9,7,0,3,2] [] [] t105311 = true := by
  decide +kernel
def t105310 : CertTree := (.conflictDup 1 4 5 8)
theorem t105310_ok : checkTreeNode 12 85 11 [1,10,8,4,0,6,9,7,0,3,2] [] [] t105310 = true := by
  decide +kernel
def t105309 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105309_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,9,7,0,3,2] [10] [] t105309 = true := by
  decide +kernel
def t105308 : CertTree := (.branch false t144375 [(4,t144376),(6,t144377),(8,t144378)])
theorem t105308_ok : checkTreeNode 12 85 11 [1,9,8,4,0,6,0,7,0,3,2] [] [] t105308 = true := by
  dsimp only [t105308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144375_ok,t144376_ok,t144377_ok,t144378_ok]
  decide +kernel
def t105307 : CertTree := (.branch false t144371 [(2,t144372),(4,t144373),(6,t144374)])
theorem t105307_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,0,7,10,3,2] [] [] t105307 = true := by
  dsimp only [t105307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144371_ok,t144372_ok,t144373_ok,t144374_ok]
  decide +kernel
def t105306 : CertTree := (.branch false t144367 [(2,t144368),(4,t144369),(8,t144370)])
theorem t105306_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,10,7,0,3,2] [] [] t105306 = true := by
  dsimp only [t105306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144367_ok,t144368_ok,t144369_ok,t144370_ok]
  decide +kernel
def t105305 : CertTree := (.branch false t144363 [(2,t144364),(6,t144365),(8,t144366)])
theorem t105305_ok : checkTreeNode 12 85 11 [1,8,0,4,10,6,0,7,0,3,2] [] [] t105305 = true := by
  dsimp only [t105305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144363_ok,t144364_ok,t144365_ok,t144366_ok]
  decide +kernel
def t105304 : CertTree := (.branch false t144359 [(4,t144360),(6,t144361),(8,t144362)])
theorem t105304_ok : checkTreeNode 12 85 11 [1,8,10,4,0,6,0,7,0,3,2] [] [] t105304 = true := by
  dsimp only [t105304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144359_ok,t144360_ok,t144361_ok,t144362_ok]
  decide +kernel
def t105303 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105303_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,0,7,0,3,2] [10] [] t105303 = true := by
  decide +kernel
def t105302 : CertTree := (.branch false t144355 [(2,t144356),(4,t144357),(8,t144358)])
theorem t105302_ok : checkTreeNode 12 85 11 [1,9,0,4,0,6,7,8,0,3,2] [] [] t105302 = true := by
  dsimp only [t105302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144355_ok,t144356_ok,t144357_ok,t144358_ok]
  decide +kernel
def t105301 : CertTree := (.branch false t144351 [(2,t144352),(7,t144353),(8,t144354)])
theorem t105301_ok : checkTreeNode 12 85 11 [1,9,0,4,8,6,7,0,0,3,2] [] [] t105301 = true := by
  dsimp only [t105301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144351_ok,t144352_ok,t144353_ok,t144354_ok]
  decide +kernel
def t105300 : CertTree := (.conflictDup 5 7 8 10)
theorem t105300_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,7,9,10,3,2] [] [] t105300 = true := by
  decide +kernel
def t105299 : CertTree := (.conflictDup 4 6 6 8)
theorem t105299_ok : checkTreeNode 12 85 11 [1,0,8,4,10,6,7,9,0,3,2] [] [] t105299 = true := by
  decide +kernel
def t105298 : CertTree := (.conflictDup 1 4 5 8)
theorem t105298_ok : checkTreeNode 12 85 11 [1,10,8,4,0,6,7,9,0,3,2] [] [] t105298 = true := by
  decide +kernel
def t105297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105297_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,7,9,0,3,2] [10] [] t105297 = true := by
  decide +kernel
def t105296 : CertTree := (.branch false t144347 [(4,t144348),(7,t144349),(8,t144350)])
theorem t105296_ok : checkTreeNode 12 85 11 [1,9,8,4,0,6,7,0,0,3,2] [] [] t105296 = true := by
  dsimp only [t105296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144347_ok,t144348_ok,t144349_ok,t144350_ok]
  decide +kernel
def t105295 : CertTree := (.conflictDup 5 7 8 10)
theorem t105295_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,7,0,10,3,2] [] [] t105295 = true := by
  decide +kernel
def t105294 : CertTree := (.branch false t144343 [(2,t144344),(4,t144345),(8,t144346)])
theorem t105294_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,7,10,0,3,2] [] [] t105294 = true := by
  dsimp only [t105294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144343_ok,t144344_ok,t144345_ok,t144346_ok]
  decide +kernel
def t105293 : CertTree := (.branch false t144339 [(2,t144340),(7,t144341),(8,t144342)])
theorem t105293_ok : checkTreeNode 12 85 11 [1,8,0,4,10,6,7,0,0,3,2] [] [] t105293 = true := by
  dsimp only [t105293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144339_ok,t144340_ok,t144341_ok,t144342_ok]
  decide +kernel
def t105292 : CertTree := (.branch false t144335 [(4,t144336),(7,t144337),(8,t144338)])
theorem t105292_ok : checkTreeNode 12 85 11 [1,8,10,4,0,6,7,0,0,3,2] [] [] t105292 = true := by
  dsimp only [t105292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144335_ok,t144336_ok,t144337_ok,t144338_ok]
  decide +kernel
def t105291 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t105291_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,7,0,0,3,2] [10] [] t105291 = true := by
  decide +kernel
def t105290 : CertTree := (.advance 3 5 t144334)
theorem t105290_ok : checkTreeNode 12 85 11 [1,9,0,4,7,6,0,8,0,3,2] [] [] t105290 = true := by
  dsimp only [t105290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144334_ok]
  decide +kernel
def t105289 : CertTree := (.advance 3 5 t144333)
theorem t105289_ok : checkTreeNode 12 85 11 [1,9,0,4,7,6,8,0,0,3,2] [] [] t105289 = true := by
  dsimp only [t105289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144333_ok]
  decide +kernel
def t105288 : CertTree := (.conflictDup 4 6 8 10)
theorem t105288_ok : checkTreeNode 12 85 11 [1,8,0,4,7,6,0,0,10,3,2] [] [] t105288 = true := by
  decide +kernel
def t105287 : CertTree := (.advance 3 5 t144332)
theorem t105287_ok : checkTreeNode 12 85 11 [1,8,0,4,7,6,0,10,0,3,2] [] [] t105287 = true := by
  dsimp only [t105287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144332_ok]
  decide +kernel
def t105286 : CertTree := (.advance 3 5 t144331)
theorem t105286_ok : checkTreeNode 12 85 11 [1,8,0,4,7,6,10,0,0,3,2] [] [] t105286 = true := by
  dsimp only [t105286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144331_ok]
  decide +kernel
def t105285 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t105285_ok : checkTreeNode 12 85 11 [1,8,10,4,7,6,0,0,0,3,2] [] [] t105285 = true := by
  decide +kernel
def t105284 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t105284_ok : checkTreeNode 12 85 11 [1,8,0,4,7,6,0,0,0,3,2] [10] [] t105284 = true := by
  decide +kernel
def t105283 : CertTree := (.conflictDup 5 7 8 11)
theorem t105283_ok : checkTreeNode 12 85 11 [1,0,7,4,0,6,9,8,10,3,2] [] [] t105283 = true := by
  decide +kernel
def t105282 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t105282_ok : checkTreeNode 12 85 11 [1,0,7,4,10,6,9,8,0,3,2] [] [] t105282 = true := by
  decide +kernel
def t105281 : CertTree := (.conflictDup 1 3 6 8)
theorem t105281_ok : checkTreeNode 12 85 11 [1,10,7,4,0,6,9,8,0,3,2] [] [] t105281 = true := by
  decide +kernel
def t105280 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105280_ok : checkTreeNode 12 85 11 [1,0,7,4,0,6,9,8,0,3,2] [10] [] t105280 = true := by
  decide +kernel
def t105279 : CertTree := (.dual 10 [(1,p 0x1e394818a3122082),(2,p 0x14a50a1082)] [])
theorem t105279_ok : checkTreeNode 12 85 11 [1,0,7,4,0,6,8,9,10,3,2] [] [] t105279 = true := by
  decide +kernel
def t105278 : CertTree := (.conflictDup 3 5 5 7)
theorem t105278_ok : checkTreeNode 12 85 11 [1,0,7,4,10,6,8,9,0,3,2] [] [] t105278 = true := by
  decide +kernel
def t105277 : CertTree := (.conflictDup 1 3 6 8)
theorem t105277_ok : checkTreeNode 12 85 11 [1,10,7,4,0,6,8,9,0,3,2] [] [] t105277 = true := by
  decide +kernel
def t105276 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105276_ok : checkTreeNode 12 85 11 [1,0,7,4,0,6,8,9,0,3,2] [10] [] t105276 = true := by
  decide +kernel
def t105275 : CertTree := (.advance 2 4 t144330)
theorem t105275_ok : checkTreeNode 12 85 11 [1,9,7,4,0,6,8,0,0,3,2] [] [] t105275 = true := by
  dsimp only [t105275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144330_ok]
  decide +kernel
def t67524 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t67524_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,8,9,7,3,2] [] [] t67524 = true := by
  decide +kernel
def t67523 : CertTree := (.dual 10005 [(556,p 0x2e5a0e29061082884107962882),(1944,p 0x842048a1082),(833,p 0x21080a1082)] [])
theorem t67523_ok : checkTreeNode 12 85 10 [1,0,0,4,9,6,8,0,7,3,2] [] [] t67523 = true := by
  decide +kernel
def t67522 : CertTree := (.advance 8 10 t105324)
theorem t67522_ok : checkTreeNode 12 85 10 [1,0,9,4,0,6,8,0,7,3,2] [] [] t67522 = true := by
  dsimp only [t67522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105324_ok]
  decide +kernel
def t67521 : CertTree := (.conflictDup 0 2 8 10)
theorem t67521_ok : checkTreeNode 12 85 10 [1,9,0,4,0,6,8,0,7,3,2] [] [] t67521 = true := by
  decide +kernel
def t67520 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t67520_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,8,0,7,3,2] [9] [] t67520 = true := by
  decide +kernel
def t67519 : CertTree := (.advance 8 10 t105323)
theorem t67519_ok : checkTreeNode 12 85 10 [1,8,0,4,0,6,0,0,7,3,2] [] [] t67519 = true := by
  dsimp only [t67519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105323_ok]
  decide +kernel
def t67518 : CertTree := (.conflictDup 5 7 8 11)
theorem t67518_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,8,7,9,3,2] [] [] t67518 = true := by
  decide +kernel
def t67517 : CertTree := (.conflictDup 4 6 6 8)
theorem t67517_ok : checkTreeNode 12 85 10 [1,0,0,4,9,6,8,7,0,3,2] [] [] t67517 = true := by
  decide +kernel
def t67516 : CertTree := (.branch false t105319 [(1,t105320),(4,t105321),(8,t105322)])
theorem t67516_ok : checkTreeNode 12 85 10 [1,0,9,4,0,6,8,7,0,3,2] [] [] t67516 = true := by
  dsimp only [t67516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105319_ok,t105320_ok,t105321_ok,t105322_ok]
  decide +kernel
def t67515 : CertTree := (.advance 0 2 t105318)
theorem t67515_ok : checkTreeNode 12 85 10 [1,9,0,4,0,6,8,7,0,3,2] [] [] t67515 = true := by
  dsimp only [t67515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105318_ok]
  decide +kernel
def t67514 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t67514_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,8,7,0,3,2] [9] [] t67514 = true := by
  decide +kernel
def t67513 : CertTree := (.conflictDup 4 6 8 11)
theorem t67513_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,0,7,9,3,2] [] [] t67513 = true := by
  decide +kernel
def t67512 : CertTree := (.branch false t105314 [(1,t105315),(2,t105316),(8,t105317)])
theorem t67512_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,9,7,0,3,2] [] [] t67512 = true := by
  dsimp only [t67512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105314_ok,t105315_ok,t105316_ok,t105317_ok]
  decide +kernel
def t67511 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67511_ok : checkTreeNode 12 85 10 [1,0,9,4,8,6,0,7,0,3,2] [] [] t67511 = true := by
  decide +kernel
def t67510 : CertTree := (.advance 0 2 t105313)
theorem t67510_ok : checkTreeNode 12 85 10 [1,9,0,4,8,6,0,7,0,3,2] [] [] t67510 = true := by
  dsimp only [t67510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105313_ok]
  decide +kernel
def t67509 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67509_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,0,7,0,3,2] [9] [] t67509 = true := by
  decide +kernel
def t67508 : CertTree := (.conflictDup 2 4 8 10)
theorem t67508_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,0,7,9,3,2] [] [] t67508 = true := by
  decide +kernel
def t67507 : CertTree := (.branch false t105309 [(1,t105310),(4,t105311),(8,t105312)])
theorem t67507_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,9,7,0,3,2] [] [] t67507 = true := by
  dsimp only [t67507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105309_ok,t105310_ok,t105311_ok,t105312_ok]
  decide +kernel
def t67506 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67506_ok : checkTreeNode 12 85 10 [1,0,8,4,9,6,0,7,0,3,2] [] [] t67506 = true := by
  decide +kernel
def t67505 : CertTree := (.advance 0 2 t105308)
theorem t67505_ok : checkTreeNode 12 85 10 [1,9,8,4,0,6,0,7,0,3,2] [] [] t67505 = true := by
  dsimp only [t67505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105308_ok]
  decide +kernel
def t67504 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67504_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,0,7,0,3,2] [9] [] t67504 = true := by
  decide +kernel
def t67503 : CertTree := (.branch false t105303 [(2,t105304),(4,t105305),(6,t105306),(8,t105307)])
theorem t67503_ok : checkTreeNode 12 85 10 [1,8,0,4,0,6,0,7,0,3,2] [] [] t67503 = true := by
  dsimp only [t67503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105303_ok,t105304_ok,t105305_ok,t105306_ok,t105307_ok]
  decide +kernel
def t67502 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t67502_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,7,8,9,3,2] [] [] t67502 = true := by
  decide +kernel
def t67501 : CertTree := (.conflictDup 4 6 6 8)
theorem t67501_ok : checkTreeNode 12 85 10 [1,0,0,4,9,6,7,8,0,3,2] [] [] t67501 = true := by
  decide +kernel
def t67500 : CertTree := (.conflictDup 2 4 5 7)
theorem t67500_ok : checkTreeNode 12 85 10 [1,0,9,4,0,6,7,8,0,3,2] [] [] t67500 = true := by
  decide +kernel
def t67499 : CertTree := (.advance 0 2 t105302)
theorem t67499_ok : checkTreeNode 12 85 10 [1,9,0,4,0,6,7,8,0,3,2] [] [] t67499 = true := by
  dsimp only [t67499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105302_ok]
  decide +kernel
def t67498 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t67498_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,7,8,0,3,2] [9] [] t67498 = true := by
  decide +kernel
def t67497 : CertTree := (.conflictDup 4 6 8 11)
theorem t67497_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,7,0,9,3,2] [] [] t67497 = true := by
  decide +kernel
def t67496 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t67496_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,7,9,0,3,2] [] [] t67496 = true := by
  decide +kernel
def t67495 : CertTree := (.conflictDup 2 4 5 7)
theorem t67495_ok : checkTreeNode 12 85 10 [1,0,9,4,8,6,7,0,0,3,2] [] [] t67495 = true := by
  decide +kernel
def t67494 : CertTree := (.advance 0 2 t105301)
theorem t67494_ok : checkTreeNode 12 85 10 [1,9,0,4,8,6,7,0,0,3,2] [] [] t67494 = true := by
  dsimp only [t67494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105301_ok]
  decide +kernel
def t67493 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67493_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,7,0,0,3,2] [9] [] t67493 = true := by
  decide +kernel
def t67492 : CertTree := (.conflictDup 2 4 8 10)
theorem t67492_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,7,0,9,3,2] [] [] t67492 = true := by
  decide +kernel
def t67491 : CertTree := (.branch false t105297 [(1,t105298),(4,t105299),(8,t105300)])
theorem t67491_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,7,9,0,3,2] [] [] t67491 = true := by
  dsimp only [t67491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105297_ok,t105298_ok,t105299_ok,t105300_ok]
  decide +kernel
def t67490 : CertTree := (.conflictDup 3 5 5 7)
theorem t67490_ok : checkTreeNode 12 85 10 [1,0,8,4,9,6,7,0,0,3,2] [] [] t67490 = true := by
  decide +kernel
def t67489 : CertTree := (.advance 0 2 t105296)
theorem t67489_ok : checkTreeNode 12 85 10 [1,9,8,4,0,6,7,0,0,3,2] [] [] t67489 = true := by
  dsimp only [t67489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105296_ok]
  decide +kernel
def t67488 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67488_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,7,0,0,3,2] [9] [] t67488 = true := by
  decide +kernel
def t67487 : CertTree := (.branch false t105291 [(2,t105292),(4,t105293),(7,t105294),(8,t105295)])
theorem t67487_ok : checkTreeNode 12 85 10 [1,8,0,4,0,6,7,0,0,3,2] [] [] t67487 = true := by
  dsimp only [t67487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105291_ok,t105292_ok,t105293_ok,t105294_ok,t105295_ok]
  decide +kernel
def t67486 : CertTree := (.conflictDup 3 6 7 9)
theorem t67486_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,0,8,9,3,2] [] [] t67486 = true := by
  decide +kernel
def t67485 : CertTree := (.conflictDup 3 6 6 8)
theorem t67485_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,9,8,0,3,2] [] [] t67485 = true := by
  decide +kernel
def t67484 : CertTree := (.conflictDup 2 4 4 6)
theorem t67484_ok : checkTreeNode 12 85 10 [1,0,9,4,7,6,0,8,0,3,2] [] [] t67484 = true := by
  decide +kernel
def t67483 : CertTree := (.advance 0 2 t105290)
theorem t67483_ok : checkTreeNode 12 85 10 [1,9,0,4,7,6,0,8,0,3,2] [] [] t67483 = true := by
  dsimp only [t67483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105290_ok]
  decide +kernel
def t67482 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67482_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,0,8,0,3,2] [9] [] t67482 = true := by
  decide +kernel
def t67481 : CertTree := (.conflictDup 5 7 8 11)
theorem t67481_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,8,0,9,3,2] [] [] t67481 = true := by
  decide +kernel
def t67480 : CertTree := (.conflictDup 3 6 6 8)
theorem t67480_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,8,9,0,3,2] [] [] t67480 = true := by
  decide +kernel
def t67479 : CertTree := (.conflictDup 2 4 4 6)
theorem t67479_ok : checkTreeNode 12 85 10 [1,0,9,4,7,6,8,0,0,3,2] [] [] t67479 = true := by
  decide +kernel
def t67478 : CertTree := (.advance 0 2 t105289)
theorem t67478_ok : checkTreeNode 12 85 10 [1,9,0,4,7,6,8,0,0,3,2] [] [] t67478 = true := by
  dsimp only [t67478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105289_ok]
  decide +kernel
def t67477 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67477_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,8,0,0,3,2] [9] [] t67477 = true := by
  decide +kernel
def t67476 : CertTree := (.branch false t105284 [(2,t105285),(6,t105286),(7,t105287),(8,t105288)])
theorem t67476_ok : checkTreeNode 12 85 10 [1,8,0,4,7,6,0,0,0,3,2] [] [] t67476 = true := by
  dsimp only [t67476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105284_ok,t105285_ok,t105286_ok,t105287_ok,t105288_ok]
  decide +kernel
def t67475 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67475_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,0,8,9,3,2] [] [] t67475 = true := by
  decide +kernel
def t67474 : CertTree := (.branch false t105280 [(1,t105281),(4,t105282),(8,t105283)])
theorem t67474_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,9,8,0,3,2] [] [] t67474 = true := by
  dsimp only [t67474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105280_ok,t105281_ok,t105282_ok,t105283_ok]
  decide +kernel
def t67473 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67473_ok : checkTreeNode 12 85 10 [1,0,7,4,9,6,0,8,0,3,2] [] [] t67473 = true := by
  decide +kernel
def t67472 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] [])
theorem t67472_ok : checkTreeNode 12 85 10 [1,9,7,4,0,6,0,8,0,3,2] [] [] t67472 = true := by
  decide +kernel
def t67471 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67471_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,0,8,0,3,2] [9] [] t67471 = true := by
  decide +kernel
def t67470 : CertTree := (.conflictDup 5 7 8 11)
theorem t67470_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,8,0,9,3,2] [] [] t67470 = true := by
  decide +kernel
def t67469 : CertTree := (.branch false t105276 [(1,t105277),(4,t105278),(8,t105279)])
theorem t67469_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,8,9,0,3,2] [] [] t67469 = true := by
  dsimp only [t67469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105276_ok,t105277_ok,t105278_ok,t105279_ok]
  decide +kernel
def t67468 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t67468_ok : checkTreeNode 12 85 10 [1,0,7,4,9,6,8,0,0,3,2] [] [] t67468 = true := by
  decide +kernel
def t67467 : CertTree := (.advance 0 2 t105275)
theorem t67467_ok : checkTreeNode 12 85 10 [1,9,7,4,0,6,8,0,0,3,2] [] [] t67467 = true := by
  dsimp only [t67467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105275_ok]
  decide +kernel
def t67466 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67466_ok : checkTreeNode 12 85 10 [1,0,7,4,0,6,8,0,0,3,2] [9] [] t67466 = true := by
  decide +kernel
def t36319 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t36319_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,8,7,3,2] [] [] t36319 = true := by
  decide +kernel
def t36318 : CertTree := (.branch false t67520 [(1,t67521),(2,t67522),(4,t67523),(7,t67524)])
theorem t36318_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,8,0,7,3,2] [] [] t36318 = true := by
  dsimp only [t36318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67520_ok,t67521_ok,t67522_ok,t67523_ok,t67524_ok]
  decide +kernel
def t36317 : CertTree := (.conflictDup 3 5 8 11)
theorem t36317_ok : checkTreeNode 12 85 9 [1,0,0,4,8,6,0,0,7,3,2] [] [] t36317 = true := by
  decide +kernel
def t36316 : CertTree := (.conflictDup 2 4 8 11)
theorem t36316_ok : checkTreeNode 12 85 9 [1,0,8,4,0,6,0,0,7,3,2] [] [] t36316 = true := by
  decide +kernel
def t36315 : CertTree := (.advance 0 2 t67519)
theorem t36315_ok : checkTreeNode 12 85 9 [1,8,0,4,0,6,0,0,7,3,2] [] [] t36315 = true := by
  dsimp only [t36315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67519_ok]
  decide +kernel
def t36314 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36314_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,0,7,3,2] [8] [] t36314 = true := by
  decide +kernel
def t36313 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t36313_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,7,8,3,2] [] [] t36313 = true := by
  decide +kernel
def t36312 : CertTree := (.branch false t67514 [(1,t67515),(2,t67516),(4,t67517),(8,t67518)])
theorem t36312_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,8,7,0,3,2] [] [] t36312 = true := by
  dsimp only [t36312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67514_ok,t67515_ok,t67516_ok,t67517_ok,t67518_ok]
  decide +kernel
def t36311 : CertTree := (.branch false t67509 [(1,t67510),(2,t67511),(6,t67512),(8,t67513)])
theorem t36311_ok : checkTreeNode 12 85 9 [1,0,0,4,8,6,0,7,0,3,2] [] [] t36311 = true := by
  dsimp only [t36311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67509_ok,t67510_ok,t67511_ok,t67512_ok,t67513_ok]
  decide +kernel
def t36310 : CertTree := (.branch false t67504 [(1,t67505),(4,t67506),(6,t67507),(8,t67508)])
theorem t36310_ok : checkTreeNode 12 85 9 [1,0,8,4,0,6,0,7,0,3,2] [] [] t36310 = true := by
  dsimp only [t36310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67504_ok,t67505_ok,t67506_ok,t67507_ok,t67508_ok]
  decide +kernel
def t36309 : CertTree := (.advance 0 2 t67503)
theorem t36309_ok : checkTreeNode 12 85 9 [1,8,0,4,0,6,0,7,0,3,2] [] [] t36309 = true := by
  dsimp only [t36309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67503_ok]
  decide +kernel
def t36308 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36308_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,7,0,3,2] [8] [] t36308 = true := by
  decide +kernel
def t36307 : CertTree := (.conflictDup 5 7 8 11)
theorem t36307_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,7,0,8,3,2] [] [] t36307 = true := by
  decide +kernel
def t36306 : CertTree := (.branch false t67498 [(1,t67499),(2,t67500),(4,t67501),(8,t67502)])
theorem t36306_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,7,8,0,3,2] [] [] t36306 = true := by
  dsimp only [t36306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67498_ok,t67499_ok,t67500_ok,t67501_ok,t67502_ok]
  decide +kernel
def t36305 : CertTree := (.branch false t67493 [(1,t67494),(2,t67495),(7,t67496),(8,t67497)])
theorem t36305_ok : checkTreeNode 12 85 9 [1,0,0,4,8,6,7,0,0,3,2] [] [] t36305 = true := by
  dsimp only [t36305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67493_ok,t67494_ok,t67495_ok,t67496_ok,t67497_ok]
  decide +kernel
def t36304 : CertTree := (.branch false t67488 [(1,t67489),(4,t67490),(7,t67491),(8,t67492)])
theorem t36304_ok : checkTreeNode 12 85 9 [1,0,8,4,0,6,7,0,0,3,2] [] [] t36304 = true := by
  dsimp only [t36304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67488_ok,t67489_ok,t67490_ok,t67491_ok,t67492_ok]
  decide +kernel
def t36303 : CertTree := (.advance 0 2 t67487)
theorem t36303_ok : checkTreeNode 12 85 9 [1,8,0,4,0,6,7,0,0,3,2] [] [] t36303 = true := by
  dsimp only [t36303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67487_ok]
  decide +kernel
def t36302 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t36302_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,7,0,0,3,2] [8] [] t36302 = true := by
  decide +kernel
def t36301 : CertTree := (.conflictDup 4 6 8 11)
theorem t36301_ok : checkTreeNode 12 85 9 [1,0,0,4,7,6,0,0,8,3,2] [] [] t36301 = true := by
  decide +kernel
def t36300 : CertTree := (.branch false t67482 [(1,t67483),(2,t67484),(6,t67485),(8,t67486)])
theorem t36300_ok : checkTreeNode 12 85 9 [1,0,0,4,7,6,0,8,0,3,2] [] [] t36300 = true := by
  dsimp only [t36300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67482_ok,t67483_ok,t67484_ok,t67485_ok,t67486_ok]
  decide +kernel
def t36299 : CertTree := (.branch false t67477 [(1,t67478),(2,t67479),(7,t67480),(8,t67481)])
theorem t36299_ok : checkTreeNode 12 85 9 [1,0,0,4,7,6,8,0,0,3,2] [] [] t36299 = true := by
  dsimp only [t36299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67477_ok,t67478_ok,t67479_ok,t67480_ok,t67481_ok]
  decide +kernel
def t36298 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t36298_ok : checkTreeNode 12 85 9 [1,0,8,4,7,6,0,0,0,3,2] [] [] t36298 = true := by
  decide +kernel
def t36297 : CertTree := (.advance 0 2 t67476)
theorem t36297_ok : checkTreeNode 12 85 9 [1,8,0,4,7,6,0,0,0,3,2] [] [] t36297 = true := by
  dsimp only [t36297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67476_ok]
  decide +kernel
def t36296 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t36296_ok : checkTreeNode 12 85 9 [1,0,0,4,7,6,0,0,0,3,2] [8] [] t36296 = true := by
  decide +kernel
def t36295 : CertTree := (.conflictDup 2 4 8 10)
theorem t36295_ok : checkTreeNode 12 85 9 [1,0,7,4,0,6,0,0,8,3,2] [] [] t36295 = true := by
  decide +kernel
def t36294 : CertTree := (.branch false t67471 [(1,t67472),(4,t67473),(6,t67474),(8,t67475)])
theorem t36294_ok : checkTreeNode 12 85 9 [1,0,7,4,0,6,0,8,0,3,2] [] [] t36294 = true := by
  dsimp only [t36294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67471_ok,t67472_ok,t67473_ok,t67474_ok,t67475_ok]
  decide +kernel
def t36293 : CertTree := (.branch false t67466 [(1,t67467),(4,t67468),(7,t67469),(8,t67470)])
theorem t36293_ok : checkTreeNode 12 85 9 [1,0,7,4,0,6,8,0,0,3,2] [] [] t36293 = true := by
  dsimp only [t36293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67466_ok,t67467_ok,t67468_ok,t67469_ok,t67470_ok]
  decide +kernel
def t36292 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t36292_ok : checkTreeNode 12 85 9 [1,0,7,4,8,6,0,0,0,3,2] [] [] t36292 = true := by
  decide +kernel
def t36291 : CertTree := (.dual 8 [(1,p 0x2eaa241cc3462902946),(1,p 0x174511ce61a2948),(1,p 0x2239ce)] [])
theorem t36291_ok : checkTreeNode 12 85 9 [1,8,7,4,0,6,0,0,0,3,2] [] [] t36291 = true := by
  decide +kernel
def t36290 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36290_ok : checkTreeNode 12 85 9 [1,0,7,4,0,6,0,0,0,3,2] [8] [] t36290 = true := by
  decide +kernel
def t18430 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t18430_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,6,0,0,3,2] [7] [] t18430 = true := by
  decide +kernel
def t18429 : CertTree := (.branch false t36314 [(1,t36315),(2,t36316),(4,t36317),(6,t36318),(7,t36319)])
theorem t18429_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,0,7,3,2] [] [] t18429 = true := by
  dsimp only [t18429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36314_ok,t36315_ok,t36316_ok,t36317_ok,t36318_ok,t36319_ok]
  decide +kernel
def t18428 : CertTree := (.branch false t36308 [(1,t36309),(2,t36310),(4,t36311),(6,t36312),(8,t36313)])
theorem t18428_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,7,0,3,2] [] [] t18428 = true := by
  dsimp only [t18428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36308_ok,t36309_ok,t36310_ok,t36311_ok,t36312_ok,t36313_ok]
  decide +kernel
def t18427 : CertTree := (.branch false t36302 [(1,t36303),(2,t36304),(4,t36305),(7,t36306),(8,t36307)])
theorem t18427_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,7,0,0,3,2] [] [] t18427 = true := by
  dsimp only [t18427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36302_ok,t36303_ok,t36304_ok,t36305_ok,t36306_ok,t36307_ok]
  decide +kernel
def t18426 : CertTree := (.branch false t36296 [(1,t36297),(2,t36298),(6,t36299),(7,t36300),(8,t36301)])
theorem t18426_ok : checkTreeNode 12 85 8 [1,0,0,4,7,6,0,0,0,3,2] [] [] t18426 = true := by
  dsimp only [t18426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36296_ok,t36297_ok,t36298_ok,t36299_ok,t36300_ok,t36301_ok]
  decide +kernel
def t18425 : CertTree := (.branch false t36290 [(1,t36291),(4,t36292),(6,t36293),(7,t36294),(8,t36295)])
theorem t18425_ok : checkTreeNode 12 85 8 [1,0,7,4,0,6,0,0,0,3,2] [] [] t18425 = true := by
  dsimp only [t18425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36290_ok,t36291_ok,t36292_ok,t36293_ok,t36294_ok,t36295_ok]
  decide +kernel
end Pure12L85
