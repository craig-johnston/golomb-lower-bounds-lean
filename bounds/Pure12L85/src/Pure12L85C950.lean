import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209075 : CertTree := (.conflictDup 1 4 7 10)
theorem t209075_ok : checkTreeNode 12 85 16 [1,3,9,14,11,8,10,6,15,5,2] [] [] t209075 = true := by
  decide +kernel
def t209074 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209074_ok : checkTreeNode 12 85 16 [1,3,9,14,11,8,10,6,0,5,2] [15] [] t209074 = true := by
  decide +kernel
def t209073 : CertTree := (.conflictDup 1 4 7 10)
theorem t209073_ok : checkTreeNode 12 85 16 [1,3,9,14,10,8,11,6,15,5,2] [] [] t209073 = true := by
  decide +kernel
def t209072 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209072_ok : checkTreeNode 12 85 16 [1,3,9,14,10,8,11,6,0,5,2] [15] [] t209072 = true := by
  decide +kernel
def t204678 : CertTree := (.conflictDup 4 6 8 10)
theorem t204678_ok : checkTreeNode 12 85 15 [1,3,9,0,11,8,10,6,14,5,2] [] [] t204678 = true := by
  decide +kernel
def t204677 : CertTree := (.branch false t209074 [(8,t209075)])
theorem t204677_ok : checkTreeNode 12 85 15 [1,3,9,14,11,8,10,6,0,5,2] [] [] t204677 = true := by
  dsimp only [t204677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209074_ok,t209075_ok]
  decide +kernel
def t204676 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204676_ok : checkTreeNode 12 85 15 [1,3,9,0,11,8,10,6,0,5,2] [14] [] t204676 = true := by
  decide +kernel
def t204675 : CertTree := (.conflictDup 5 7 8 10)
theorem t204675_ok : checkTreeNode 12 85 15 [1,3,9,0,10,8,11,6,14,5,2] [] [] t204675 = true := by
  decide +kernel
def t204674 : CertTree := (.branch false t209072 [(8,t209073)])
theorem t204674_ok : checkTreeNode 12 85 15 [1,3,9,14,10,8,11,6,0,5,2] [] [] t204674 = true := by
  dsimp only [t204674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209072_ok,t209073_ok]
  decide +kernel
def t204673 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204673_ok : checkTreeNode 12 85 15 [1,3,9,0,10,8,11,6,0,5,2] [14] [] t204673 = true := by
  decide +kernel
def t204672 : CertTree := (.conflictDup 3 5 8 11)
theorem t204672_ok : checkTreeNode 12 85 15 [1,3,9,11,10,8,0,6,14,5,2] [] [] t204672 = true := by
  decide +kernel
def t204671 : CertTree := (.conflictDup 2 4 6 8)
theorem t204671_ok : checkTreeNode 12 85 15 [1,3,9,11,10,8,14,6,0,5,2] [] [] t204671 = true := by
  decide +kernel
def t204670 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204670_ok : checkTreeNode 12 85 15 [1,3,9,11,10,8,0,6,0,5,2] [14] [] t204670 = true := by
  decide +kernel
def t193586 : CertTree := (.conflictDup 4 6 8 11)
theorem t193586_ok : checkTreeNode 12 85 14 [1,3,12,10,11,9,8,6,13,5,2] [] [] t193586 = true := by
  decide +kernel
def t193585 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t193585_ok : checkTreeNode 12 85 14 [1,3,12,10,11,9,8,6,0,5,2] [13] [] t193585 = true := by
  decide +kernel
def t193584 : CertTree := (.conflictDup 1 3 8 10)
theorem t193584_ok : checkTreeNode 12 85 14 [1,3,13,10,9,12,8,6,11,5,2] [] [] t193584 = true := by
  decide +kernel
def t193583 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193583_ok : checkTreeNode 12 85 14 [1,3,0,10,9,12,8,6,11,5,2] [13] [] t193583 = true := by
  decide +kernel
def t193582 : CertTree := (.conflictDup 5 7 8 11)
theorem t193582_ok : checkTreeNode 12 85 14 [1,3,11,10,9,8,12,6,13,5,2] [] [] t193582 = true := by
  decide +kernel
def t193581 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t193581_ok : checkTreeNode 12 85 14 [1,3,11,10,9,8,12,6,0,5,2] [13] [] t193581 = true := by
  decide +kernel
def t193580 : CertTree := (.branch false t204676 [(3,t204677),(8,t204678)])
theorem t193580_ok : checkTreeNode 12 85 14 [1,3,9,0,11,8,10,6,0,5,2] [] [] t193580 = true := by
  dsimp only [t193580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204676_ok,t204677_ok,t204678_ok]
  decide +kernel
def t193579 : CertTree := (.branch false t204673 [(3,t204674),(8,t204675)])
theorem t193579_ok : checkTreeNode 12 85 14 [1,3,9,0,10,8,11,6,0,5,2] [] [] t193579 = true := by
  dsimp only [t193579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204673_ok,t204674_ok,t204675_ok]
  decide +kernel
def t193578 : CertTree := (.branch false t204670 [(6,t204671),(8,t204672)])
theorem t193578_ok : checkTreeNode 12 85 14 [1,3,9,11,10,8,0,6,0,5,2] [] [] t193578 = true := by
  dsimp only [t193578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204670_ok,t204671_ok,t204672_ok]
  decide +kernel
def t171407 : CertTree := (.conflictDup 4 6 8 11)
theorem t171407_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,8,6,12,5,2] [] [] t171407 = true := by
  decide +kernel
def t171406 : CertTree := (.conflictDup 2 4 5 8)
theorem t171406_ok : checkTreeNode 12 85 13 [1,3,12,11,10,9,8,6,0,5,2] [] [] t171406 = true := by
  decide +kernel
def t171405 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171405_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,8,6,0,5,2] [12] [] t171405 = true := by
  decide +kernel
def t171404 : CertTree := (.conflictDup 5 7 8 10)
theorem t171404_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,8,6,12,5,2] [] [] t171404 = true := by
  decide +kernel
def t171403 : CertTree := (.branch false t193585 [(8,t193586)])
theorem t171403_ok : checkTreeNode 12 85 13 [1,3,12,10,11,9,8,6,0,5,2] [] [] t171403 = true := by
  dsimp only [t171403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193585_ok,t193586_ok]
  decide +kernel
def t171402 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171402_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,8,6,0,5,2] [12] [] t171402 = true := by
  decide +kernel
def t171401 : CertTree := (.conflictDup 3 5 7 10)
theorem t171401_ok : checkTreeNode 12 85 13 [1,3,0,12,9,11,8,6,10,5,2] [] [] t171401 = true := by
  decide +kernel
def t171400 : CertTree := (.conflictDup 1 3 8 10)
theorem t171400_ok : checkTreeNode 12 85 13 [1,3,12,0,9,11,8,6,10,5,2] [] [] t171400 = true := by
  decide +kernel
def t171399 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171399_ok : checkTreeNode 12 85 13 [1,3,0,0,9,11,8,6,10,5,2] [12] [] t171399 = true := by
  decide +kernel
def t171398 : CertTree := (.conflictDup 4 6 7 10)
theorem t171398_ok : checkTreeNode 12 85 13 [1,3,0,11,9,12,8,6,10,5,2] [] [] t171398 = true := by
  decide +kernel
def t171397 : CertTree := (.conflictDup 1 3 8 10)
theorem t171397_ok : checkTreeNode 12 85 13 [1,3,12,11,9,0,8,6,10,5,2] [] [] t171397 = true := by
  decide +kernel
def t171396 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171396_ok : checkTreeNode 12 85 13 [1,3,0,11,9,0,8,6,10,5,2] [12] [] t171396 = true := by
  decide +kernel
def t171395 : CertTree := (.conflictDup 4 6 8 11)
theorem t171395_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,8,6,12,5,2] [] [] t171395 = true := by
  decide +kernel
def t171394 : CertTree := (.conflictDup 0 4 4 7)
theorem t171394_ok : checkTreeNode 12 85 13 [1,3,12,11,9,10,8,6,0,5,2] [] [] t171394 = true := by
  decide +kernel
def t171393 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171393_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,8,6,0,5,2] [12] [] t171393 = true := by
  decide +kernel
def t171392 : CertTree := (.branch false t193583 [(2,t193584)])
theorem t171392_ok : checkTreeNode 12 85 13 [1,3,0,10,9,12,8,6,11,5,2] [] [] t171392 = true := by
  dsimp only [t171392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193583_ok,t193584_ok]
  decide +kernel
def t171391 : CertTree := (.conflictDup 0 3 8 10)
theorem t171391_ok : checkTreeNode 12 85 13 [1,3,12,10,9,0,8,6,11,5,2] [] [] t171391 = true := by
  decide +kernel
def t171390 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171390_ok : checkTreeNode 12 85 13 [1,3,0,10,9,0,8,6,11,5,2] [12] [] t171390 = true := by
  decide +kernel
def t171389 : CertTree := (.conflictDup 4 6 7 11)
theorem t171389_ok : checkTreeNode 12 85 13 [1,3,0,9,12,11,8,6,10,5,2] [] [] t171389 = true := by
  decide +kernel
def t171388 : CertTree := (.conflictDup 1 3 8 10)
theorem t171388_ok : checkTreeNode 12 85 13 [1,3,12,9,0,11,8,6,10,5,2] [] [] t171388 = true := by
  decide +kernel
def t171387 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171387_ok : checkTreeNode 12 85 13 [1,3,0,9,0,11,8,6,10,5,2] [12] [] t171387 = true := by
  decide +kernel
def t171386 : CertTree := (.conflictDup 4 6 7 11)
theorem t171386_ok : checkTreeNode 12 85 13 [1,3,0,9,11,12,8,6,10,5,2] [] [] t171386 = true := by
  decide +kernel
def t171385 : CertTree := (.conflictDup 1 3 8 10)
theorem t171385_ok : checkTreeNode 12 85 13 [1,3,12,9,11,0,8,6,10,5,2] [] [] t171385 = true := by
  decide +kernel
def t171384 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171384_ok : checkTreeNode 12 85 13 [1,3,0,9,11,0,8,6,10,5,2] [12] [] t171384 = true := by
  decide +kernel
def t171383 : CertTree := (.conflictDup 5 7 7 9)
theorem t171383_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,8,6,12,5,2] [] [] t171383 = true := by
  decide +kernel
def t171382 : CertTree := (.conflictDup 1 4 5 8)
theorem t171382_ok : checkTreeNode 12 85 13 [1,3,12,9,11,10,8,6,0,5,2] [] [] t171382 = true := by
  decide +kernel
def t171381 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171381_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,8,6,0,5,2] [12] [] t171381 = true := by
  decide +kernel
def t171380 : CertTree := (.conflictDup 4 6 7 10)
theorem t171380_ok : checkTreeNode 12 85 13 [1,3,0,9,10,12,8,6,11,5,2] [] [] t171380 = true := by
  decide +kernel
def t171379 : CertTree := (.conflictDup 0 3 8 10)
theorem t171379_ok : checkTreeNode 12 85 13 [1,3,12,9,10,0,8,6,11,5,2] [] [] t171379 = true := by
  decide +kernel
def t171378 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171378_ok : checkTreeNode 12 85 13 [1,3,0,9,10,0,8,6,11,5,2] [12] [] t171378 = true := by
  decide +kernel
def t171377 : CertTree := (.conflictDup 5 7 7 10)
theorem t171377_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,12,6,9,5,2] [] [] t171377 = true := by
  decide +kernel
def t171376 : CertTree := (.conflictDup 0 3 8 11)
theorem t171376_ok : checkTreeNode 12 85 13 [1,3,12,11,10,8,0,6,9,5,2] [] [] t171376 = true := by
  decide +kernel
def t171375 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171375_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,0,6,9,5,2] [12] [] t171375 = true := by
  decide +kernel
def t171374 : CertTree := (.conflictDup 3 5 7 11)
theorem t171374_ok : checkTreeNode 12 85 13 [1,3,0,10,12,8,11,6,9,5,2] [] [] t171374 = true := by
  decide +kernel
def t171373 : CertTree := (.conflictDup 0 3 8 11)
theorem t171373_ok : checkTreeNode 12 85 13 [1,3,12,10,0,8,11,6,9,5,2] [] [] t171373 = true := by
  decide +kernel
def t171372 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171372_ok : checkTreeNode 12 85 13 [1,3,0,10,0,8,11,6,9,5,2] [12] [] t171372 = true := by
  decide +kernel
def t171371 : CertTree := (.conflictDup 5 7 7 10)
theorem t171371_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,12,6,9,5,2] [] [] t171371 = true := by
  decide +kernel
def t171370 : CertTree := (.conflictDup 0 3 8 11)
theorem t171370_ok : checkTreeNode 12 85 13 [1,3,12,10,11,8,0,6,9,5,2] [] [] t171370 = true := by
  decide +kernel
def t171369 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171369_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,0,6,9,5,2] [12] [] t171369 = true := by
  decide +kernel
def t171368 : CertTree := (.conflictDup 5 7 8 10)
theorem t171368_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,9,6,12,5,2] [] [] t171368 = true := by
  decide +kernel
def t171367 : CertTree := (.conflictDup 1 3 6 8)
theorem t171367_ok : checkTreeNode 12 85 13 [1,3,12,11,10,8,9,6,0,5,2] [] [] t171367 = true := by
  decide +kernel
def t171366 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171366_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,9,6,0,5,2] [12] [] t171366 = true := by
  decide +kernel
def t171365 : CertTree := (.conflictDup 4 6 8 11)
theorem t171365_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,9,6,12,5,2] [] [] t171365 = true := by
  decide +kernel
def t171364 : CertTree := (.conflictDup 1 3 6 8)
theorem t171364_ok : checkTreeNode 12 85 13 [1,3,12,10,11,8,9,6,0,5,2] [] [] t171364 = true := by
  decide +kernel
def t171363 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171363_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,9,6,0,5,2] [12] [] t171363 = true := by
  decide +kernel
def t171362 : CertTree := (.conflictDup 4 6 8 11)
theorem t171362_ok : checkTreeNode 12 85 13 [1,3,10,0,11,8,9,6,12,5,2] [] [] t171362 = true := by
  decide +kernel
def t171361 : CertTree := (.conflictDup 3 5 5 8)
theorem t171361_ok : checkTreeNode 12 85 13 [1,3,10,12,11,8,9,6,0,5,2] [] [] t171361 = true := by
  decide +kernel
def t171360 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t171360_ok : checkTreeNode 12 85 13 [1,3,10,0,11,8,9,6,0,5,2] [12] [] t171360 = true := by
  decide +kernel
def t171359 : CertTree := (.conflictDup 5 7 8 10)
theorem t171359_ok : checkTreeNode 12 85 13 [1,3,10,11,0,8,9,6,12,5,2] [] [] t171359 = true := by
  decide +kernel
def t171358 : CertTree := (.conflictDup 3 5 5 8)
theorem t171358_ok : checkTreeNode 12 85 13 [1,3,10,11,12,8,9,6,0,5,2] [] [] t171358 = true := by
  decide +kernel
def t171357 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t171357_ok : checkTreeNode 12 85 13 [1,3,10,11,0,8,9,6,0,5,2] [12] [] t171357 = true := by
  decide +kernel
def t171356 : CertTree := (.conflictDup 4 6 8 10)
theorem t171356_ok : checkTreeNode 12 85 13 [1,3,0,11,9,8,10,6,12,5,2] [] [] t171356 = true := by
  decide +kernel
def t171355 : CertTree := (.conflictDup 0 3 6 8)
theorem t171355_ok : checkTreeNode 12 85 13 [1,3,12,11,9,8,10,6,0,5,2] [] [] t171355 = true := by
  decide +kernel
def t171354 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171354_ok : checkTreeNode 12 85 13 [1,3,0,11,9,8,10,6,0,5,2] [12] [] t171354 = true := by
  decide +kernel
def t171353 : CertTree := (.conflictDup 4 6 8 10)
theorem t171353_ok : checkTreeNode 12 85 13 [1,3,11,0,9,8,10,6,12,5,2] [] [] t171353 = true := by
  decide +kernel
def t171352 : CertTree := (.conflictDup 0 4 4 7)
theorem t171352_ok : checkTreeNode 12 85 13 [1,3,11,12,9,8,10,6,0,5,2] [] [] t171352 = true := by
  decide +kernel
def t171351 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t171351_ok : checkTreeNode 12 85 13 [1,3,11,0,9,8,10,6,0,5,2] [12] [] t171351 = true := by
  decide +kernel
def t171350 : CertTree := (.conflictDup 3 5 8 11)
theorem t171350_ok : checkTreeNode 12 85 13 [1,3,11,10,9,8,0,6,12,5,2] [] [] t171350 = true := by
  decide +kernel
def t171349 : CertTree := (.branch false t193581 [(8,t193582)])
theorem t171349_ok : checkTreeNode 12 85 13 [1,3,11,10,9,8,12,6,0,5,2] [] [] t171349 = true := by
  dsimp only [t171349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193581_ok,t193582_ok]
  decide +kernel
def t171348 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171348_ok : checkTreeNode 12 85 13 [1,3,11,10,9,8,0,6,0,5,2] [12] [] t171348 = true := by
  decide +kernel
def t171347 : CertTree := (.conflictDup 4 6 8 10)
theorem t171347_ok : checkTreeNode 12 85 13 [1,3,10,11,9,8,0,6,12,5,2] [] [] t171347 = true := by
  decide +kernel
def t171346 : CertTree := (.conflictDup 3 5 5 7)
theorem t171346_ok : checkTreeNode 12 85 13 [1,3,10,11,9,8,12,6,0,5,2] [] [] t171346 = true := by
  decide +kernel
def t171345 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171345_ok : checkTreeNode 12 85 13 [1,3,10,11,9,8,0,6,0,5,2] [12] [] t171345 = true := by
  decide +kernel
def t171344 : CertTree := (.conflictDup 3 6 6 9)
theorem t171344_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,12,6,10,5,2] [] [] t171344 = true := by
  decide +kernel
def t171343 : CertTree := (.conflictDup 1 3 8 10)
theorem t171343_ok : checkTreeNode 12 85 13 [1,3,12,9,11,8,0,6,10,5,2] [] [] t171343 = true := by
  decide +kernel
def t171342 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171342_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,0,6,10,5,2] [12] [] t171342 = true := by
  decide +kernel
def t171341 : CertTree := (.conflictDup 4 6 8 11)
theorem t171341_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,10,6,12,5,2] [] [] t171341 = true := by
  decide +kernel
def t171340 : CertTree := (.conflictDup 0 3 6 8)
theorem t171340_ok : checkTreeNode 12 85 13 [1,3,12,9,11,8,10,6,0,5,2] [] [] t171340 = true := by
  decide +kernel
def t171339 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171339_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,10,6,0,5,2] [12] [] t171339 = true := by
  decide +kernel
def t171338 : CertTree := (.conflictDup 3 5 8 11)
theorem t171338_ok : checkTreeNode 12 85 13 [1,3,11,9,10,8,0,6,12,5,2] [] [] t171338 = true := by
  decide +kernel
def t171337 : CertTree := (.conflictDup 4 6 6 8)
theorem t171337_ok : checkTreeNode 12 85 13 [1,3,11,9,10,8,12,6,0,5,2] [] [] t171337 = true := by
  decide +kernel
def t171336 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171336_ok : checkTreeNode 12 85 13 [1,3,11,9,10,8,0,6,0,5,2] [12] [] t171336 = true := by
  decide +kernel
def t171335 : CertTree := (.advance 0 3 t193580)
theorem t171335_ok : checkTreeNode 12 85 13 [1,3,9,0,11,8,10,6,0,5,2] [] [] t171335 = true := by
  dsimp only [t171335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193580_ok]
  decide +kernel
def t171334 : CertTree := (.advance 0 3 t193579)
theorem t171334_ok : checkTreeNode 12 85 13 [1,3,9,0,10,8,11,6,0,5,2] [] [] t171334 = true := by
  dsimp only [t171334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193579_ok]
  decide +kernel
def t171333 : CertTree := (.advance 0 3 t193578)
theorem t171333_ok : checkTreeNode 12 85 13 [1,3,9,11,10,8,0,6,0,5,2] [] [] t171333 = true := by
  dsimp only [t171333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193578_ok]
  decide +kernel
def t136544 : CertTree := (.conflictDup 5 7 7 9)
theorem t136544_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,8,6,11,5,2] [] [] t136544 = true := by
  decide +kernel
def t136543 : CertTree := (.branch false t171405 [(2,t171406),(8,t171407)])
theorem t136543_ok : checkTreeNode 12 85 12 [1,3,0,11,10,9,8,6,0,5,2] [] [] t136543 = true := by
  dsimp only [t136543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171405_ok,t171406_ok,t171407_ok]
  decide +kernel
def t136542 : CertTree := (.conflictDup 1 3 6 8)
theorem t136542_ok : checkTreeNode 12 85 12 [1,3,11,0,10,9,8,6,0,5,2] [] [] t136542 = true := by
  decide +kernel
def t136541 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136541_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,8,6,0,5,2] [11] [] t136541 = true := by
  decide +kernel
def t136540 : CertTree := (.conflictDup 5 7 7 9)
theorem t136540_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,8,6,11,5,2] [] [] t136540 = true := by
  decide +kernel
def t136539 : CertTree := (.branch false t171402 [(2,t171403),(8,t171404)])
theorem t136539_ok : checkTreeNode 12 85 12 [1,3,0,10,11,9,8,6,0,5,2] [] [] t136539 = true := by
  dsimp only [t136539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171402_ok,t171403_ok,t171404_ok]
  decide +kernel
def t136538 : CertTree := (.conflictDup 1 3 6 8)
theorem t136538_ok : checkTreeNode 12 85 12 [1,3,11,10,0,9,8,6,0,5,2] [] [] t136538 = true := by
  decide +kernel
def t136537 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136537_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,8,6,0,5,2] [11] [] t136537 = true := by
  decide +kernel
def t136536 : CertTree := (.branch false t171399 [(2,t171400),(3,t171401)])
theorem t136536_ok : checkTreeNode 12 85 12 [1,3,0,0,9,11,8,6,10,5,2] [] [] t136536 = true := by
  dsimp only [t136536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171399_ok,t171400_ok,t171401_ok]
  decide +kernel
def t136535 : CertTree := (.branch false t171396 [(2,t171397),(5,t171398)])
theorem t136535_ok : checkTreeNode 12 85 12 [1,3,0,11,9,0,8,6,10,5,2] [] [] t136535 = true := by
  dsimp only [t136535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171396_ok,t171397_ok,t171398_ok]
  decide +kernel
def t136534 : CertTree := (.conflictDup 0 3 8 10)
theorem t136534_ok : checkTreeNode 12 85 12 [1,3,11,0,9,0,8,6,10,5,2] [] [] t136534 = true := by
  decide +kernel
def t136533 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136533_ok : checkTreeNode 12 85 12 [1,3,0,0,9,0,8,6,10,5,2] [11] [] t136533 = true := by
  decide +kernel
def t136532 : CertTree := (.conflictDup 5 7 8 11)
theorem t136532_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,8,6,11,5,2] [] [] t136532 = true := by
  decide +kernel
def t136531 : CertTree := (.branch false t171393 [(2,t171394),(8,t171395)])
theorem t136531_ok : checkTreeNode 12 85 12 [1,3,0,11,9,10,8,6,0,5,2] [] [] t136531 = true := by
  dsimp only [t136531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171393_ok,t171394_ok,t171395_ok]
  decide +kernel
def t136530 : CertTree := (.conflictDup 1 3 6 8)
theorem t136530_ok : checkTreeNode 12 85 12 [1,3,11,0,9,10,8,6,0,5,2] [] [] t136530 = true := by
  decide +kernel
def t136529 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136529_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,8,6,0,5,2] [11] [] t136529 = true := by
  decide +kernel
def t136528 : CertTree := (.branch false t171390 [(2,t171391),(5,t171392)])
theorem t136528_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,8,6,11,5,2] [] [] t136528 = true := by
  dsimp only [t136528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171390_ok,t171391_ok,t171392_ok]
  decide +kernel
def t136527 : CertTree := (.conflictDup 3 5 5 7)
theorem t136527_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,8,6,0,5,2] [] [] t136527 = true := by
  decide +kernel
def t136526 : CertTree := (.conflictDup 1 3 6 8)
theorem t136526_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,8,6,0,5,2] [] [] t136526 = true := by
  decide +kernel
def t136525 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136525_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,8,6,0,5,2] [11] [] t136525 = true := by
  decide +kernel
def t136524 : CertTree := (.branch false t171387 [(2,t171388),(4,t171389)])
theorem t136524_ok : checkTreeNode 12 85 12 [1,3,0,9,0,11,8,6,10,5,2] [] [] t136524 = true := by
  dsimp only [t136524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171387_ok,t171388_ok,t171389_ok]
  decide +kernel
def t136523 : CertTree := (.branch false t171384 [(2,t171385),(5,t171386)])
theorem t136523_ok : checkTreeNode 12 85 12 [1,3,0,9,11,0,8,6,10,5,2] [] [] t136523 = true := by
  dsimp only [t136523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171384_ok,t171385_ok,t171386_ok]
  decide +kernel
def t136522 : CertTree := (.conflictDup 0 3 8 10)
theorem t136522_ok : checkTreeNode 12 85 12 [1,3,11,9,0,0,8,6,10,5,2] [] [] t136522 = true := by
  decide +kernel
def t136521 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t136521_ok : checkTreeNode 12 85 12 [1,3,0,9,0,0,8,6,10,5,2] [11] [] t136521 = true := by
  decide +kernel
def t136520 : CertTree := (.conflictDup 5 7 8 11)
theorem t136520_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,8,6,11,5,2] [] [] t136520 = true := by
  decide +kernel
def t136519 : CertTree := (.branch false t171381 [(2,t171382),(8,t171383)])
theorem t136519_ok : checkTreeNode 12 85 12 [1,3,0,9,11,10,8,6,0,5,2] [] [] t136519 = true := by
  dsimp only [t136519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171381_ok,t171382_ok,t171383_ok]
  decide +kernel
def t136518 : CertTree := (.conflictDup 1 3 6 8)
theorem t136518_ok : checkTreeNode 12 85 12 [1,3,11,9,0,10,8,6,0,5,2] [] [] t136518 = true := by
  decide +kernel
def t136517 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136517_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,8,6,0,5,2] [11] [] t136517 = true := by
  decide +kernel
def t136516 : CertTree := (.branch false t171378 [(2,t171379),(5,t171380)])
theorem t136516_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,8,6,11,5,2] [] [] t136516 = true := by
  dsimp only [t136516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171378_ok,t171379_ok,t171380_ok]
  decide +kernel
def t136515 : CertTree := (.conflictDup 3 5 5 7)
theorem t136515_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,8,6,0,5,2] [] [] t136515 = true := by
  decide +kernel
def t136514 : CertTree := (.conflictDup 1 3 6 8)
theorem t136514_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,8,6,0,5,2] [] [] t136514 = true := by
  decide +kernel
def t136513 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t136513_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,8,6,0,5,2] [11] [] t136513 = true := by
  decide +kernel
def t136512 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t136512_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,11,6,9,5,2] [] [] t136512 = true := by
  decide +kernel
def t136511 : CertTree := (.branch false t171375 [(2,t171376),(6,t171377)])
theorem t136511_ok : checkTreeNode 12 85 12 [1,3,0,11,10,8,0,6,9,5,2] [] [] t136511 = true := by
  dsimp only [t136511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171375_ok,t171376_ok,t171377_ok]
  decide +kernel
def t136510 : CertTree := (.conflictDup 1 3 8 10)
theorem t136510_ok : checkTreeNode 12 85 12 [1,3,11,0,10,8,0,6,9,5,2] [] [] t136510 = true := by
  decide +kernel
def t136509 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136509_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,0,6,9,5,2] [11] [] t136509 = true := by
  decide +kernel
def t136508 : CertTree := (.branch false t171372 [(2,t171373),(4,t171374)])
theorem t136508_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,11,6,9,5,2] [] [] t136508 = true := by
  dsimp only [t136508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171372_ok,t171373_ok,t171374_ok]
  decide +kernel
def t136507 : CertTree := (.branch false t171369 [(2,t171370),(6,t171371)])
theorem t136507_ok : checkTreeNode 12 85 12 [1,3,0,10,11,8,0,6,9,5,2] [] [] t136507 = true := by
  dsimp only [t136507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171369_ok,t171370_ok,t171371_ok]
  decide +kernel
def t136506 : CertTree := (.conflictDup 1 3 8 10)
theorem t136506_ok : checkTreeNode 12 85 12 [1,3,11,10,0,8,0,6,9,5,2] [] [] t136506 = true := by
  decide +kernel
def t136505 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136505_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,0,6,9,5,2] [11] [] t136505 = true := by
  decide +kernel
def t136504 : CertTree := (.conflictDup 4 6 8 11)
theorem t136504_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,9,6,11,5,2] [] [] t136504 = true := by
  decide +kernel
def t136503 : CertTree := (.branch false t171366 [(2,t171367),(8,t171368)])
theorem t136503_ok : checkTreeNode 12 85 12 [1,3,0,11,10,8,9,6,0,5,2] [] [] t136503 = true := by
  dsimp only [t136503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171366_ok,t171367_ok,t171368_ok]
  decide +kernel
def t136502 : CertTree := (.conflictDup 0 3 6 8)
theorem t136502_ok : checkTreeNode 12 85 12 [1,3,11,0,10,8,9,6,0,5,2] [] [] t136502 = true := by
  decide +kernel
def t136501 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136501_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,9,6,0,5,2] [11] [] t136501 = true := by
  decide +kernel
def t136500 : CertTree := (.conflictDup 5 7 7 9)
theorem t136500_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,9,6,11,5,2] [] [] t136500 = true := by
  decide +kernel
def t136499 : CertTree := (.branch false t171363 [(2,t171364),(8,t171365)])
theorem t136499_ok : checkTreeNode 12 85 12 [1,3,0,10,11,8,9,6,0,5,2] [] [] t136499 = true := by
  dsimp only [t136499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171363_ok,t171364_ok,t171365_ok]
  decide +kernel
def t136498 : CertTree := (.conflictDup 0 3 6 8)
theorem t136498_ok : checkTreeNode 12 85 12 [1,3,11,10,0,8,9,6,0,5,2] [] [] t136498 = true := by
  decide +kernel
def t136497 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136497_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,9,6,0,5,2] [11] [] t136497 = true := by
  decide +kernel
def t136496 : CertTree := (.conflictDup 5 7 7 9)
theorem t136496_ok : checkTreeNode 12 85 12 [1,3,10,0,0,8,9,6,11,5,2] [] [] t136496 = true := by
  decide +kernel
def t136495 : CertTree := (.branch false t171360 [(3,t171361),(8,t171362)])
theorem t136495_ok : checkTreeNode 12 85 12 [1,3,10,0,11,8,9,6,0,5,2] [] [] t136495 = true := by
  dsimp only [t136495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171360_ok,t171361_ok,t171362_ok]
  decide +kernel
def t136494 : CertTree := (.branch false t171357 [(4,t171358),(8,t171359)])
theorem t136494_ok : checkTreeNode 12 85 12 [1,3,10,11,0,8,9,6,0,5,2] [] [] t136494 = true := by
  dsimp only [t136494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171357_ok,t171358_ok,t171359_ok]
  decide +kernel
def t136493 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t136493_ok : checkTreeNode 12 85 12 [1,3,10,0,0,8,9,6,0,5,2] [11] [] t136493 = true := by
  decide +kernel
def t136492 : CertTree := (.conflictDup 5 7 8 11)
theorem t136492_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,10,6,11,5,2] [] [] t136492 = true := by
  decide +kernel
def t136491 : CertTree := (.branch false t171354 [(2,t171355),(8,t171356)])
theorem t136491_ok : checkTreeNode 12 85 12 [1,3,0,11,9,8,10,6,0,5,2] [] [] t136491 = true := by
  dsimp only [t136491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171354_ok,t171355_ok,t171356_ok]
  decide +kernel
def t136490 : CertTree := (.branch false t171351 [(3,t171352),(8,t171353)])
theorem t136490_ok : checkTreeNode 12 85 12 [1,3,11,0,9,8,10,6,0,5,2] [] [] t136490 = true := by
  dsimp only [t136490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171351_ok,t171352_ok,t171353_ok]
  decide +kernel
def t136489 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136489_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,10,6,0,5,2] [11] [] t136489 = true := by
  decide +kernel
def t136488 : CertTree := (.conflictDup 4 6 7 9)
theorem t136488_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,0,6,11,5,2] [] [] t136488 = true := by
  decide +kernel
def t136487 : CertTree := (.conflictDup 4 6 6 8)
theorem t136487_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,11,6,0,5,2] [] [] t136487 = true := by
  decide +kernel
def t136486 : CertTree := (.branch false t171348 [(6,t171349),(8,t171350)])
theorem t136486_ok : checkTreeNode 12 85 12 [1,3,11,10,9,8,0,6,0,5,2] [] [] t136486 = true := by
  dsimp only [t136486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171348_ok,t171349_ok,t171350_ok]
  decide +kernel
def t136485 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136485_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,0,6,0,5,2] [11] [] t136485 = true := by
  decide +kernel
def t136484 : CertTree := (.conflictDup 4 6 7 9)
theorem t136484_ok : checkTreeNode 12 85 12 [1,3,10,0,9,8,0,6,11,5,2] [] [] t136484 = true := by
  decide +kernel
def t136483 : CertTree := (.conflictDup 4 6 6 8)
theorem t136483_ok : checkTreeNode 12 85 12 [1,3,10,0,9,8,11,6,0,5,2] [] [] t136483 = true := by
  decide +kernel
def t136482 : CertTree := (.branch false t171345 [(6,t171346),(8,t171347)])
theorem t136482_ok : checkTreeNode 12 85 12 [1,3,10,11,9,8,0,6,0,5,2] [] [] t136482 = true := by
  dsimp only [t136482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171345_ok,t171346_ok,t171347_ok]
  decide +kernel
def t136481 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136481_ok : checkTreeNode 12 85 12 [1,3,10,0,9,8,0,6,0,5,2] [11] [] t136481 = true := by
  decide +kernel
def t136480 : CertTree := (.conflictDup 6 8 8 11)
theorem t136480_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,11,6,10,5,2] [] [] t136480 = true := by
  decide +kernel
def t136479 : CertTree := (.branch false t171342 [(2,t171343),(6,t171344)])
theorem t136479_ok : checkTreeNode 12 85 12 [1,3,0,9,11,8,0,6,10,5,2] [] [] t136479 = true := by
  dsimp only [t136479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171342_ok,t171343_ok,t171344_ok]
  decide +kernel
def t136478 : CertTree := (.conflictDup 0 3 8 10)
theorem t136478_ok : checkTreeNode 12 85 12 [1,3,11,9,0,8,0,6,10,5,2] [] [] t136478 = true := by
  decide +kernel
def t136477 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136477_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,0,6,10,5,2] [11] [] t136477 = true := by
  decide +kernel
def t136476 : CertTree := (.conflictDup 5 7 8 11)
theorem t136476_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,10,6,11,5,2] [] [] t136476 = true := by
  decide +kernel
def t136475 : CertTree := (.branch false t171339 [(2,t171340),(8,t171341)])
theorem t136475_ok : checkTreeNode 12 85 12 [1,3,0,9,11,8,10,6,0,5,2] [] [] t136475 = true := by
  dsimp only [t136475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171339_ok,t171340_ok,t171341_ok]
  decide +kernel
def t136474 : CertTree := (.conflictDup 0 4 5 8)
theorem t136474_ok : checkTreeNode 12 85 12 [1,3,11,9,0,8,10,6,0,5,2] [] [] t136474 = true := by
  decide +kernel
def t136473 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136473_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,10,6,0,5,2] [11] [] t136473 = true := by
  decide +kernel
def t136472 : CertTree := (.conflictDup 4 6 8 11)
theorem t136472_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,0,6,11,5,2] [] [] t136472 = true := by
  decide +kernel
def t136471 : CertTree := (.conflictDup 3 5 5 7)
theorem t136471_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,11,6,0,5,2] [] [] t136471 = true := by
  decide +kernel
def t136470 : CertTree := (.branch false t171336 [(6,t171337),(8,t171338)])
theorem t136470_ok : checkTreeNode 12 85 12 [1,3,11,9,10,8,0,6,0,5,2] [] [] t136470 = true := by
  dsimp only [t136470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171336_ok,t171337_ok,t171338_ok]
  decide +kernel
def t136469 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136469_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,0,6,0,5,2] [11] [] t136469 = true := by
  decide +kernel
def t136468 : CertTree := (.conflictDup 1 4 7 10)
theorem t136468_ok : checkTreeNode 12 85 12 [1,3,10,9,0,8,0,6,11,5,2] [] [] t136468 = true := by
  decide +kernel
def t136467 : CertTree := (.conflictDup 2 4 5 7)
theorem t136467_ok : checkTreeNode 12 85 12 [1,3,10,9,0,8,11,6,0,5,2] [] [] t136467 = true := by
  decide +kernel
def t136466 : CertTree := (.conflictDup 2 4 4 6)
theorem t136466_ok : checkTreeNode 12 85 12 [1,3,10,9,11,8,0,6,0,5,2] [] [] t136466 = true := by
  decide +kernel
def t136465 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t136465_ok : checkTreeNode 12 85 12 [1,3,10,9,0,8,0,6,0,5,2] [11] [] t136465 = true := by
  decide +kernel
def t136464 : CertTree := (.conflictDup 5 7 8 11)
theorem t136464_ok : checkTreeNode 12 85 12 [1,3,9,0,0,8,10,6,11,5,2] [] [] t136464 = true := by
  decide +kernel
def t136463 : CertTree := (.advance 1 3 t171335)
theorem t136463_ok : checkTreeNode 12 85 12 [1,3,9,0,11,8,10,6,0,5,2] [] [] t136463 = true := by
  dsimp only [t136463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171335_ok]
  decide +kernel
def t136462 : CertTree := (.conflictDup 0 4 5 8)
theorem t136462_ok : checkTreeNode 12 85 12 [1,3,9,11,0,8,10,6,0,5,2] [] [] t136462 = true := by
  decide +kernel
def t136461 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t136461_ok : checkTreeNode 12 85 12 [1,3,9,0,0,8,10,6,0,5,2] [11] [] t136461 = true := by
  decide +kernel
def t136460 : CertTree := (.conflictDup 4 6 8 11)
theorem t136460_ok : checkTreeNode 12 85 12 [1,3,9,0,10,8,0,6,11,5,2] [] [] t136460 = true := by
  decide +kernel
def t136459 : CertTree := (.advance 1 3 t171334)
theorem t136459_ok : checkTreeNode 12 85 12 [1,3,9,0,10,8,11,6,0,5,2] [] [] t136459 = true := by
  dsimp only [t136459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171334_ok]
  decide +kernel
def t136458 : CertTree := (.advance 1 3 t171333)
theorem t136458_ok : checkTreeNode 12 85 12 [1,3,9,11,10,8,0,6,0,5,2] [] [] t136458 = true := by
  dsimp only [t136458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171333_ok]
  decide +kernel
def t136457 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t136457_ok : checkTreeNode 12 85 12 [1,3,9,0,10,8,0,6,0,5,2] [11] [] t136457 = true := by
  decide +kernel
def t136456 : CertTree := (.conflictDup 1 4 7 10)
theorem t136456_ok : checkTreeNode 12 85 12 [1,3,9,10,0,8,0,6,11,5,2] [] [] t136456 = true := by
  decide +kernel
def t136455 : CertTree := (.conflictDup 2 4 5 7)
theorem t136455_ok : checkTreeNode 12 85 12 [1,3,9,10,0,8,11,6,0,5,2] [] [] t136455 = true := by
  decide +kernel
def t136454 : CertTree := (.conflictDup 2 4 4 6)
theorem t136454_ok : checkTreeNode 12 85 12 [1,3,9,10,11,8,0,6,0,5,2] [] [] t136454 = true := by
  decide +kernel
def t136453 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t136453_ok : checkTreeNode 12 85 12 [1,3,9,10,0,8,0,6,0,5,2] [11] [] t136453 = true := by
  decide +kernel
def t97958 : CertTree := (.conflictDup 5 7 8 11)
theorem t97958_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,8,6,10,5,2] [] [] t97958 = true := by
  decide +kernel
def t97957 : CertTree := (.branch false t136541 [(2,t136542),(3,t136543),(8,t136544)])
theorem t97957_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,8,6,0,5,2] [] [] t97957 = true := by
  dsimp only [t97957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136541_ok,t136542_ok,t136543_ok,t136544_ok]
  decide +kernel
def t97956 : CertTree := (.branch false t136537 [(2,t136538),(4,t136539),(8,t136540)])
theorem t97956_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,8,6,0,5,2] [] [] t97956 = true := by
  dsimp only [t97956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136537_ok,t136538_ok,t136539_ok,t136540_ok]
  decide +kernel
def t97955 : CertTree := (.conflictDup 0 3 6 8)
theorem t97955_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,8,6,0,5,2] [] [] t97955 = true := by
  decide +kernel
def t97954 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t97954_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,8,6,0,5,2] [10] [] t97954 = true := by
  decide +kernel
def t97953 : CertTree := (.branch false t136533 [(2,t136534),(3,t136535),(5,t136536)])
theorem t97953_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,8,6,10,5,2] [] [] t97953 = true := by
  dsimp only [t97953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136533_ok,t136534_ok,t136535_ok,t136536_ok]
  decide +kernel
def t97952 : CertTree := (.branch false t136529 [(2,t136530),(3,t136531),(8,t136532)])
theorem t97952_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,8,6,0,5,2] [] [] t97952 = true := by
  dsimp only [t97952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136529_ok,t136530_ok,t136531_ok,t136532_ok]
  decide +kernel
def t97951 : CertTree := (.branch false t136525 [(2,t136526),(5,t136527),(8,t136528)])
theorem t97951_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,8,6,0,5,2] [] [] t97951 = true := by
  dsimp only [t97951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136525_ok,t136526_ok,t136527_ok,t136528_ok]
  decide +kernel
def t97950 : CertTree := (.conflictDup 0 3 6 8)
theorem t97950_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,8,6,0,5,2] [] [] t97950 = true := by
  decide +kernel
def t97949 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97949_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,8,6,0,5,2] [10] [] t97949 = true := by
  decide +kernel
def t97948 : CertTree := (.branch false t136521 [(2,t136522),(4,t136523),(5,t136524)])
theorem t97948_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,8,6,10,5,2] [] [] t97948 = true := by
  dsimp only [t97948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136521_ok,t136522_ok,t136523_ok,t136524_ok]
  decide +kernel
def t97947 : CertTree := (.branch false t136517 [(2,t136518),(4,t136519),(8,t136520)])
theorem t97947_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,8,6,0,5,2] [] [] t97947 = true := by
  dsimp only [t97947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136517_ok,t136518_ok,t136519_ok,t136520_ok]
  decide +kernel
def t97946 : CertTree := (.branch false t136513 [(2,t136514),(5,t136515),(8,t136516)])
theorem t97946_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,8,6,0,5,2] [] [] t97946 = true := by
  dsimp only [t97946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136513_ok,t136514_ok,t136515_ok,t136516_ok]
  decide +kernel
def t97945 : CertTree := (.conflictDup 0 3 6 8)
theorem t97945_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,8,6,0,5,2] [] [] t97945 = true := by
  decide +kernel
def t97944 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97944_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,8,6,0,5,2] [10] [] t97944 = true := by
  decide +kernel
def t97943 : CertTree := (.conflictDup 6 8 8 11)
theorem t97943_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,10,6,9,5,2] [] [] t97943 = true := by
  decide +kernel
def t97942 : CertTree := (.branch false t136509 [(2,t136510),(3,t136511),(6,t136512)])
theorem t97942_ok : checkTreeNode 12 85 11 [1,3,0,0,10,8,0,6,9,5,2] [] [] t97942 = true := by
  dsimp only [t97942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136509_ok,t136510_ok,t136511_ok,t136512_ok]
  decide +kernel
def t97941 : CertTree := (.branch false t136505 [(2,t136506),(4,t136507),(6,t136508)])
theorem t97941_ok : checkTreeNode 12 85 11 [1,3,0,10,0,8,0,6,9,5,2] [] [] t97941 = true := by
  dsimp only [t97941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136505_ok,t136506_ok,t136507_ok,t136508_ok]
  decide +kernel
def t97940 : CertTree := (.conflictDup 0 3 8 10)
theorem t97940_ok : checkTreeNode 12 85 11 [1,3,10,0,0,8,0,6,9,5,2] [] [] t97940 = true := by
  decide +kernel
def t97939 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t97939_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,0,6,9,5,2] [10] [] t97939 = true := by
  decide +kernel
def t97938 : CertTree := (.conflictDup 5 7 8 11)
theorem t97938_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,9,6,10,5,2] [] [] t97938 = true := by
  decide +kernel
def t97937 : CertTree := (.branch false t136501 [(2,t136502),(3,t136503),(8,t136504)])
theorem t97937_ok : checkTreeNode 12 85 11 [1,3,0,0,10,8,9,6,0,5,2] [] [] t97937 = true := by
  dsimp only [t97937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136501_ok,t136502_ok,t136503_ok,t136504_ok]
  decide +kernel
def t97936 : CertTree := (.branch false t136497 [(2,t136498),(4,t136499),(8,t136500)])
theorem t97936_ok : checkTreeNode 12 85 11 [1,3,0,10,0,8,9,6,0,5,2] [] [] t97936 = true := by
  dsimp only [t97936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136497_ok,t136498_ok,t136499_ok,t136500_ok]
  decide +kernel
def t97935 : CertTree := (.branch false t136493 [(3,t136494),(4,t136495),(8,t136496)])
theorem t97935_ok : checkTreeNode 12 85 11 [1,3,10,0,0,8,9,6,0,5,2] [] [] t97935 = true := by
  dsimp only [t97935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136493_ok,t136494_ok,t136495_ok,t136496_ok]
  decide +kernel
def t97934 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t97934_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,9,6,0,5,2] [10] [] t97934 = true := by
  decide +kernel
def t97933 : CertTree := (.conflictDup 4 6 8 11)
theorem t97933_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,0,6,10,5,2] [] [] t97933 = true := by
  decide +kernel
def t97932 : CertTree := (.branch false t136489 [(2,t136490),(3,t136491),(8,t136492)])
theorem t97932_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,10,6,0,5,2] [] [] t97932 = true := by
  dsimp only [t97932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136489_ok,t136490_ok,t136491_ok,t136492_ok]
  decide +kernel
def t97931 : CertTree := (.branch false t136485 [(2,t136486),(6,t136487),(8,t136488)])
theorem t97931_ok : checkTreeNode 12 85 11 [1,3,0,10,9,8,0,6,0,5,2] [] [] t97931 = true := by
  dsimp only [t97931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136485_ok,t136486_ok,t136487_ok,t136488_ok]
  decide +kernel
def t97930 : CertTree := (.branch false t136481 [(3,t136482),(6,t136483),(8,t136484)])
theorem t97930_ok : checkTreeNode 12 85 11 [1,3,10,0,9,8,0,6,0,5,2] [] [] t97930 = true := by
  dsimp only [t97930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136481_ok,t136482_ok,t136483_ok,t136484_ok]
  decide +kernel
def t97929 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97929_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,0,6,0,5,2] [10] [] t97929 = true := by
  decide +kernel
def t97928 : CertTree := (.branch false t136477 [(2,t136478),(4,t136479),(6,t136480)])
theorem t97928_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,0,6,10,5,2] [] [] t97928 = true := by
  dsimp only [t97928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136477_ok,t136478_ok,t136479_ok,t136480_ok]
  decide +kernel
def t97927 : CertTree := (.branch false t136473 [(2,t136474),(4,t136475),(8,t136476)])
theorem t97927_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,10,6,0,5,2] [] [] t97927 = true := by
  dsimp only [t97927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136473_ok,t136474_ok,t136475_ok,t136476_ok]
  decide +kernel
def t97926 : CertTree := (.branch false t136469 [(2,t136470),(6,t136471),(8,t136472)])
theorem t97926_ok : checkTreeNode 12 85 11 [1,3,0,9,10,8,0,6,0,5,2] [] [] t97926 = true := by
  dsimp only [t97926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136469_ok,t136470_ok,t136471_ok,t136472_ok]
  decide +kernel
def t97925 : CertTree := (.branch false t136465 [(4,t136466),(6,t136467),(8,t136468)])
theorem t97925_ok : checkTreeNode 12 85 11 [1,3,10,9,0,8,0,6,0,5,2] [] [] t97925 = true := by
  dsimp only [t97925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136465_ok,t136466_ok,t136467_ok,t136468_ok]
  decide +kernel
def t97924 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97924_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,0,6,0,5,2] [10] [] t97924 = true := by
  decide +kernel
def t97923 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t97923_ok : checkTreeNode 12 85 11 [1,3,9,0,0,8,0,6,10,5,2] [] [] t97923 = true := by
  decide +kernel
def t97922 : CertTree := (.branch false t136461 [(3,t136462),(4,t136463),(8,t136464)])
theorem t97922_ok : checkTreeNode 12 85 11 [1,3,9,0,0,8,10,6,0,5,2] [] [] t97922 = true := by
  dsimp only [t97922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136461_ok,t136462_ok,t136463_ok,t136464_ok]
  decide +kernel
def t97921 : CertTree := (.branch false t136457 [(3,t136458),(6,t136459),(8,t136460)])
theorem t97921_ok : checkTreeNode 12 85 11 [1,3,9,0,10,8,0,6,0,5,2] [] [] t97921 = true := by
  dsimp only [t97921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136457_ok,t136458_ok,t136459_ok,t136460_ok]
  decide +kernel
def t97920 : CertTree := (.branch false t136453 [(4,t136454),(6,t136455),(8,t136456)])
theorem t97920_ok : checkTreeNode 12 85 11 [1,3,9,10,0,8,0,6,0,5,2] [] [] t97920 = true := by
  dsimp only [t97920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136453_ok,t136454_ok,t136455_ok,t136456_ok]
  decide +kernel
def t97919 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t97919_ok : checkTreeNode 12 85 11 [1,3,9,0,0,8,0,6,0,5,2] [10] [] t97919 = true := by
  decide +kernel
def t60031 : CertTree := (.conflictDup 6 8 8 10)
theorem t60031_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,8,6,9,5,2] [] [] t60031 = true := by
  decide +kernel
def t60030 : CertTree := (.branch false t97954 [(2,t97955),(3,t97956),(4,t97957),(8,t97958)])
theorem t60030_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,8,6,0,5,2] [] [] t60030 = true := by
  dsimp only [t60030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97954_ok,t97955_ok,t97956_ok,t97957_ok,t97958_ok]
  decide +kernel
def t60029 : CertTree := (.branch false t97949 [(2,t97950),(3,t97951),(5,t97952),(8,t97953)])
theorem t60029_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,8,6,0,5,2] [] [] t60029 = true := by
  dsimp only [t60029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97949_ok,t97950_ok,t97951_ok,t97952_ok,t97953_ok]
  decide +kernel
def t60028 : CertTree := (.branch false t97944 [(2,t97945),(4,t97946),(5,t97947),(8,t97948)])
theorem t60028_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,8,6,0,5,2] [] [] t60028 = true := by
  dsimp only [t60028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97944_ok,t97945_ok,t97946_ok,t97947_ok,t97948_ok]
  decide +kernel
def t60027 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t60027_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,8,6,0,5,2] [] [] t60027 = true := by
  decide +kernel
def t60026 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t60026_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,8,6,0,5,2] [9] [] t60026 = true := by
  decide +kernel
def t60025 : CertTree := (.branch false t97939 [(2,t97940),(3,t97941),(4,t97942),(6,t97943)])
theorem t60025_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,0,6,9,5,2] [] [] t60025 = true := by
  dsimp only [t60025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97939_ok,t97940_ok,t97941_ok,t97942_ok,t97943_ok]
  decide +kernel
def t60024 : CertTree := (.branch false t97934 [(2,t97935),(3,t97936),(4,t97937),(8,t97938)])
theorem t60024_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,9,6,0,5,2] [] [] t60024 = true := by
  dsimp only [t60024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97934_ok,t97935_ok,t97936_ok,t97937_ok,t97938_ok]
  decide +kernel
def t60023 : CertTree := (.branch false t97929 [(2,t97930),(3,t97931),(6,t97932),(8,t97933)])
theorem t60023_ok : checkTreeNode 12 85 10 [1,3,0,0,9,8,0,6,0,5,2] [] [] t60023 = true := by
  dsimp only [t60023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97929_ok,t97930_ok,t97931_ok,t97932_ok,t97933_ok]
  decide +kernel
def t60022 : CertTree := (.branch false t97924 [(2,t97925),(4,t97926),(6,t97927),(8,t97928)])
theorem t60022_ok : checkTreeNode 12 85 10 [1,3,0,9,0,8,0,6,0,5,2] [] [] t60022 = true := by
  dsimp only [t60022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97924_ok,t97925_ok,t97926_ok,t97927_ok,t97928_ok]
  decide +kernel
def t60021 : CertTree := (.branch false t97919 [(3,t97920),(4,t97921),(6,t97922),(8,t97923)])
theorem t60021_ok : checkTreeNode 12 85 10 [1,3,9,0,0,8,0,6,0,5,2] [] [] t60021 = true := by
  dsimp only [t60021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97919_ok,t97920_ok,t97921_ok,t97922_ok,t97923_ok]
  decide +kernel
def t60020 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60020_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,0,6,0,5,2] [9] [] t60020 = true := by
  decide +kernel
def t36246 : CertTree := (.dual 3 [(1,p 0x2e8a279a2948)] [])
theorem t36246_ok : checkTreeNode 12 85 9 [1,6,8,4,0,0,0,0,0,3,2] [] [] t36246 = true := by
  decide +kernel
def t36245 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t36245_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,0,0,0,3,2] [8] [] t36245 = true := by
  decide +kernel
def t31705 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t31705_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,0,6,8,5,2] [] [] t31705 = true := by
  decide +kernel
def t31704 : CertTree := (.branch false t60026 [(2,t60027),(3,t60028),(4,t60029),(5,t60030),(8,t60031)])
theorem t31704_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,8,6,0,5,2] [] [] t31704 = true := by
  dsimp only [t31704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60026_ok,t60027_ok,t60028_ok,t60029_ok,t60030_ok,t60031_ok]
  decide +kernel
def t31703 : CertTree := (.branch false t60020 [(2,t60021),(3,t60022),(4,t60023),(6,t60024),(8,t60025)])
theorem t31703_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,0,6,0,5,2] [] [] t31703 = true := by
  dsimp only [t31703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60020_ok,t60021_ok,t60022_ok,t60023_ok,t60024_ok,t60025_ok]
  decide +kernel
end Pure12L85
