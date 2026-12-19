import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227686 : CertTree := (.conflictDup 3 5 7 10)
theorem t227686_ok : checkTreeNode 11 72 16 [3,1,9,15,5,11,7,12,2,6] [] [] t227686 = true := by
  decide +kernel
def t227685 : CertTree := (.dual 1 [] [])
theorem t227685_ok : checkTreeNode 11 72 16 [3,1,9,0,5,11,7,12,2,6] [15] [] t227685 = true := by
  decide +kernel
def t227684 : CertTree := (.conflictDup 2 4 7 10)
theorem t227684_ok : checkTreeNode 11 72 16 [3,1,10,13,5,7,9,15,2,6] [] [] t227684 = true := by
  decide +kernel
def t227683 : CertTree := (.dual 1 [] [])
theorem t227683_ok : checkTreeNode 11 72 16 [3,1,10,13,5,7,9,0,2,6] [15] [] t227683 = true := by
  decide +kernel
def t224303 : CertTree := (.branch false t227685 [(3,t227686)])
theorem t224303_ok : checkTreeNode 11 72 15 [3,1,9,0,5,11,7,12,2,6] [] [] t224303 = true := by
  dsimp only [t224303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227685_ok,t227686_ok]
  decide +kernel
def t224302 : CertTree := (.conflictDup 1 4 7 10)
theorem t224302_ok : checkTreeNode 11 72 15 [3,1,9,12,5,11,7,14,2,6] [] [] t224302 = true := by
  decide +kernel
def t224301 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224301_ok : checkTreeNode 11 72 15 [3,1,9,12,5,11,7,0,2,6] [14] [] t224301 = true := by
  decide +kernel
def t224300 : CertTree := (.branch false t227683 [(7,t227684)])
theorem t224300_ok : checkTreeNode 11 72 15 [3,1,10,13,5,7,9,0,2,6] [] [] t224300 = true := by
  dsimp only [t224300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227683_ok,t227684_ok]
  decide +kernel
def t224299 : CertTree := (.conflictDup 1 5 6 10)
theorem t224299_ok : checkTreeNode 11 72 15 [3,1,14,7,5,13,10,9,2,6] [] [] t224299 = true := by
  decide +kernel
def t224298 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224298_ok : checkTreeNode 11 72 15 [3,1,0,7,5,13,10,9,2,6] [14] [] t224298 = true := by
  decide +kernel
def t224297 : CertTree := (.conflictDup 1 5 6 10)
theorem t224297_ok : checkTreeNode 11 72 15 [3,1,14,10,5,7,13,6,2,9] [] [] t224297 = true := by
  decide +kernel
def t224296 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224296_ok : checkTreeNode 11 72 15 [3,1,0,10,5,7,13,6,2,9] [14] [] t224296 = true := by
  decide +kernel
def t224295 : CertTree := (.conflictDup 0 5 6 10)
theorem t224295_ok : checkTreeNode 11 72 15 [3,1,14,7,5,10,13,6,2,9] [] [] t224295 = true := by
  decide +kernel
def t224294 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224294_ok : checkTreeNode 11 72 15 [3,1,0,7,5,10,13,6,2,9] [14] [] t224294 = true := by
  decide +kernel
def t216497 : CertTree := (.advance 7 9 t224303)
theorem t216497_ok : checkTreeNode 11 72 14 [3,1,9,0,5,11,7,12,2,6] [] [] t216497 = true := by
  dsimp only [t216497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224303_ok]
  decide +kernel
def t216496 : CertTree := (.branch false t224301 [(7,t224302)])
theorem t216496_ok : checkTreeNode 11 72 14 [3,1,9,12,5,11,7,0,2,6] [] [] t216496 = true := by
  dsimp only [t216496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224301_ok,t224302_ok]
  decide +kernel
def t216495 : CertTree := (.conflictDup 3 6 6 8)
theorem t216495_ok : checkTreeNode 11 72 14 [3,1,0,10,5,7,13,9,2,6] [] [] t216495 = true := by
  decide +kernel
def t216494 : CertTree := (.conflictDup 0 3 7 10)
theorem t216494_ok : checkTreeNode 11 72 14 [3,1,13,10,5,7,0,9,2,6] [] [] t216494 = true := by
  decide +kernel
def t216493 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t216493_ok : checkTreeNode 11 72 14 [3,1,0,10,5,7,0,9,2,6] [13] [] t216493 = true := by
  decide +kernel
def t216492 : CertTree := (.conflictDup 4 7 7 10)
theorem t216492_ok : checkTreeNode 11 72 14 [3,1,10,0,5,7,9,13,2,6] [] [] t216492 = true := by
  decide +kernel
def t216491 : CertTree := (.advance 0 3 t224300)
theorem t216491_ok : checkTreeNode 11 72 14 [3,1,10,13,5,7,9,0,2,6] [] [] t216491 = true := by
  dsimp only [t216491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224300_ok]
  decide +kernel
def t216490 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216490_ok : checkTreeNode 11 72 14 [3,1,10,0,5,7,9,0,2,6] [13] [] t216490 = true := by
  decide +kernel
def t216489 : CertTree := (.branch false t224298 [(2,t224299)])
theorem t216489_ok : checkTreeNode 11 72 14 [3,1,0,7,5,13,10,9,2,6] [] [] t216489 = true := by
  dsimp only [t216489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224298_ok,t224299_ok]
  decide +kernel
def t216488 : CertTree := (.conflictDup 0 3 7 10)
theorem t216488_ok : checkTreeNode 11 72 14 [3,1,13,7,5,0,10,9,2,6] [] [] t216488 = true := by
  decide +kernel
def t216487 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216487_ok : checkTreeNode 11 72 14 [3,1,0,7,5,0,10,9,2,6] [13] [] t216487 = true := by
  decide +kernel
def t216486 : CertTree := (.conflictDup 3 6 6 8)
theorem t216486_ok : checkTreeNode 11 72 14 [3,1,0,7,5,10,13,9,2,6] [] [] t216486 = true := by
  decide +kernel
def t216485 : CertTree := (.conflictDup 0 3 7 10)
theorem t216485_ok : checkTreeNode 11 72 14 [3,1,13,7,5,10,0,9,2,6] [] [] t216485 = true := by
  decide +kernel
def t216484 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t216484_ok : checkTreeNode 11 72 14 [3,1,0,7,5,10,0,9,2,6] [13] [] t216484 = true := by
  decide +kernel
def t216483 : CertTree := (.branch false t224296 [(2,t224297)])
theorem t216483_ok : checkTreeNode 11 72 14 [3,1,0,10,5,7,13,6,2,9] [] [] t216483 = true := by
  dsimp only [t216483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224296_ok,t224297_ok]
  decide +kernel
def t216482 : CertTree := (.conflictDup 0 3 7 10)
theorem t216482_ok : checkTreeNode 11 72 14 [3,1,13,10,5,7,0,6,2,9] [] [] t216482 = true := by
  decide +kernel
def t216481 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216481_ok : checkTreeNode 11 72 14 [3,1,0,10,5,7,0,6,2,9] [13] [] t216481 = true := by
  decide +kernel
def t216480 : CertTree := (.conflictDup 4 6 6 9)
theorem t216480_ok : checkTreeNode 11 72 14 [3,1,0,7,5,13,10,6,2,9] [] [] t216480 = true := by
  decide +kernel
def t216479 : CertTree := (.conflictDup 0 3 7 10)
theorem t216479_ok : checkTreeNode 11 72 14 [3,1,13,7,5,0,10,6,2,9] [] [] t216479 = true := by
  decide +kernel
def t216478 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216478_ok : checkTreeNode 11 72 14 [3,1,0,7,5,0,10,6,2,9] [13] [] t216478 = true := by
  decide +kernel
def t216477 : CertTree := (.branch false t224294 [(2,t224295)])
theorem t216477_ok : checkTreeNode 11 72 14 [3,1,0,7,5,10,13,6,2,9] [] [] t216477 = true := by
  dsimp only [t216477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224294_ok,t224295_ok]
  decide +kernel
def t216476 : CertTree := (.conflictDup 0 3 7 10)
theorem t216476_ok : checkTreeNode 11 72 14 [3,1,13,7,5,10,0,6,2,9] [] [] t216476 = true := by
  decide +kernel
def t216475 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216475_ok : checkTreeNode 11 72 14 [3,1,0,7,5,10,0,6,2,9] [13] [] t216475 = true := by
  decide +kernel
def t216474 : CertTree := (.conflictDup 5 7 7 10)
theorem t216474_ok : checkTreeNode 11 72 14 [3,1,0,7,5,13,6,9,2,8] [] [] t216474 = true := by
  decide +kernel
def t216473 : CertTree := (.conflictDup 2 5 6 10)
theorem t216473_ok : checkTreeNode 11 72 14 [3,1,13,7,5,0,6,9,2,8] [] [] t216473 = true := by
  decide +kernel
def t216472 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216472_ok : checkTreeNode 11 72 14 [3,1,0,7,5,0,6,9,2,8] [13] [] t216472 = true := by
  decide +kernel
def t216471 : CertTree := (.conflictDup 5 7 7 10)
theorem t216471_ok : checkTreeNode 11 72 14 [3,1,0,7,5,13,6,8,2,9] [] [] t216471 = true := by
  decide +kernel
def t216470 : CertTree := (.conflictDup 2 5 6 10)
theorem t216470_ok : checkTreeNode 11 72 14 [3,1,13,7,5,0,6,8,2,9] [] [] t216470 = true := by
  decide +kernel
def t216469 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216469_ok : checkTreeNode 11 72 14 [3,1,0,7,5,0,6,8,2,9] [13] [] t216469 = true := by
  decide +kernel
def t200332 : CertTree := (.conflictDup 4 6 7 10)
theorem t200332_ok : checkTreeNode 11 72 13 [3,1,0,10,5,12,7,9,2,6] [] [] t200332 = true := by
  decide +kernel
def t200331 : CertTree := (.conflictDup 0 3 6 8)
theorem t200331_ok : checkTreeNode 11 72 13 [3,1,12,10,5,0,7,9,2,6] [] [] t200331 = true := by
  decide +kernel
def t200330 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200330_ok : checkTreeNode 11 72 13 [3,1,0,10,5,0,7,9,2,6] [12] [] t200330 = true := by
  decide +kernel
def t200329 : CertTree := (.conflictDup 1 3 7 9)
theorem t200329_ok : checkTreeNode 11 72 13 [3,1,12,10,5,9,7,11,2,6] [] [] t200329 = true := by
  decide +kernel
def t200328 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t200328_ok : checkTreeNode 11 72 13 [3,1,0,10,5,9,7,11,2,6] [12] [] t200328 = true := by
  decide +kernel
def t200327 : CertTree := (.conflictDup 1 3 7 9)
theorem t200327_ok : checkTreeNode 11 72 13 [3,1,12,9,5,10,7,11,2,6] [] [] t200327 = true := by
  decide +kernel
def t200326 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t200326_ok : checkTreeNode 11 72 13 [3,1,0,9,5,10,7,11,2,6] [12] [] t200326 = true := by
  decide +kernel
def t200325 : CertTree := (.advance 0 3 t216497)
theorem t200325_ok : checkTreeNode 11 72 13 [3,1,9,0,5,11,7,12,2,6] [] [] t200325 = true := by
  dsimp only [t200325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216497_ok]
  decide +kernel
def t200324 : CertTree := (.advance 0 3 t216496)
theorem t200324_ok : checkTreeNode 11 72 13 [3,1,9,12,5,11,7,0,2,6] [] [] t200324 = true := by
  dsimp only [t200324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216496_ok]
  decide +kernel
def t200323 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200323_ok : checkTreeNode 11 72 13 [3,1,9,0,5,11,7,0,2,6] [12] [] t200323 = true := by
  decide +kernel
def t200322 : CertTree := (.conflictDup 2 4 7 10)
theorem t200322_ok : checkTreeNode 11 72 13 [3,1,9,11,5,0,7,12,2,6] [] [] t200322 = true := by
  decide +kernel
def t200321 : CertTree := (.conflictDup 0 4 4 7)
theorem t200321_ok : checkTreeNode 11 72 13 [3,1,9,11,5,12,7,0,2,6] [] [] t200321 = true := by
  decide +kernel
def t200320 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200320_ok : checkTreeNode 11 72 13 [3,1,9,11,5,0,7,0,2,6] [12] [] t200320 = true := by
  decide +kernel
def t200319 : CertTree := (.branch false t216493 [(2,t216494),(6,t216495)])
theorem t200319_ok : checkTreeNode 11 72 13 [3,1,0,10,5,7,0,9,2,6] [] [] t200319 = true := by
  dsimp only [t200319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216493_ok,t216494_ok,t216495_ok]
  decide +kernel
def t200318 : CertTree := (.branch false t216490 [(3,t216491),(7,t216492)])
theorem t200318_ok : checkTreeNode 11 72 13 [3,1,10,0,5,7,9,0,2,6] [] [] t200318 = true := by
  dsimp only [t200318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216490_ok,t216491_ok,t216492_ok]
  decide +kernel
def t200317 : CertTree := (.branch false t216487 [(2,t216488),(5,t216489)])
theorem t200317_ok : checkTreeNode 11 72 13 [3,1,0,7,5,0,10,9,2,6] [] [] t200317 = true := by
  dsimp only [t200317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216487_ok,t216488_ok,t216489_ok]
  decide +kernel
def t200316 : CertTree := (.branch false t216484 [(2,t216485),(6,t216486)])
theorem t200316_ok : checkTreeNode 11 72 13 [3,1,0,7,5,10,0,9,2,6] [] [] t200316 = true := by
  dsimp only [t200316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216484_ok,t216485_ok,t216486_ok]
  decide +kernel
def t200315 : CertTree := (.branch false t216481 [(2,t216482),(6,t216483)])
theorem t200315_ok : checkTreeNode 11 72 13 [3,1,0,10,5,7,0,6,2,9] [] [] t200315 = true := by
  dsimp only [t200315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216481_ok,t216482_ok,t216483_ok]
  decide +kernel
def t200314 : CertTree := (.branch false t216478 [(2,t216479),(5,t216480)])
theorem t200314_ok : checkTreeNode 11 72 13 [3,1,0,7,5,0,10,6,2,9] [] [] t200314 = true := by
  dsimp only [t200314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216478_ok,t216479_ok,t216480_ok]
  decide +kernel
def t200313 : CertTree := (.branch false t216475 [(2,t216476),(6,t216477)])
theorem t200313_ok : checkTreeNode 11 72 13 [3,1,0,7,5,10,0,6,2,9] [] [] t200313 = true := by
  dsimp only [t200313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216475_ok,t216476_ok,t216477_ok]
  decide +kernel
def t200312 : CertTree := (.branch false t216472 [(2,t216473),(5,t216474)])
theorem t200312_ok : checkTreeNode 11 72 13 [3,1,0,7,5,0,6,9,2,8] [] [] t200312 = true := by
  dsimp only [t200312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216472_ok,t216473_ok,t216474_ok]
  decide +kernel
def t200311 : CertTree := (.branch false t216469 [(2,t216470),(5,t216471)])
theorem t200311_ok : checkTreeNode 11 72 13 [3,1,0,7,5,0,6,8,2,9] [] [] t200311 = true := by
  dsimp only [t200311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216469_ok,t216470_ok,t216471_ok]
  decide +kernel
def t173362 : CertTree := (.branch false t200330 [(2,t200331),(5,t200332)])
theorem t173362_ok : checkTreeNode 11 72 12 [3,1,0,10,5,0,7,9,2,6] [] [] t173362 = true := by
  dsimp only [t173362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200330_ok,t200331_ok,t200332_ok]
  decide +kernel
def t173361 : CertTree := (.conflictDup 3 6 6 10)
theorem t173361_ok : checkTreeNode 11 72 12 [3,1,0,11,5,9,7,10,2,6] [] [] t173361 = true := by
  decide +kernel
def t173360 : CertTree := (.conflictDup 1 3 7 9)
theorem t173360_ok : checkTreeNode 11 72 12 [3,1,11,0,5,9,7,10,2,6] [] [] t173360 = true := by
  decide +kernel
def t173359 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t173359_ok : checkTreeNode 11 72 12 [3,1,0,0,5,9,7,10,2,6] [11] [] t173359 = true := by
  decide +kernel
def t173358 : CertTree := (.branch false t200328 [(2,t200329)])
theorem t173358_ok : checkTreeNode 11 72 12 [3,1,0,10,5,9,7,11,2,6] [] [] t173358 = true := by
  dsimp only [t173358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200328_ok,t200329_ok]
  decide +kernel
def t173357 : CertTree := (.conflictDup 2 4 4 7)
theorem t173357_ok : checkTreeNode 11 72 12 [3,1,11,10,5,9,7,0,2,6] [] [] t173357 = true := by
  decide +kernel
def t173356 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173356_ok : checkTreeNode 11 72 12 [3,1,0,10,5,9,7,0,2,6] [11] [] t173356 = true := by
  decide +kernel
def t173355 : CertTree := (.conflictDup 5 7 7 10)
theorem t173355_ok : checkTreeNode 11 72 12 [3,1,0,9,5,11,7,10,2,6] [] [] t173355 = true := by
  decide +kernel
def t173354 : CertTree := (.conflictDup 1 3 7 9)
theorem t173354_ok : checkTreeNode 11 72 12 [3,1,11,9,5,0,7,10,2,6] [] [] t173354 = true := by
  decide +kernel
def t173353 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173353_ok : checkTreeNode 11 72 12 [3,1,0,9,5,0,7,10,2,6] [11] [] t173353 = true := by
  decide +kernel
def t173352 : CertTree := (.branch false t200326 [(2,t200327)])
theorem t173352_ok : checkTreeNode 11 72 12 [3,1,0,9,5,10,7,11,2,6] [] [] t173352 = true := by
  dsimp only [t173352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200326_ok,t200327_ok]
  decide +kernel
def t173351 : CertTree := (.conflictDup 0 3 4 6)
theorem t173351_ok : checkTreeNode 11 72 12 [3,1,11,9,5,10,7,0,2,6] [] [] t173351 = true := by
  decide +kernel
def t173350 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173350_ok : checkTreeNode 11 72 12 [3,1,0,9,5,10,7,0,2,6] [11] [] t173350 = true := by
  decide +kernel
def t173349 : CertTree := (.conflictDup 0 3 7 9)
theorem t173349_ok : checkTreeNode 11 72 12 [3,1,9,0,5,0,7,11,2,6] [] [] t173349 = true := by
  decide +kernel
def t173348 : CertTree := (.branch false t200323 [(3,t200324),(7,t200325)])
theorem t173348_ok : checkTreeNode 11 72 12 [3,1,9,0,5,11,7,0,2,6] [] [] t173348 = true := by
  dsimp only [t173348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200323_ok,t200324_ok,t200325_ok]
  decide +kernel
def t173347 : CertTree := (.branch false t200320 [(5,t200321),(7,t200322)])
theorem t173347_ok : checkTreeNode 11 72 12 [3,1,9,11,5,0,7,0,2,6] [] [] t173347 = true := by
  dsimp only [t173347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200320_ok,t200321_ok,t200322_ok]
  decide +kernel
def t173346 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t173346_ok : checkTreeNode 11 72 12 [3,1,9,0,5,0,7,0,2,6] [11] [] t173346 = true := by
  decide +kernel
def t173345 : CertTree := (.advance 4 6 t200319)
theorem t173345_ok : checkTreeNode 11 72 12 [3,1,0,10,5,7,0,9,2,6] [] [] t173345 = true := by
  dsimp only [t173345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200319_ok]
  decide +kernel
def t173344 : CertTree := (.conflictDup 3 6 6 9)
theorem t173344_ok : checkTreeNode 11 72 12 [3,1,0,10,5,7,9,11,2,6] [] [] t173344 = true := by
  decide +kernel
def t173343 : CertTree := (.conflictDup 2 4 4 7)
theorem t173343_ok : checkTreeNode 11 72 12 [3,1,11,10,5,7,9,0,2,6] [] [] t173343 = true := by
  decide +kernel
def t173342 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173342_ok : checkTreeNode 11 72 12 [3,1,0,10,5,7,9,0,2,6] [11] [] t173342 = true := by
  decide +kernel
def t173341 : CertTree := (.advance 4 6 t200318)
theorem t173341_ok : checkTreeNode 11 72 12 [3,1,10,0,5,7,9,0,2,6] [] [] t173341 = true := by
  dsimp only [t173341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200318_ok]
  decide +kernel
def t173340 : CertTree := (.conflictDup 3 6 6 8)
theorem t173340_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,10,11,2,6] [] [] t173340 = true := by
  decide +kernel
def t173339 : CertTree := (.conflictDup 1 3 4 6)
theorem t173339_ok : checkTreeNode 11 72 12 [3,1,11,9,5,7,10,0,2,6] [] [] t173339 = true := by
  decide +kernel
def t173338 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173338_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,10,0,2,6] [11] [] t173338 = true := by
  decide +kernel
def t173337 : CertTree := (.advance 3 5 t200317)
theorem t173337_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,10,9,2,6] [] [] t173337 = true := by
  dsimp only [t173337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200317_ok]
  decide +kernel
def t173336 : CertTree := (.advance 3 5 t200316)
theorem t173336_ok : checkTreeNode 11 72 12 [3,1,0,7,5,10,0,9,2,6] [] [] t173336 = true := by
  dsimp only [t173336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200316_ok]
  decide +kernel
def t173335 : CertTree := (.conflictDup 5 7 7 10)
theorem t173335_ok : checkTreeNode 11 72 12 [3,1,0,7,5,10,9,11,2,6] [] [] t173335 = true := by
  decide +kernel
def t173334 : CertTree := (.conflictDup 1 4 5 7)
theorem t173334_ok : checkTreeNode 11 72 12 [3,1,11,7,5,10,9,0,2,6] [] [] t173334 = true := by
  decide +kernel
def t173333 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173333_ok : checkTreeNode 11 72 12 [3,1,0,7,5,10,9,0,2,6] [11] [] t173333 = true := by
  decide +kernel
def t173332 : CertTree := (.conflictDup 5 7 7 10)
theorem t173332_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,10,11,2,6] [] [] t173332 = true := by
  decide +kernel
def t173331 : CertTree := (.conflictDup 1 4 5 7)
theorem t173331_ok : checkTreeNode 11 72 12 [3,1,11,7,5,9,10,0,2,6] [] [] t173331 = true := by
  decide +kernel
def t173330 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173330_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,10,0,2,6] [11] [] t173330 = true := by
  decide +kernel
def t173329 : CertTree := (.advance 4 6 t200315)
theorem t173329_ok : checkTreeNode 11 72 12 [3,1,0,10,5,7,0,6,2,9] [] [] t173329 = true := by
  dsimp only [t173329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200315_ok]
  decide +kernel
def t173328 : CertTree := (.advance 3 5 t200314)
theorem t173328_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,10,6,2,9] [] [] t173328 = true := by
  dsimp only [t173328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200314_ok]
  decide +kernel
def t173327 : CertTree := (.advance 3 5 t200313)
theorem t173327_ok : checkTreeNode 11 72 12 [3,1,0,7,5,10,0,6,2,9] [] [] t173327 = true := by
  dsimp only [t173327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200313_ok]
  decide +kernel
def t173326 : CertTree := (.conflictDup 4 6 7 9)
theorem t173326_ok : checkTreeNode 11 72 12 [3,1,0,10,5,8,6,11,2,7] [] [] t173326 = true := by
  decide +kernel
def t173325 : CertTree := (.conflictDup 0 3 3 5)
theorem t173325_ok : checkTreeNode 11 72 12 [3,1,11,10,5,8,6,0,2,7] [] [] t173325 = true := by
  decide +kernel
def t173324 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173324_ok : checkTreeNode 11 72 12 [3,1,0,10,5,8,6,0,2,7] [11] [] t173324 = true := by
  decide +kernel
def t173323 : CertTree := (.conflictDup 4 6 6 8)
theorem t173323_ok : checkTreeNode 11 72 12 [3,1,0,8,5,11,6,10,2,7] [] [] t173323 = true := by
  decide +kernel
def t173322 : CertTree := (.conflictDup 2 4 7 10)
theorem t173322_ok : checkTreeNode 11 72 12 [3,1,11,8,5,0,6,10,2,7] [] [] t173322 = true := by
  decide +kernel
def t173321 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173321_ok : checkTreeNode 11 72 12 [3,1,0,8,5,0,6,10,2,7] [11] [] t173321 = true := by
  decide +kernel
def t173320 : CertTree := (.conflictDup 3 5 7 9)
theorem t173320_ok : checkTreeNode 11 72 12 [3,1,0,8,5,10,6,11,2,7] [] [] t173320 = true := by
  decide +kernel
def t173319 : CertTree := (.conflictDup 0 3 4 6)
theorem t173319_ok : checkTreeNode 11 72 12 [3,1,11,8,5,10,6,0,2,7] [] [] t173319 = true := by
  decide +kernel
def t173318 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173318_ok : checkTreeNode 11 72 12 [3,1,0,8,5,10,6,0,2,7] [11] [] t173318 = true := by
  decide +kernel
def t173317 : CertTree := (.conflictDup 3 6 7 10)
theorem t173317_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,6,11,2,8] [] [] t173317 = true := by
  decide +kernel
def t173316 : CertTree := (.conflictDup 1 3 4 6)
theorem t173316_ok : checkTreeNode 11 72 12 [3,1,11,9,5,7,6,0,2,8] [] [] t173316 = true := by
  decide +kernel
def t173315 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173315_ok : checkTreeNode 11 72 12 [3,1,0,9,5,7,6,0,2,8] [11] [] t173315 = true := by
  decide +kernel
def t173314 : CertTree := (.advance 3 5 t200312)
theorem t173314_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,6,9,2,8] [] [] t173314 = true := by
  dsimp only [t173314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200312_ok]
  decide +kernel
def t173313 : CertTree := (.conflictDup 3 6 7 10)
theorem t173313_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,6,11,2,8] [] [] t173313 = true := by
  decide +kernel
def t173312 : CertTree := (.conflictDup 0 3 5 7)
theorem t173312_ok : checkTreeNode 11 72 12 [3,1,11,7,5,9,6,0,2,8] [] [] t173312 = true := by
  decide +kernel
def t173311 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173311_ok : checkTreeNode 11 72 12 [3,1,0,7,5,9,6,0,2,8] [11] [] t173311 = true := by
  decide +kernel
def t173310 : CertTree := (.advance 3 5 t200311)
theorem t173310_ok : checkTreeNode 11 72 12 [3,1,0,7,5,0,6,8,2,9] [] [] t173310 = true := by
  dsimp only [t173310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200311_ok]
  decide +kernel
def t138638 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t138638_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,10,7,2,6] [] [] t138638 = true := by
  decide +kernel
def t138637 : CertTree := (.conflictDup 4 6 7 10)
theorem t138637_ok : checkTreeNode 11 72 11 [3,1,0,0,5,10,0,7,2,6] [] [] t138637 = true := by
  decide +kernel
def t138636 : CertTree := (.conflictDup 3 5 7 10)
theorem t138636_ok : checkTreeNode 11 72 11 [3,1,0,10,5,0,0,7,2,6] [] [] t138636 = true := by
  decide +kernel
def t138635 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t138635_ok : checkTreeNode 11 72 11 [3,1,10,0,5,0,0,7,2,6] [] [] t138635 = true := by
  decide +kernel
def t138634 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t138634_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,0,7,2,6] [10] [] t138634 = true := by
  decide +kernel
def t138633 : CertTree := (.conflictDup 5 7 7 10)
theorem t138633_ok : checkTreeNode 11 72 11 [3,1,0,0,5,10,7,9,2,6] [] [] t138633 = true := by
  decide +kernel
def t138632 : CertTree := (.advance 7 9 t173362)
theorem t138632_ok : checkTreeNode 11 72 11 [3,1,0,10,5,0,7,9,2,6] [] [] t138632 = true := by
  dsimp only [t138632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173362_ok]
  decide +kernel
def t138631 : CertTree := (.conflictDup 1 3 7 9)
theorem t138631_ok : checkTreeNode 11 72 11 [3,1,10,0,5,0,7,9,2,6] [] [] t138631 = true := by
  decide +kernel
def t138630 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138630_ok : checkTreeNode 11 72 11 [3,1,0,0,5,0,7,9,2,6] [10] [] t138630 = true := by
  decide +kernel
def t138629 : CertTree := (.branch false t173359 [(2,t173360),(3,t173361)])
theorem t138629_ok : checkTreeNode 11 72 11 [3,1,0,0,5,9,7,10,2,6] [] [] t138629 = true := by
  dsimp only [t138629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173359_ok,t173360_ok,t173361_ok]
  decide +kernel
def t138628 : CertTree := (.branch false t173356 [(2,t173357),(7,t173358)])
theorem t138628_ok : checkTreeNode 11 72 11 [3,1,0,10,5,9,7,0,2,6] [] [] t138628 = true := by
  dsimp only [t138628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173356_ok,t173357_ok,t173358_ok]
  decide +kernel
def t138627 : CertTree := (.conflictDup 0 3 4 6)
theorem t138627_ok : checkTreeNode 11 72 11 [3,1,10,0,5,9,7,0,2,6] [] [] t138627 = true := by
  decide +kernel
def t138626 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138626_ok : checkTreeNode 11 72 11 [3,1,0,0,5,9,7,0,2,6] [10] [] t138626 = true := by
  decide +kernel
def t138625 : CertTree := (.branch false t173353 [(2,t173354),(5,t173355)])
theorem t138625_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,7,10,2,6] [] [] t138625 = true := by
  dsimp only [t138625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173353_ok,t173354_ok,t173355_ok]
  decide +kernel
def t138624 : CertTree := (.branch false t173350 [(2,t173351),(7,t173352)])
theorem t138624_ok : checkTreeNode 11 72 11 [3,1,0,9,5,10,7,0,2,6] [] [] t138624 = true := by
  dsimp only [t138624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173350_ok,t173351_ok,t173352_ok]
  decide +kernel
def t138623 : CertTree := (.conflictDup 0 3 3 5)
theorem t138623_ok : checkTreeNode 11 72 11 [3,1,10,9,5,0,7,0,2,6] [] [] t138623 = true := by
  decide +kernel
def t138622 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138622_ok : checkTreeNode 11 72 11 [3,1,0,9,5,0,7,0,2,6] [10] [] t138622 = true := by
  decide +kernel
def t138621 : CertTree := (.branch false t173346 [(3,t173347),(5,t173348),(7,t173349)])
theorem t138621_ok : checkTreeNode 11 72 11 [3,1,9,0,5,0,7,0,2,6] [] [] t138621 = true := by
  dsimp only [t138621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173346_ok,t173347_ok,t173348_ok,t173349_ok]
  decide +kernel
def t138620 : CertTree := (.conflictDup 5 7 7 10)
theorem t138620_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,10,9,2,6] [] [] t138620 = true := by
  decide +kernel
def t138619 : CertTree := (.advance 7 9 t173345)
theorem t138619_ok : checkTreeNode 11 72 11 [3,1,0,10,5,7,0,9,2,6] [] [] t138619 = true := by
  dsimp only [t138619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173345_ok]
  decide +kernel
def t138618 : CertTree := (.conflictDup 1 3 7 9)
theorem t138618_ok : checkTreeNode 11 72 11 [3,1,10,0,5,7,0,9,2,6] [] [] t138618 = true := by
  decide +kernel
def t138617 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138617_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,0,9,2,6] [10] [] t138617 = true := by
  decide +kernel
def t138616 : CertTree := (.conflictDup 4 6 7 9)
theorem t138616_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,9,10,2,6] [] [] t138616 = true := by
  decide +kernel
def t138615 : CertTree := (.branch false t173342 [(2,t173343),(7,t173344)])
theorem t138615_ok : checkTreeNode 11 72 11 [3,1,0,10,5,7,9,0,2,6] [] [] t138615 = true := by
  dsimp only [t138615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173342_ok,t173343_ok,t173344_ok]
  decide +kernel
def t138614 : CertTree := (.advance 1 3 t173341)
theorem t138614_ok : checkTreeNode 11 72 11 [3,1,10,0,5,7,9,0,2,6] [] [] t138614 = true := by
  dsimp only [t138614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173341_ok]
  decide +kernel
def t138613 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138613_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,9,0,2,6] [10] [] t138613 = true := by
  decide +kernel
def t138612 : CertTree := (.conflictDup 4 6 7 9)
theorem t138612_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,0,10,2,6] [] [] t138612 = true := by
  decide +kernel
def t138611 : CertTree := (.branch false t173338 [(2,t173339),(7,t173340)])
theorem t138611_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,10,0,2,6] [] [] t138611 = true := by
  dsimp only [t138611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173338_ok,t173339_ok,t173340_ok]
  decide +kernel
def t138610 : CertTree := (.conflictDup 0 3 3 5)
theorem t138610_ok : checkTreeNode 11 72 11 [3,1,10,9,5,7,0,0,2,6] [] [] t138610 = true := by
  decide +kernel
def t138609 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138609_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,0,0,2,6] [10] [] t138609 = true := by
  decide +kernel
def t138608 : CertTree := (.advance 7 9 t173337)
theorem t138608_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,10,9,2,6] [] [] t138608 = true := by
  dsimp only [t138608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173337_ok]
  decide +kernel
def t138607 : CertTree := (.advance 7 9 t173336)
theorem t138607_ok : checkTreeNode 11 72 11 [3,1,0,7,5,10,0,9,2,6] [] [] t138607 = true := by
  dsimp only [t138607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173336_ok]
  decide +kernel
def t138606 : CertTree := (.conflictDup 2 4 7 10)
theorem t138606_ok : checkTreeNode 11 72 11 [3,1,10,7,5,0,0,9,2,6] [] [] t138606 = true := by
  decide +kernel
def t138605 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138605_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,0,9,2,6] [10] [] t138605 = true := by
  decide +kernel
def t138604 : CertTree := (.conflictDup 3 5 7 9)
theorem t138604_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,9,10,2,6] [] [] t138604 = true := by
  decide +kernel
def t138603 : CertTree := (.branch false t173333 [(2,t173334),(7,t173335)])
theorem t138603_ok : checkTreeNode 11 72 11 [3,1,0,7,5,10,9,0,2,6] [] [] t138603 = true := by
  dsimp only [t138603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173333_ok,t173334_ok,t173335_ok]
  decide +kernel
def t138602 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t138602_ok : checkTreeNode 11 72 11 [3,1,10,7,5,0,9,0,2,6] [] [] t138602 = true := by
  decide +kernel
def t138601 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138601_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,9,0,2,6] [10] [] t138601 = true := by
  decide +kernel
def t138600 : CertTree := (.conflictDup 3 5 7 9)
theorem t138600_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,0,10,2,6] [] [] t138600 = true := by
  decide +kernel
def t138599 : CertTree := (.branch false t173330 [(2,t173331),(7,t173332)])
theorem t138599_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,10,0,2,6] [] [] t138599 = true := by
  dsimp only [t138599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173330_ok,t173331_ok,t173332_ok]
  decide +kernel
def t138598 : CertTree := (.conflictDup 0 3 4 6)
theorem t138598_ok : checkTreeNode 11 72 11 [3,1,10,7,5,9,0,0,2,6] [] [] t138598 = true := by
  decide +kernel
def t138597 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138597_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,0,0,2,6] [10] [] t138597 = true := by
  decide +kernel
def t138596 : CertTree := (.conflictDup 5 7 7 10)
theorem t138596_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,10,6,2,9] [] [] t138596 = true := by
  decide +kernel
def t138595 : CertTree := (.advance 8 10 t173329)
theorem t138595_ok : checkTreeNode 11 72 11 [3,1,0,10,5,7,0,6,2,9] [] [] t138595 = true := by
  dsimp only [t138595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173329_ok]
  decide +kernel
def t138594 : CertTree := (.conflictDup 1 3 8 10)
theorem t138594_ok : checkTreeNode 11 72 11 [3,1,10,0,5,7,0,6,2,9] [] [] t138594 = true := by
  decide +kernel
def t138593 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138593_ok : checkTreeNode 11 72 11 [3,1,0,0,5,7,0,6,2,9] [10] [] t138593 = true := by
  decide +kernel
def t138592 : CertTree := (.conflictDup 4 6 8 10)
theorem t138592_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,0,6,2,10] [] [] t138592 = true := by
  decide +kernel
def t138591 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t138591_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,10,6,2,0] [] [] t138591 = true := by
  decide +kernel
def t138590 : CertTree := (.conflictDup 0 3 3 5)
theorem t138590_ok : checkTreeNode 11 72 11 [3,1,10,9,5,7,0,6,2,0] [] [] t138590 = true := by
  decide +kernel
def t138589 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138589_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,0,6,2,0] [10] [] t138589 = true := by
  decide +kernel
def t138588 : CertTree := (.advance 8 10 t173328)
theorem t138588_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,10,6,2,9] [] [] t138588 = true := by
  dsimp only [t138588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173328_ok]
  decide +kernel
def t138587 : CertTree := (.advance 8 10 t173327)
theorem t138587_ok : checkTreeNode 11 72 11 [3,1,0,7,5,10,0,6,2,9] [] [] t138587 = true := by
  dsimp only [t138587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173327_ok]
  decide +kernel
def t138586 : CertTree := (.conflictDup 1 3 8 10)
theorem t138586_ok : checkTreeNode 11 72 11 [3,1,10,7,5,0,0,6,2,9] [] [] t138586 = true := by
  decide +kernel
def t138585 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138585_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,0,6,2,9] [10] [] t138585 = true := by
  decide +kernel
def t138584 : CertTree := (.conflictDup 3 5 8 10)
theorem t138584_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,0,6,2,10] [] [] t138584 = true := by
  decide +kernel
def t138583 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t138583_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,10,6,2,0] [] [] t138583 = true := by
  decide +kernel
def t138582 : CertTree := (.conflictDup 0 3 4 6)
theorem t138582_ok : checkTreeNode 11 72 11 [3,1,10,7,5,9,0,6,2,0] [] [] t138582 = true := by
  decide +kernel
def t138581 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t138581_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,0,6,2,0] [10] [] t138581 = true := by
  decide +kernel
def t138580 : CertTree := (.conflictDup 4 7 7 10)
theorem t138580_ok : checkTreeNode 11 72 11 [3,1,0,0,5,8,6,10,2,7] [] [] t138580 = true := by
  decide +kernel
def t138579 : CertTree := (.branch false t173324 [(2,t173325),(7,t173326)])
theorem t138579_ok : checkTreeNode 11 72 11 [3,1,0,10,5,8,6,0,2,7] [] [] t138579 = true := by
  dsimp only [t138579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173324_ok,t173325_ok,t173326_ok]
  decide +kernel
def t138578 : CertTree := (.conflictDup 0 3 5 7)
theorem t138578_ok : checkTreeNode 11 72 11 [3,1,10,0,5,8,6,0,2,7] [] [] t138578 = true := by
  decide +kernel
def t138577 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138577_ok : checkTreeNode 11 72 11 [3,1,0,0,5,8,6,0,2,7] [10] [] t138577 = true := by
  decide +kernel
def t138576 : CertTree := (.branch false t173321 [(2,t173322),(5,t173323)])
theorem t138576_ok : checkTreeNode 11 72 11 [3,1,0,8,5,0,6,10,2,7] [] [] t138576 = true := by
  dsimp only [t138576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173321_ok,t173322_ok,t173323_ok]
  decide +kernel
def t138575 : CertTree := (.branch false t173318 [(2,t173319),(7,t173320)])
theorem t138575_ok : checkTreeNode 11 72 11 [3,1,0,8,5,10,6,0,2,7] [] [] t138575 = true := by
  dsimp only [t138575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173318_ok,t173319_ok,t173320_ok]
  decide +kernel
def t138574 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t138574_ok : checkTreeNode 11 72 11 [3,1,10,8,5,0,6,0,2,7] [] [] t138574 = true := by
  decide +kernel
def t138573 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138573_ok : checkTreeNode 11 72 11 [3,1,0,8,5,0,6,0,2,7] [10] [] t138573 = true := by
  decide +kernel
def t138572 : CertTree := (.branch false t173315 [(2,t173316),(7,t173317)])
theorem t138572_ok : checkTreeNode 11 72 11 [3,1,0,9,5,7,6,0,2,8] [] [] t138572 = true := by
  dsimp only [t138572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173315_ok,t173316_ok,t173317_ok]
  decide +kernel
def t138571 : CertTree := (.advance 7 9 t173314)
theorem t138571_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,6,9,2,8] [] [] t138571 = true := by
  dsimp only [t138571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173314_ok]
  decide +kernel
def t138570 : CertTree := (.branch false t173311 [(2,t173312),(7,t173313)])
theorem t138570_ok : checkTreeNode 11 72 11 [3,1,0,7,5,9,6,0,2,8] [] [] t138570 = true := by
  dsimp only [t138570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173311_ok,t173312_ok,t173313_ok]
  decide +kernel
def t138569 : CertTree := (.advance 8 10 t173310)
theorem t138569_ok : checkTreeNode 11 72 11 [3,1,0,7,5,0,6,8,2,9] [] [] t138569 = true := by
  dsimp only [t138569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173310_ok]
  decide +kernel
def t138568 : CertTree := (.conflictDup 3 5 7 9)
theorem t138568_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,6,10,2,9] [] [] t138568 = true := by
  decide +kernel
def t138567 : CertTree := (.conflictDup 1 3 8 10)
theorem t138567_ok : checkTreeNode 11 72 11 [3,1,10,7,5,8,6,0,2,9] [] [] t138567 = true := by
  decide +kernel
def t138566 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t138566_ok : checkTreeNode 11 72 11 [3,1,0,7,5,8,6,0,2,9] [10] [] t138566 = true := by
  decide +kernel
def t99845 : CertTree := (.branch false t138634 [(2,t138635),(3,t138636),(5,t138637),(6,t138638)])
theorem t99845_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,0,7,2,6] [] [] t99845 = true := by
  dsimp only [t99845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138634_ok,t138635_ok,t138636_ok,t138637_ok,t138638_ok]
  decide +kernel
def t99844 : CertTree := (.branch false t138630 [(2,t138631),(3,t138632),(5,t138633)])
theorem t99844_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,7,9,2,6] [] [] t99844 = true := by
  dsimp only [t99844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138630_ok,t138631_ok,t138632_ok,t138633_ok]
  decide +kernel
def t99843 : CertTree := (.branch false t138626 [(2,t138627),(3,t138628),(7,t138629)])
theorem t99843_ok : checkTreeNode 11 72 10 [3,1,0,0,5,9,7,0,2,6] [] [] t99843 = true := by
  dsimp only [t99843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138626_ok,t138627_ok,t138628_ok,t138629_ok]
  decide +kernel
def t99842 : CertTree := (.branch false t138622 [(2,t138623),(5,t138624),(7,t138625)])
theorem t99842_ok : checkTreeNode 11 72 10 [3,1,0,9,5,0,7,0,2,6] [] [] t99842 = true := by
  dsimp only [t99842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138622_ok,t138623_ok,t138624_ok,t138625_ok]
  decide +kernel
def t99841 : CertTree := (.advance 1 3 t138621)
theorem t99841_ok : checkTreeNode 11 72 10 [3,1,9,0,5,0,7,0,2,6] [] [] t99841 = true := by
  dsimp only [t99841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138621_ok]
  decide +kernel
def t99840 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99840_ok : checkTreeNode 11 72 10 [3,1,0,0,5,0,7,0,2,6] [9] [] t99840 = true := by
  decide +kernel
def t99839 : CertTree := (.branch false t138617 [(2,t138618),(3,t138619),(6,t138620)])
theorem t99839_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,9,2,6] [] [] t99839 = true := by
  dsimp only [t99839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138617_ok,t138618_ok,t138619_ok,t138620_ok]
  decide +kernel
def t99838 : CertTree := (.branch false t138613 [(2,t138614),(3,t138615),(7,t138616)])
theorem t99838_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,9,0,2,6] [] [] t99838 = true := by
  dsimp only [t99838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138613_ok,t138614_ok,t138615_ok,t138616_ok]
  decide +kernel
def t99837 : CertTree := (.branch false t138609 [(2,t138610),(6,t138611),(7,t138612)])
theorem t99837_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,0,0,2,6] [] [] t99837 = true := by
  dsimp only [t99837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138609_ok,t138610_ok,t138611_ok,t138612_ok]
  decide +kernel
def t99836 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t99836_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,0,0,2,6] [] [] t99836 = true := by
  decide +kernel
def t99835 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t99835_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,0,2,6] [9] [] t99835 = true := by
  decide +kernel
def t99834 : CertTree := (.branch false t138605 [(2,t138606),(5,t138607),(6,t138608)])
theorem t99834_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,0,9,2,6] [] [] t99834 = true := by
  dsimp only [t99834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138605_ok,t138606_ok,t138607_ok,t138608_ok]
  decide +kernel
def t99833 : CertTree := (.branch false t138601 [(2,t138602),(5,t138603),(7,t138604)])
theorem t99833_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,9,0,2,6] [] [] t99833 = true := by
  dsimp only [t99833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138601_ok,t138602_ok,t138603_ok,t138604_ok]
  decide +kernel
def t99832 : CertTree := (.branch false t138597 [(2,t138598),(6,t138599),(7,t138600)])
theorem t99832_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,0,0,2,6] [] [] t99832 = true := by
  dsimp only [t99832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138597_ok,t138598_ok,t138599_ok,t138600_ok]
  decide +kernel
def t99831 : CertTree := (.dual 4 [(1,p 0x5513c63143188),(1,p 0x39ce)] [])
theorem t99831_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,0,0,2,6] [] [] t99831 = true := by
  decide +kernel
def t99830 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99830_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,0,0,2,6] [9] [] t99830 = true := by
  decide +kernel
def t99829 : CertTree := (.branch false t138593 [(2,t138594),(3,t138595),(6,t138596)])
theorem t99829_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,6,2,9] [] [] t99829 = true := by
  dsimp only [t99829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138593_ok,t138594_ok,t138595_ok,t138596_ok]
  decide +kernel
def t99828 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t99828_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,9,6,2,0] [] [] t99828 = true := by
  decide +kernel
def t99827 : CertTree := (.branch false t138589 [(2,t138590),(6,t138591),(9,t138592)])
theorem t99827_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,0,6,2,0] [] [] t99827 = true := by
  dsimp only [t99827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138589_ok,t138590_ok,t138591_ok,t138592_ok]
  decide +kernel
def t99826 : CertTree := (.dual 16 [(1,p 0xa94a48a520a92730939468c41852082902),(2,p 0x15294914a40939c2908),(1,p 0xa94a48a5202908),(3,p 0x5294)] [])
theorem t99826_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,0,6,2,0] [] [] t99826 = true := by
  decide +kernel
def t99825 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t99825_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,0,6,2,0] [9] [] t99825 = true := by
  decide +kernel
def t99824 : CertTree := (.branch false t138585 [(2,t138586),(5,t138587),(6,t138588)])
theorem t99824_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,0,6,2,9] [] [] t99824 = true := by
  dsimp only [t99824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138585_ok,t138586_ok,t138587_ok,t138588_ok]
  decide +kernel
def t99823 : CertTree := (.dual 9999 [(833,p 0xa94a48a520528e4c931439882c518828c2),(834,p 0x2a529229481a318a1c318818c2)] [])
theorem t99823_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,9,6,2,0] [] [] t99823 = true := by
  decide +kernel
def t99822 : CertTree := (.branch false t138581 [(2,t138582),(6,t138583),(9,t138584)])
theorem t99822_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,0,6,2,0] [] [] t99822 = true := by
  dsimp only [t99822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138581_ok,t138582_ok,t138583_ok,t138584_ok]
  decide +kernel
def t99821 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t99821_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,0,6,2,0] [] [] t99821 = true := by
  decide +kernel
def t99820 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t99820_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,0,6,2,0] [9] [] t99820 = true := by
  decide +kernel
def t99819 : CertTree := (.branch false t138577 [(2,t138578),(3,t138579),(7,t138580)])
theorem t99819_ok : checkTreeNode 11 72 10 [3,1,0,0,5,8,6,0,2,7] [] [] t99819 = true := by
  dsimp only [t99819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138577_ok,t138578_ok,t138579_ok,t138580_ok]
  decide +kernel
def t99818 : CertTree := (.branch false t138573 [(2,t138574),(5,t138575),(7,t138576)])
theorem t99818_ok : checkTreeNode 11 72 10 [3,1,0,8,5,0,6,0,2,7] [] [] t99818 = true := by
  dsimp only [t99818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138573_ok,t138574_ok,t138575_ok,t138576_ok]
  decide +kernel
def t99817 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t99817_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,6,9,2,8] [] [] t99817 = true := by
  decide +kernel
def t99816 : CertTree := (.advance 8 10 t138572)
theorem t99816_ok : checkTreeNode 11 72 10 [3,1,0,9,5,7,6,0,2,8] [] [] t99816 = true := by
  dsimp only [t99816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138572_ok]
  decide +kernel
def t99815 : CertTree := (.conflictDup 1 3 8 10)
theorem t99815_ok : checkTreeNode 11 72 10 [3,1,9,0,5,7,6,0,2,8] [] [] t99815 = true := by
  decide +kernel
def t99814 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t99814_ok : checkTreeNode 11 72 10 [3,1,0,0,5,7,6,0,2,8] [9] [] t99814 = true := by
  decide +kernel
def t99813 : CertTree := (.advance 8 10 t138571)
theorem t99813_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,6,9,2,8] [] [] t99813 = true := by
  dsimp only [t99813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138571_ok]
  decide +kernel
def t99812 : CertTree := (.advance 8 10 t138570)
theorem t99812_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,6,0,2,8] [] [] t99812 = true := by
  dsimp only [t99812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138570_ok]
  decide +kernel
def t99811 : CertTree := (.conflictDup 1 3 8 10)
theorem t99811_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,6,0,2,8] [] [] t99811 = true := by
  decide +kernel
def t99810 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t99810_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,6,0,2,8] [9] [] t99810 = true := by
  decide +kernel
def t99809 : CertTree := (.advance 7 9 t138569)
theorem t99809_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,6,8,2,9] [] [] t99809 = true := by
  dsimp only [t99809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138569_ok]
  decide +kernel
def t99808 : CertTree := (.conflictDup 4 6 6 8)
theorem t99808_ok : checkTreeNode 11 72 10 [3,1,0,7,5,9,6,8,2,0] [] [] t99808 = true := by
  decide +kernel
def t99807 : CertTree := (.conflictDup 1 3 7 9)
theorem t99807_ok : checkTreeNode 11 72 10 [3,1,9,7,5,0,6,8,2,0] [] [] t99807 = true := by
  decide +kernel
def t99806 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t99806_ok : checkTreeNode 11 72 10 [3,1,0,7,5,0,6,8,2,0] [9] [] t99806 = true := by
  decide +kernel
def t99805 : CertTree := (.branch false t138566 [(2,t138567),(7,t138568)])
theorem t99805_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,6,0,2,9] [] [] t99805 = true := by
  dsimp only [t99805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138566_ok,t138567_ok,t138568_ok]
  decide +kernel
def t99804 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99804_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,6,9,2,0] [] [] t99804 = true := by
  decide +kernel
def t99803 : CertTree := (.conflictDup 0 3 4 6)
theorem t99803_ok : checkTreeNode 11 72 10 [3,1,9,7,5,8,6,0,2,0] [] [] t99803 = true := by
  decide +kernel
def t99802 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99802_ok : checkTreeNode 11 72 10 [3,1,0,7,5,8,6,0,2,0] [9] [] t99802 = true := by
  decide +kernel
def t99801 : CertTree := (.conflictDup 0 3 8 10)
theorem t99801_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,6,0,2,9] [] [] t99801 = true := by
  decide +kernel
def t99800 : CertTree := (.conflictDup 0 3 7 9)
theorem t99800_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,6,9,2,0] [] [] t99800 = true := by
  decide +kernel
def t99799 : CertTree := (.dual 2 [(1,p 0xa94a4894202908)] [])
theorem t99799_ok : checkTreeNode 11 72 10 [3,1,7,0,5,9,6,0,2,0] [] [] t99799 = true := by
  decide +kernel
def t99798 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t99798_ok : checkTreeNode 11 72 10 [3,1,7,9,5,0,6,0,2,0] [] [] t99798 = true := by
  decide +kernel
def t99797 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t99797_ok : checkTreeNode 11 72 10 [3,1,7,0,5,0,6,0,2,0] [9] [] t99797 = true := by
  decide +kernel
def t61582 : CertTree := (.advance 7 9 t99845)
theorem t61582_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,0,7,2,6] [] [] t61582 = true := by
  dsimp only [t61582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99845_ok]
  decide +kernel
def t61581 : CertTree := (.branch false t99840 [(2,t99841),(3,t99842),(5,t99843),(7,t99844)])
theorem t61581_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,7,0,2,6] [] [] t61581 = true := by
  dsimp only [t61581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99840_ok,t99841_ok,t99842_ok,t99843_ok,t99844_ok]
  decide +kernel
def t61580 : CertTree := (.branch false t99835 [(2,t99836),(3,t99837),(6,t99838),(7,t99839)])
theorem t61580_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,0,0,2,6] [] [] t61580 = true := by
  dsimp only [t61580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99835_ok,t99836_ok,t99837_ok,t99838_ok,t99839_ok]
  decide +kernel
def t61579 : CertTree := (.branch false t99830 [(2,t99831),(5,t99832),(6,t99833),(7,t99834)])
theorem t61579_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,0,0,2,6] [] [] t61579 = true := by
  dsimp only [t61579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99830_ok,t99831_ok,t99832_ok,t99833_ok,t99834_ok]
  decide +kernel
def t61578 : CertTree := (.branch false t99825 [(2,t99826),(3,t99827),(6,t99828),(9,t99829)])
theorem t61578_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,0,6,2,0] [] [] t61578 = true := by
  dsimp only [t61578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99825_ok,t99826_ok,t99827_ok,t99828_ok,t99829_ok]
  decide +kernel
def t61577 : CertTree := (.branch false t99820 [(2,t99821),(5,t99822),(6,t99823),(9,t99824)])
theorem t61577_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,0,6,2,0] [] [] t61577 = true := by
  dsimp only [t61577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99820_ok,t99821_ok,t99822_ok,t99823_ok,t99824_ok]
  decide +kernel
def t61576 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t61576_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,6,8,2,7] [] [] t61576 = true := by
  decide +kernel
def t61575 : CertTree := (.advance 8 10 t99819)
theorem t61575_ok : checkTreeNode 11 72 9 [3,1,0,0,5,8,6,0,2,7] [] [] t61575 = true := by
  dsimp only [t61575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99819_ok]
  decide +kernel
def t61574 : CertTree := (.advance 8 10 t99818)
theorem t61574_ok : checkTreeNode 11 72 9 [3,1,0,8,5,0,6,0,2,7] [] [] t61574 = true := by
  dsimp only [t61574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99818_ok]
  decide +kernel
def t61573 : CertTree := (.conflictDup 1 3 8 10)
theorem t61573_ok : checkTreeNode 11 72 9 [3,1,8,0,5,0,6,0,2,7] [] [] t61573 = true := by
  decide +kernel
def t61572 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t61572_ok : checkTreeNode 11 72 9 [3,1,0,0,5,0,6,0,2,7] [8] [] t61572 = true := by
  decide +kernel
def t61571 : CertTree := (.branch false t99814 [(2,t99815),(3,t99816),(7,t99817)])
theorem t61571_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,6,0,2,8] [] [] t61571 = true := by
  dsimp only [t61571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99814_ok,t99815_ok,t99816_ok,t99817_ok]
  decide +kernel
def t61570 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61570_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,6,8,2,0] [] [] t61570 = true := by
  decide +kernel
def t61569 : CertTree := (.conflictDup 3 5 5 7)
theorem t61569_ok : checkTreeNode 11 72 9 [3,1,0,8,5,7,6,0,2,0] [] [] t61569 = true := by
  decide +kernel
def t61568 : CertTree := (.conflictDup 0 3 4 6)
theorem t61568_ok : checkTreeNode 11 72 9 [3,1,8,0,5,7,6,0,2,0] [] [] t61568 = true := by
  decide +kernel
def t61567 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61567_ok : checkTreeNode 11 72 9 [3,1,0,0,5,7,6,0,2,0] [8] [] t61567 = true := by
  decide +kernel
def t61566 : CertTree := (.branch false t99810 [(2,t99811),(5,t99812),(7,t99813)])
theorem t61566_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,6,0,2,8] [] [] t61566 = true := by
  dsimp only [t61566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99810_ok,t99811_ok,t99812_ok,t99813_ok]
  decide +kernel
def t61565 : CertTree := (.branch false t99806 [(2,t99807),(5,t99808),(9,t99809)])
theorem t61565_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,6,8,2,0] [] [] t61565 = true := by
  dsimp only [t61565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99806_ok,t99807_ok,t99808_ok,t99809_ok]
  decide +kernel
def t61564 : CertTree := (.branch false t99802 [(2,t99803),(7,t99804),(9,t99805)])
theorem t61564_ok : checkTreeNode 11 72 9 [3,1,0,7,5,8,6,0,2,0] [] [] t61564 = true := by
  dsimp only [t61564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99802_ok,t99803_ok,t99804_ok,t99805_ok]
  decide +kernel
def t61563 : CertTree := (.conflictDup 0 3 3 5)
theorem t61563_ok : checkTreeNode 11 72 9 [3,1,8,7,5,0,6,0,2,0] [] [] t61563 = true := by
  decide +kernel
def t61562 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61562_ok : checkTreeNode 11 72 9 [3,1,0,7,5,0,6,0,2,0] [8] [] t61562 = true := by
  decide +kernel
def t61561 : CertTree := (.branch false t99797 [(3,t99798),(5,t99799),(7,t99800),(9,t99801)])
theorem t61561_ok : checkTreeNode 11 72 9 [3,1,7,0,5,0,6,0,2,0] [] [] t61561 = true := by
  dsimp only [t61561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99797_ok,t99798_ok,t99799_ok,t99800_ok,t99801_ok]
  decide +kernel
def t31409 : CertTree := (.advance 8 10 t61582)
theorem t31409_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,7,2,6] [] [] t31409 = true := by
  dsimp only [t31409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61582_ok]
  decide +kernel
def t31408 : CertTree := (.advance 8 10 t61581)
theorem t31408_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,7,0,2,6] [] [] t31408 = true := by
  dsimp only [t31408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61581_ok]
  decide +kernel
def t31407 : CertTree := (.advance 8 10 t61580)
theorem t31407_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,0,0,2,6] [] [] t31407 = true := by
  dsimp only [t31407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61580_ok]
  decide +kernel
def t31406 : CertTree := (.advance 8 10 t61579)
theorem t31406_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,0,0,2,6] [] [] t31406 = true := by
  dsimp only [t31406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61579_ok]
  decide +kernel
def t31405 : CertTree := (.conflictDup 1 3 8 10)
theorem t31405_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,0,0,2,6] [] [] t31405 = true := by
  decide +kernel
def t31404 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t31404_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,0,2,6] [7] [] t31404 = true := by
  decide +kernel
def t31403 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t31403_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,6,2,7] [] [] t31403 = true := by
  decide +kernel
def t31402 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c990628d2c518820c2),(4,p 0xa94a48a52078c628b1c318818c2),(4,p 0xa5282108)] [])
theorem t31402_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,7,6,2,0] [] [] t31402 = true := by
  decide +kernel
def t31401 : CertTree := (.advance 7 9 t61578)
theorem t31401_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,0,6,2,0] [] [] t31401 = true := by
  dsimp only [t31401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61578_ok]
  decide +kernel
def t31400 : CertTree := (.advance 7 9 t61577)
theorem t31400_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,0,6,2,0] [] [] t31400 = true := by
  dsimp only [t31400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61577_ok]
  decide +kernel
def t31399 : CertTree := (.conflictDup 1 3 7 9)
theorem t31399_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,0,6,2,0] [] [] t31399 = true := by
  decide +kernel
def t31398 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t31398_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,0,6,2,0] [7] [] t31398 = true := by
  decide +kernel
def t31397 : CertTree := (.branch false t61572 [(2,t61573),(3,t61574),(5,t61575),(7,t61576)])
theorem t31397_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,6,0,2,7] [] [] t31397 = true := by
  dsimp only [t31397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61572_ok,t61573_ok,t61574_ok,t61575_ok,t61576_ok]
  decide +kernel
def t31396 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c990628d2c518820c2),(4,p 0xa94a48a52078c628b1c318818c2),(4,p 0xa5282108)] [])
theorem t31396_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,6,7,2,0] [] [] t31396 = true := by
  decide +kernel
def t31395 : CertTree := (.branch false t61567 [(2,t61568),(3,t61569),(7,t61570),(9,t61571)])
theorem t31395_ok : checkTreeNode 11 72 8 [3,1,0,0,5,7,6,0,2,0] [] [] t31395 = true := by
  dsimp only [t31395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61567_ok,t61568_ok,t61569_ok,t61570_ok,t61571_ok]
  decide +kernel
def t31394 : CertTree := (.branch false t61562 [(2,t61563),(5,t61564),(7,t61565),(9,t61566)])
theorem t31394_ok : checkTreeNode 11 72 8 [3,1,0,7,5,0,6,0,2,0] [] [] t31394 = true := by
  dsimp only [t31394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61562_ok,t61563_ok,t61564_ok,t61565_ok,t61566_ok]
  decide +kernel
def t31393 : CertTree := (.advance 1 3 t61561)
theorem t31393_ok : checkTreeNode 11 72 8 [3,1,7,0,5,0,6,0,2,0] [] [] t31393 = true := by
  dsimp only [t31393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61561_ok]
  decide +kernel
def t31392 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31392_ok : checkTreeNode 11 72 8 [3,1,0,0,5,0,6,0,2,0] [7] [] t31392 = true := by
  decide +kernel
def t13194 : CertTree := (.dual 4 [(1,p 0xa94a4933c73986962106),(1,p 0x2a52924cf1ce6162108)] [])
theorem t13194_ok : checkTreeNode 11 72 7 [3,1,6,0,0,5,0,0,2,0] [] [] t13194 = true := by
  decide +kernel
def t13193 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t13193_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,0,0,2,0] [6] [] t13193 = true := by
  decide +kernel
def t13192 : CertTree := (.branch false t31404 [(2,t31405),(3,t31406),(5,t31407),(6,t31408),(7,t31409)])
theorem t13192_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,0,0,2,6] [] [] t13192 = true := by
  dsimp only [t13192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31404_ok,t31405_ok,t31406_ok,t31407_ok,t31408_ok,t31409_ok]
  decide +kernel
def t13191 : CertTree := (.branch false t31398 [(2,t31399),(3,t31400),(5,t31401),(6,t31402),(9,t31403)])
theorem t13191_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,0,6,2,0] [] [] t13191 = true := by
  dsimp only [t13191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31398_ok,t31399_ok,t31400_ok,t31401_ok,t31402_ok,t31403_ok]
  decide +kernel
def t13190 : CertTree := (.branch false t31392 [(2,t31393),(3,t31394),(5,t31395),(7,t31396),(9,t31397)])
theorem t13190_ok : checkTreeNode 11 72 7 [3,1,0,0,5,0,6,0,2,0] [] [] t13190 = true := by
  dsimp only [t13190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31392_ok,t31393_ok,t31394_ok,t31395_ok,t31396_ok,t31397_ok]
  decide +kernel
end Pure11L72
