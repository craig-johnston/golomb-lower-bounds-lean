import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206641 : CertTree := (.conflictDup 1 3 8 11)
theorem t206641_ok : checkTreeNode 12 85 15 [1,11,8,0,4,6,7,9,14,3,2] [] [] t206641 = true := by
  decide +kernel
def t206640 : CertTree := (.conflictDup 2 4 5 8)
theorem t206640_ok : checkTreeNode 12 85 15 [1,11,8,14,4,6,7,9,0,3,2] [] [] t206640 = true := by
  decide +kernel
def t206639 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206639_ok : checkTreeNode 12 85 15 [1,11,8,0,4,6,7,9,0,3,2] [14] [] t206639 = true := by
  decide +kernel
def t206638 : CertTree := (.conflictDup 4 7 8 10)
theorem t206638_ok : checkTreeNode 12 85 15 [1,8,0,12,4,6,7,11,14,3,2] [] [] t206638 = true := by
  decide +kernel
def t206637 : CertTree := (.conflictDup 1 3 3 6)
theorem t206637_ok : checkTreeNode 12 85 15 [1,8,14,12,4,6,7,11,0,3,2] [] [] t206637 = true := by
  decide +kernel
def t206636 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206636_ok : checkTreeNode 12 85 15 [1,8,0,12,4,6,7,11,0,3,2] [14] [] t206636 = true := by
  decide +kernel
def t206635 : CertTree := (.conflictDup 4 7 8 10)
theorem t206635_ok : checkTreeNode 12 85 15 [1,8,12,0,4,6,7,11,14,3,2] [] [] t206635 = true := by
  decide +kernel
def t206634 : CertTree := (.conflictDup 3 5 6 8)
theorem t206634_ok : checkTreeNode 12 85 15 [1,8,12,14,4,6,7,11,0,3,2] [] [] t206634 = true := by
  decide +kernel
def t206633 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206633_ok : checkTreeNode 12 85 15 [1,8,12,0,4,6,7,11,0,3,2] [14] [] t206633 = true := by
  decide +kernel
def t206632 : CertTree := (.conflictDup 6 8 8 11)
theorem t206632_ok : checkTreeNode 12 85 15 [1,8,0,11,4,6,7,12,14,3,2] [] [] t206632 = true := by
  decide +kernel
def t206631 : CertTree := (.conflictDup 2 4 5 8)
theorem t206631_ok : checkTreeNode 12 85 15 [1,8,14,11,4,6,7,12,0,3,2] [] [] t206631 = true := by
  decide +kernel
def t206630 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206630_ok : checkTreeNode 12 85 15 [1,8,0,11,4,6,7,12,0,3,2] [14] [] t206630 = true := by
  decide +kernel
def t206629 : CertTree := (.conflictDup 3 6 8 11)
theorem t206629_ok : checkTreeNode 12 85 15 [1,7,0,9,4,6,12,11,14,3,2] [] [] t206629 = true := by
  decide +kernel
def t206628 : CertTree := (.conflictDup 2 4 6 8)
theorem t206628_ok : checkTreeNode 12 85 15 [1,7,14,9,4,6,12,11,0,3,2] [] [] t206628 = true := by
  decide +kernel
def t206627 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206627_ok : checkTreeNode 12 85 15 [1,7,0,9,4,6,12,11,0,3,2] [14] [] t206627 = true := by
  decide +kernel
def t206626 : CertTree := (.conflictDup 3 6 8 11)
theorem t206626_ok : checkTreeNode 12 85 15 [1,7,0,9,4,6,11,12,14,3,2] [] [] t206626 = true := by
  decide +kernel
def t206625 : CertTree := (.conflictDup 2 4 6 8)
theorem t206625_ok : checkTreeNode 12 85 15 [1,7,14,9,4,6,11,12,0,3,2] [] [] t206625 = true := by
  decide +kernel
def t206624 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206624_ok : checkTreeNode 12 85 15 [1,7,0,9,4,6,11,12,0,3,2] [14] [] t206624 = true := by
  decide +kernel
def t197515 : CertTree := (.conflictDup 6 8 8 11)
theorem t197515_ok : checkTreeNode 12 85 14 [1,8,0,12,4,6,11,7,13,3,2] [] [] t197515 = true := by
  decide +kernel
def t197514 : CertTree := (.conflictDup 1 3 4 7)
theorem t197514_ok : checkTreeNode 12 85 14 [1,8,13,12,4,6,11,7,0,3,2] [] [] t197514 = true := by
  decide +kernel
def t197513 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197513_ok : checkTreeNode 12 85 14 [1,8,0,12,4,6,11,7,0,3,2] [13] [] t197513 = true := by
  decide +kernel
def t197512 : CertTree := (.conflictDup 5 7 8 11)
theorem t197512_ok : checkTreeNode 12 85 14 [1,8,0,11,4,6,12,7,13,3,2] [] [] t197512 = true := by
  decide +kernel
def t197511 : CertTree := (.conflictDup 0 3 4 7)
theorem t197511_ok : checkTreeNode 12 85 14 [1,8,13,11,4,6,12,7,0,3,2] [] [] t197511 = true := by
  decide +kernel
def t197510 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197510_ok : checkTreeNode 12 85 14 [1,8,0,11,4,6,12,7,0,3,2] [13] [] t197510 = true := by
  decide +kernel
def t197509 : CertTree := (.conflictDup 3 5 8 10)
theorem t197509_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,0,7,13,3,2] [] [] t197509 = true := by
  decide +kernel
def t197508 : CertTree := (.conflictDup 0 3 6 8)
theorem t197508_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,13,7,0,3,2] [] [] t197508 = true := by
  decide +kernel
def t197507 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197507_ok : checkTreeNode 12 85 14 [1,8,11,12,4,6,0,7,0,3,2] [13] [] t197507 = true := by
  decide +kernel
def t197506 : CertTree := (.branch false t206639 [(3,t206640),(8,t206641)])
theorem t197506_ok : checkTreeNode 12 85 14 [1,11,8,0,4,6,7,9,0,3,2] [] [] t197506 = true := by
  dsimp only [t197506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206639_ok,t206640_ok,t206641_ok]
  decide +kernel
def t197505 : CertTree := (.branch false t206636 [(2,t206637),(8,t206638)])
theorem t197505_ok : checkTreeNode 12 85 14 [1,8,0,12,4,6,7,11,0,3,2] [] [] t197505 = true := by
  dsimp only [t197505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206636_ok,t206637_ok,t206638_ok]
  decide +kernel
def t197504 : CertTree := (.branch false t206633 [(3,t206634),(8,t206635)])
theorem t197504_ok : checkTreeNode 12 85 14 [1,8,12,0,4,6,7,11,0,3,2] [] [] t197504 = true := by
  dsimp only [t197504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206633_ok,t206634_ok,t206635_ok]
  decide +kernel
def t197503 : CertTree := (.branch false t206630 [(2,t206631),(8,t206632)])
theorem t197503_ok : checkTreeNode 12 85 14 [1,8,0,11,4,6,7,12,0,3,2] [] [] t197503 = true := by
  dsimp only [t197503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206630_ok,t206631_ok,t206632_ok]
  decide +kernel
def t197502 : CertTree := (.conflictDup 5 7 8 11)
theorem t197502_ok : checkTreeNode 12 85 14 [1,8,7,0,4,6,12,11,13,3,2] [] [] t197502 = true := by
  decide +kernel
def t197501 : CertTree := (.conflictDup 3 6 6 8)
theorem t197501_ok : checkTreeNode 12 85 14 [1,8,7,13,4,6,12,11,0,3,2] [] [] t197501 = true := by
  decide +kernel
def t197500 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197500_ok : checkTreeNode 12 85 14 [1,8,7,0,4,6,12,11,0,3,2] [13] [] t197500 = true := by
  decide +kernel
def t197499 : CertTree := (.conflictDup 0 3 8 10)
theorem t197499_ok : checkTreeNode 12 85 14 [1,8,7,0,4,6,11,12,13,3,2] [] [] t197499 = true := by
  decide +kernel
def t197498 : CertTree := (.conflictDup 3 6 6 8)
theorem t197498_ok : checkTreeNode 12 85 14 [1,8,7,13,4,6,11,12,0,3,2] [] [] t197498 = true := by
  decide +kernel
def t197497 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197497_ok : checkTreeNode 12 85 14 [1,8,7,0,4,6,11,12,0,3,2] [13] [] t197497 = true := by
  decide +kernel
def t197496 : CertTree := (.conflictDup 3 6 7 10)
theorem t197496_ok : checkTreeNode 12 85 14 [1,7,0,13,4,6,12,9,11,3,2] [] [] t197496 = true := by
  decide +kernel
def t197495 : CertTree := (.conflictDup 1 3 7 9)
theorem t197495_ok : checkTreeNode 12 85 14 [1,7,13,0,4,6,12,9,11,3,2] [] [] t197495 = true := by
  decide +kernel
def t197494 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t197494_ok : checkTreeNode 12 85 14 [1,7,0,0,4,6,12,9,11,3,2] [13] [] t197494 = true := by
  decide +kernel
def t197493 : CertTree := (.conflictDup 3 5 8 10)
theorem t197493_ok : checkTreeNode 12 85 14 [1,7,0,12,4,6,11,9,13,3,2] [] [] t197493 = true := by
  decide +kernel
def t197492 : CertTree := (.conflictDup 1 3 6 8)
theorem t197492_ok : checkTreeNode 12 85 14 [1,7,13,12,4,6,11,9,0,3,2] [] [] t197492 = true := by
  decide +kernel
def t197491 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197491_ok : checkTreeNode 12 85 14 [1,7,0,12,4,6,11,9,0,3,2] [13] [] t197491 = true := by
  decide +kernel
def t197490 : CertTree := (.conflictDup 2 5 7 11)
theorem t197490_ok : checkTreeNode 12 85 14 [1,7,12,11,4,6,0,9,13,3,2] [] [] t197490 = true := by
  decide +kernel
def t197489 : CertTree := (.conflictDup 1 3 5 7)
theorem t197489_ok : checkTreeNode 12 85 14 [1,7,12,11,4,6,13,9,0,3,2] [] [] t197489 = true := by
  decide +kernel
def t197488 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197488_ok : checkTreeNode 12 85 14 [1,7,12,11,4,6,0,9,0,3,2] [13] [] t197488 = true := by
  decide +kernel
def t197487 : CertTree := (.conflictDup 0 3 5 7)
theorem t197487_ok : checkTreeNode 12 85 14 [1,7,11,0,4,6,13,9,12,3,2] [] [] t197487 = true := by
  decide +kernel
def t197486 : CertTree := (.conflictDup 3 5 8 11)
theorem t197486_ok : checkTreeNode 12 85 14 [1,7,11,13,4,6,0,9,12,3,2] [] [] t197486 = true := by
  decide +kernel
def t197485 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t197485_ok : checkTreeNode 12 85 14 [1,7,11,0,4,6,0,9,12,3,2] [13] [] t197485 = true := by
  decide +kernel
def t197484 : CertTree := (.conflictDup 1 3 8 11)
theorem t197484_ok : checkTreeNode 12 85 14 [1,7,11,12,4,6,0,9,13,3,2] [] [] t197484 = true := by
  decide +kernel
def t197483 : CertTree := (.conflictDup 3 6 6 8)
theorem t197483_ok : checkTreeNode 12 85 14 [1,7,11,12,4,6,13,9,0,3,2] [] [] t197483 = true := by
  decide +kernel
def t197482 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197482_ok : checkTreeNode 12 85 14 [1,7,11,12,4,6,0,9,0,3,2] [13] [] t197482 = true := by
  decide +kernel
def t197481 : CertTree := (.conflictDup 3 5 8 10)
theorem t197481_ok : checkTreeNode 12 85 14 [1,7,0,12,4,6,9,11,13,3,2] [] [] t197481 = true := by
  decide +kernel
def t197480 : CertTree := (.conflictDup 1 3 6 8)
theorem t197480_ok : checkTreeNode 12 85 14 [1,7,13,12,4,6,9,11,0,3,2] [] [] t197480 = true := by
  decide +kernel
def t197479 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197479_ok : checkTreeNode 12 85 14 [1,7,0,12,4,6,9,11,0,3,2] [13] [] t197479 = true := by
  decide +kernel
def t197478 : CertTree := (.branch false t206627 [(2,t206628),(8,t206629)])
theorem t197478_ok : checkTreeNode 12 85 14 [1,7,0,9,4,6,12,11,0,3,2] [] [] t197478 = true := by
  dsimp only [t197478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206627_ok,t206628_ok,t206629_ok]
  decide +kernel
def t197477 : CertTree := (.branch false t206624 [(2,t206625),(8,t206626)])
theorem t197477_ok : checkTreeNode 12 85 14 [1,7,0,9,4,6,11,12,0,3,2] [] [] t197477 = true := by
  dsimp only [t197477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206624_ok,t206625_ok,t206626_ok]
  decide +kernel
def t197476 : CertTree := (.conflictDup 5 7 8 11)
theorem t197476_ok : checkTreeNode 12 85 14 [1,7,9,0,4,6,12,11,13,3,2] [] [] t197476 = true := by
  decide +kernel
def t197475 : CertTree := (.conflictDup 3 6 6 8)
theorem t197475_ok : checkTreeNode 12 85 14 [1,7,9,13,4,6,12,11,0,3,2] [] [] t197475 = true := by
  decide +kernel
def t197474 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197474_ok : checkTreeNode 12 85 14 [1,7,9,0,4,6,12,11,0,3,2] [13] [] t197474 = true := by
  decide +kernel
def t197473 : CertTree := (.conflictDup 1 3 8 10)
theorem t197473_ok : checkTreeNode 12 85 14 [1,7,9,11,4,6,0,12,13,3,2] [] [] t197473 = true := by
  decide +kernel
def t197472 : CertTree := (.conflictDup 1 5 5 8)
theorem t197472_ok : checkTreeNode 12 85 14 [1,7,9,11,4,6,13,12,0,3,2] [] [] t197472 = true := by
  decide +kernel
def t197471 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197471_ok : checkTreeNode 12 85 14 [1,7,9,11,4,6,0,12,0,3,2] [13] [] t197471 = true := by
  decide +kernel
def t197470 : CertTree := (.conflictDup 5 7 8 11)
theorem t197470_ok : checkTreeNode 12 85 14 [1,7,9,11,4,6,12,0,13,3,2] [] [] t197470 = true := by
  decide +kernel
def t197469 : CertTree := (.conflictDup 1 5 5 8)
theorem t197469_ok : checkTreeNode 12 85 14 [1,7,9,11,4,6,12,13,0,3,2] [] [] t197469 = true := by
  decide +kernel
def t197468 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t197468_ok : checkTreeNode 12 85 14 [1,7,9,11,4,6,12,0,0,3,2] [13] [] t197468 = true := by
  decide +kernel
def t177825 : CertTree := (.conflictDup 5 7 7 9)
theorem t177825_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,12,7,11,3,2] [] [] t177825 = true := by
  decide +kernel
def t177824 : CertTree := (.conflictDup 3 5 8 11)
theorem t177824_ok : checkTreeNode 12 85 13 [1,8,0,12,4,6,0,7,11,3,2] [] [] t177824 = true := by
  decide +kernel
def t177823 : CertTree := (.conflictDup 0 3 7 10)
theorem t177823_ok : checkTreeNode 12 85 13 [1,8,12,0,4,6,0,7,11,3,2] [] [] t177823 = true := by
  decide +kernel
def t177822 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t177822_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,0,7,11,3,2] [12] [] t177822 = true := by
  decide +kernel
def t177821 : CertTree := (.conflictDup 5 7 8 11)
theorem t177821_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,11,7,12,3,2] [] [] t177821 = true := by
  decide +kernel
def t177820 : CertTree := (.branch false t197513 [(2,t197514),(8,t197515)])
theorem t177820_ok : checkTreeNode 12 85 13 [1,8,0,12,4,6,11,7,0,3,2] [] [] t177820 = true := by
  dsimp only [t177820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197513_ok,t197514_ok,t197515_ok]
  decide +kernel
def t177819 : CertTree := (.conflictDup 0 3 4 7)
theorem t177819_ok : checkTreeNode 12 85 13 [1,8,12,0,4,6,11,7,0,3,2] [] [] t177819 = true := by
  decide +kernel
def t177818 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t177818_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,11,7,0,3,2] [12] [] t177818 = true := by
  decide +kernel
def t177817 : CertTree := (.conflictDup 3 5 8 10)
theorem t177817_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,0,7,12,3,2] [] [] t177817 = true := by
  decide +kernel
def t177816 : CertTree := (.branch false t197510 [(2,t197511),(8,t197512)])
theorem t177816_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,12,7,0,3,2] [] [] t177816 = true := by
  dsimp only [t177816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197510_ok,t197511_ok,t197512_ok]
  decide +kernel
def t177815 : CertTree := (.conflictDup 0 3 3 6)
theorem t177815_ok : checkTreeNode 12 85 13 [1,8,12,11,4,6,0,7,0,3,2] [] [] t177815 = true := by
  decide +kernel
def t177814 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177814_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,0,7,0,3,2] [12] [] t177814 = true := by
  decide +kernel
def t177813 : CertTree := (.conflictDup 1 3 7 9)
theorem t177813_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,0,7,12,3,2] [] [] t177813 = true := by
  decide +kernel
def t177812 : CertTree := (.conflictDup 1 3 6 8)
theorem t177812_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,12,7,0,3,2] [] [] t177812 = true := by
  decide +kernel
def t177811 : CertTree := (.branch false t197507 [(6,t197508),(8,t197509)])
theorem t177811_ok : checkTreeNode 12 85 13 [1,8,11,12,4,6,0,7,0,3,2] [] [] t177811 = true := by
  dsimp only [t177811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197507_ok,t197508_ok,t197509_ok]
  decide +kernel
def t177810 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t177810_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,0,7,0,3,2] [12] [] t177810 = true := by
  decide +kernel
def t177809 : CertTree := (.advance 5 7 t197506)
theorem t177809_ok : checkTreeNode 12 85 13 [1,11,8,0,4,6,7,9,0,3,2] [] [] t177809 = true := by
  dsimp only [t177809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197506_ok]
  decide +kernel
def t177808 : CertTree := (.conflictDup 4 7 8 11)
theorem t177808_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,7,11,12,3,2] [] [] t177808 = true := by
  decide +kernel
def t177807 : CertTree := (.advance 5 7 t197505)
theorem t177807_ok : checkTreeNode 12 85 13 [1,8,0,12,4,6,7,11,0,3,2] [] [] t177807 = true := by
  dsimp only [t177807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197505_ok]
  decide +kernel
def t177806 : CertTree := (.advance 5 7 t197504)
theorem t177806_ok : checkTreeNode 12 85 13 [1,8,12,0,4,6,7,11,0,3,2] [] [] t177806 = true := by
  dsimp only [t177806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197504_ok]
  decide +kernel
def t177805 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t177805_ok : checkTreeNode 12 85 13 [1,8,0,0,4,6,7,11,0,3,2] [12] [] t177805 = true := by
  decide +kernel
def t177804 : CertTree := (.conflictDup 4 7 8 11)
theorem t177804_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,7,0,12,3,2] [] [] t177804 = true := by
  decide +kernel
def t177803 : CertTree := (.advance 5 7 t197503)
theorem t177803_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,7,12,0,3,2] [] [] t177803 = true := by
  dsimp only [t177803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197503_ok]
  decide +kernel
def t177802 : CertTree := (.conflictDup 0 3 3 6)
theorem t177802_ok : checkTreeNode 12 85 13 [1,8,12,11,4,6,7,0,0,3,2] [] [] t177802 = true := by
  decide +kernel
def t177801 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177801_ok : checkTreeNode 12 85 13 [1,8,0,11,4,6,7,0,0,3,2] [12] [] t177801 = true := by
  decide +kernel
def t177800 : CertTree := (.conflictDup 4 7 8 11)
theorem t177800_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,7,0,12,3,2] [] [] t177800 = true := by
  decide +kernel
def t177799 : CertTree := (.conflictDup 1 3 6 8)
theorem t177799_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,7,12,0,3,2] [] [] t177799 = true := by
  decide +kernel
def t177798 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t177798_ok : checkTreeNode 12 85 13 [1,8,11,12,4,6,7,0,0,3,2] [] [] t177798 = true := by
  decide +kernel
def t177797 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t177797_ok : checkTreeNode 12 85 13 [1,8,11,0,4,6,7,0,0,3,2] [12] [] t177797 = true := by
  decide +kernel
def t177796 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t177796_ok : checkTreeNode 12 85 13 [1,0,7,0,4,6,9,12,8,3,2] [] [] t177796 = true := by
  decide +kernel
def t177795 : CertTree := (.conflictDup 2 4 4 7)
theorem t177795_ok : checkTreeNode 12 85 13 [1,0,7,12,4,6,9,0,8,3,2] [] [] t177795 = true := by
  decide +kernel
def t177794 : CertTree := (.conflictDup 0 2 8 11)
theorem t177794_ok : checkTreeNode 12 85 13 [1,12,7,0,4,6,9,0,8,3,2] [] [] t177794 = true := by
  decide +kernel
def t177793 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t177793_ok : checkTreeNode 12 85 13 [1,0,7,0,4,6,9,0,8,3,2] [12] [] t177793 = true := by
  decide +kernel
def t177792 : CertTree := (.conflictDup 1 3 8 10)
theorem t177792_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,0,11,12,3,2] [] [] t177792 = true := by
  decide +kernel
def t177791 : CertTree := (.branch false t197500 [(3,t197501),(8,t197502)])
theorem t177791_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,12,11,0,3,2] [] [] t177791 = true := by
  dsimp only [t177791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197500_ok,t197501_ok,t197502_ok]
  decide +kernel
def t177790 : CertTree := (.conflictDup 0 3 3 5)
theorem t177790_ok : checkTreeNode 12 85 13 [1,8,7,12,4,6,0,11,0,3,2] [] [] t177790 = true := by
  decide +kernel
def t177789 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t177789_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,0,11,0,3,2] [12] [] t177789 = true := by
  decide +kernel
def t177788 : CertTree := (.conflictDup 5 7 8 11)
theorem t177788_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,11,0,12,3,2] [] [] t177788 = true := by
  decide +kernel
def t177787 : CertTree := (.branch false t197497 [(3,t197498),(8,t197499)])
theorem t177787_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,11,12,0,3,2] [] [] t177787 = true := by
  dsimp only [t177787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197497_ok,t197498_ok,t197499_ok]
  decide +kernel
def t177786 : CertTree := (.conflictDup 0 3 3 5)
theorem t177786_ok : checkTreeNode 12 85 13 [1,8,7,12,4,6,11,0,0,3,2] [] [] t177786 = true := by
  decide +kernel
def t177785 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t177785_ok : checkTreeNode 12 85 13 [1,8,7,0,4,6,11,0,0,3,2] [12] [] t177785 = true := by
  decide +kernel
def t177784 : CertTree := (.branch false t197494 [(2,t197495),(3,t197496)])
theorem t177784_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,12,9,11,3,2] [] [] t177784 = true := by
  dsimp only [t177784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197494_ok,t197495_ok,t197496_ok]
  decide +kernel
def t177783 : CertTree := (.conflictDup 3 5 8 11)
theorem t177783_ok : checkTreeNode 12 85 13 [1,7,0,12,4,6,0,9,11,3,2] [] [] t177783 = true := by
  decide +kernel
def t177782 : CertTree := (.conflictDup 0 3 7 9)
theorem t177782_ok : checkTreeNode 12 85 13 [1,7,12,0,4,6,0,9,11,3,2] [] [] t177782 = true := by
  decide +kernel
def t177781 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t177781_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,0,9,11,3,2] [12] [] t177781 = true := by
  decide +kernel
def t177780 : CertTree := (.conflictDup 5 7 8 11)
theorem t177780_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,11,9,12,3,2] [] [] t177780 = true := by
  decide +kernel
def t177779 : CertTree := (.branch false t197491 [(2,t197492),(8,t197493)])
theorem t177779_ok : checkTreeNode 12 85 13 [1,7,0,12,4,6,11,9,0,3,2] [] [] t177779 = true := by
  dsimp only [t177779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197491_ok,t197492_ok,t197493_ok]
  decide +kernel
def t177778 : CertTree := (.conflictDup 0 3 6 8)
theorem t177778_ok : checkTreeNode 12 85 13 [1,7,12,0,4,6,11,9,0,3,2] [] [] t177778 = true := by
  decide +kernel
def t177777 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t177777_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,11,9,0,3,2] [12] [] t177777 = true := by
  decide +kernel
def t177776 : CertTree := (.conflictDup 3 5 8 10)
theorem t177776_ok : checkTreeNode 12 85 13 [1,7,0,11,4,6,0,9,12,3,2] [] [] t177776 = true := by
  decide +kernel
def t177775 : CertTree := (.conflictDup 3 6 6 8)
theorem t177775_ok : checkTreeNode 12 85 13 [1,7,0,11,4,6,12,9,0,3,2] [] [] t177775 = true := by
  decide +kernel
def t177774 : CertTree := (.branch false t197488 [(6,t197489),(8,t197490)])
theorem t177774_ok : checkTreeNode 12 85 13 [1,7,12,11,4,6,0,9,0,3,2] [] [] t177774 = true := by
  dsimp only [t177774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197488_ok,t197489_ok,t197490_ok]
  decide +kernel
def t177773 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177773_ok : checkTreeNode 12 85 13 [1,7,0,11,4,6,0,9,0,3,2] [12] [] t177773 = true := by
  decide +kernel
def t177772 : CertTree := (.branch false t197485 [(3,t197486),(6,t197487)])
theorem t177772_ok : checkTreeNode 12 85 13 [1,7,11,0,4,6,0,9,12,3,2] [] [] t177772 = true := by
  dsimp only [t177772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197485_ok,t197486_ok,t197487_ok]
  decide +kernel
def t177771 : CertTree := (.conflictDup 1 3 5 7)
theorem t177771_ok : checkTreeNode 12 85 13 [1,7,11,0,4,6,12,9,0,3,2] [] [] t177771 = true := by
  decide +kernel
def t177770 : CertTree := (.branch false t197482 [(6,t197483),(8,t197484)])
theorem t177770_ok : checkTreeNode 12 85 13 [1,7,11,12,4,6,0,9,0,3,2] [] [] t177770 = true := by
  dsimp only [t177770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197482_ok,t197483_ok,t197484_ok]
  decide +kernel
def t177769 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t177769_ok : checkTreeNode 12 85 13 [1,7,11,0,4,6,0,9,0,3,2] [12] [] t177769 = true := by
  decide +kernel
def t177768 : CertTree := (.conflictDup 5 7 8 10)
theorem t177768_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,9,11,12,3,2] [] [] t177768 = true := by
  decide +kernel
def t177767 : CertTree := (.branch false t197479 [(2,t197480),(8,t197481)])
theorem t177767_ok : checkTreeNode 12 85 13 [1,7,0,12,4,6,9,11,0,3,2] [] [] t177767 = true := by
  dsimp only [t177767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197479_ok,t197480_ok,t197481_ok]
  decide +kernel
def t177766 : CertTree := (.conflictDup 0 3 6 8)
theorem t177766_ok : checkTreeNode 12 85 13 [1,7,12,0,4,6,9,11,0,3,2] [] [] t177766 = true := by
  decide +kernel
def t177765 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t177765_ok : checkTreeNode 12 85 13 [1,7,0,0,4,6,9,11,0,3,2] [12] [] t177765 = true := by
  decide +kernel
def t177764 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t177764_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,0,11,12,3,2] [] [] t177764 = true := by
  decide +kernel
def t177763 : CertTree := (.advance 3 5 t197478)
theorem t177763_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,12,11,0,3,2] [] [] t177763 = true := by
  dsimp only [t177763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197478_ok]
  decide +kernel
def t177762 : CertTree := (.conflictDup 1 3 3 6)
theorem t177762_ok : checkTreeNode 12 85 13 [1,7,12,9,4,6,0,11,0,3,2] [] [] t177762 = true := by
  decide +kernel
def t177761 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t177761_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,0,11,0,3,2] [12] [] t177761 = true := by
  decide +kernel
def t177760 : CertTree := (.conflictDup 5 7 8 11)
theorem t177760_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,11,0,12,3,2] [] [] t177760 = true := by
  decide +kernel
def t177759 : CertTree := (.advance 3 5 t197477)
theorem t177759_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,11,12,0,3,2] [] [] t177759 = true := by
  dsimp only [t177759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197477_ok]
  decide +kernel
def t177758 : CertTree := (.conflictDup 2 4 4 7)
theorem t177758_ok : checkTreeNode 12 85 13 [1,7,12,9,4,6,11,0,0,3,2] [] [] t177758 = true := by
  decide +kernel
def t177757 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177757_ok : checkTreeNode 12 85 13 [1,7,0,9,4,6,11,0,0,3,2] [12] [] t177757 = true := by
  decide +kernel
def t177756 : CertTree := (.conflictDup 0 3 8 11)
theorem t177756_ok : checkTreeNode 12 85 13 [1,7,9,0,4,6,0,11,12,3,2] [] [] t177756 = true := by
  decide +kernel
def t177755 : CertTree := (.branch false t197474 [(3,t197475),(8,t197476)])
theorem t177755_ok : checkTreeNode 12 85 13 [1,7,9,0,4,6,12,11,0,3,2] [] [] t177755 = true := by
  dsimp only [t177755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197474_ok,t197475_ok,t197476_ok]
  decide +kernel
def t177754 : CertTree := (.conflictDup 1 3 3 5)
theorem t177754_ok : checkTreeNode 12 85 13 [1,7,9,12,4,6,0,11,0,3,2] [] [] t177754 = true := by
  decide +kernel
def t177753 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t177753_ok : checkTreeNode 12 85 13 [1,7,9,0,4,6,0,11,0,3,2] [12] [] t177753 = true := by
  decide +kernel
def t177752 : CertTree := (.conflictDup 0 3 8 11)
theorem t177752_ok : checkTreeNode 12 85 13 [1,7,9,11,4,6,0,0,12,3,2] [] [] t177752 = true := by
  decide +kernel
def t177751 : CertTree := (.branch false t197471 [(6,t197472),(8,t197473)])
theorem t177751_ok : checkTreeNode 12 85 13 [1,7,9,11,4,6,0,12,0,3,2] [] [] t177751 = true := by
  dsimp only [t177751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197471_ok,t197472_ok,t197473_ok]
  decide +kernel
def t177750 : CertTree := (.branch false t197468 [(7,t197469),(8,t197470)])
theorem t177750_ok : checkTreeNode 12 85 13 [1,7,9,11,4,6,12,0,0,3,2] [] [] t177750 = true := by
  dsimp only [t177750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197468_ok,t197469_ok,t197470_ok]
  decide +kernel
def t177749 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t177749_ok : checkTreeNode 12 85 13 [1,7,9,11,4,6,0,0,0,3,2] [12] [] t177749 = true := by
  decide +kernel
def t144943 : CertTree := (.conflictDup 5 7 8 10)
theorem t144943_ok : checkTreeNode 12 85 12 [1,0,9,0,4,6,8,7,11,3,2] [] [] t144943 = true := by
  decide +kernel
def t144942 : CertTree := (.conflictDup 3 5 6 8)
theorem t144942_ok : checkTreeNode 12 85 12 [1,0,9,11,4,6,8,7,0,3,2] [] [] t144942 = true := by
  decide +kernel
def t144941 : CertTree := (.conflictDup 0 3 5 8)
theorem t144941_ok : checkTreeNode 12 85 12 [1,11,9,0,4,6,8,7,0,3,2] [] [] t144941 = true := by
  decide +kernel
def t144940 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t144940_ok : checkTreeNode 12 85 12 [1,0,9,0,4,6,8,7,0,3,2] [11] [] t144940 = true := by
  decide +kernel
def t144939 : CertTree := (.conflictDup 6 8 8 11)
theorem t144939_ok : checkTreeNode 12 85 12 [1,0,8,0,4,6,9,7,11,3,2] [] [] t144939 = true := by
  decide +kernel
def t144938 : CertTree := (.conflictDup 3 5 5 7)
theorem t144938_ok : checkTreeNode 12 85 12 [1,0,8,11,4,6,9,7,0,3,2] [] [] t144938 = true := by
  decide +kernel
def t144937 : CertTree := (.conflictDup 1 3 4 7)
theorem t144937_ok : checkTreeNode 12 85 12 [1,11,8,0,4,6,9,7,0,3,2] [] [] t144937 = true := by
  decide +kernel
def t144936 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t144936_ok : checkTreeNode 12 85 12 [1,0,8,0,4,6,9,7,0,3,2] [11] [] t144936 = true := by
  decide +kernel
def t144935 : CertTree := (.branch false t177822 [(2,t177823),(3,t177824),(6,t177825)])
theorem t144935_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,0,7,11,3,2] [] [] t144935 = true := by
  dsimp only [t144935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177822_ok,t177823_ok,t177824_ok,t177825_ok]
  decide +kernel
def t144934 : CertTree := (.branch false t177818 [(2,t177819),(3,t177820),(8,t177821)])
theorem t144934_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,11,7,0,3,2] [] [] t144934 = true := by
  dsimp only [t144934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177818_ok,t177819_ok,t177820_ok,t177821_ok]
  decide +kernel
def t144933 : CertTree := (.branch false t177814 [(2,t177815),(6,t177816),(8,t177817)])
theorem t144933_ok : checkTreeNode 12 85 12 [1,8,0,11,4,6,0,7,0,3,2] [] [] t144933 = true := by
  dsimp only [t144933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177814_ok,t177815_ok,t177816_ok,t177817_ok]
  decide +kernel
def t144932 : CertTree := (.branch false t177810 [(3,t177811),(6,t177812),(8,t177813)])
theorem t144932_ok : checkTreeNode 12 85 12 [1,8,11,0,4,6,0,7,0,3,2] [] [] t144932 = true := by
  dsimp only [t144932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177810_ok,t177811_ok,t177812_ok,t177813_ok]
  decide +kernel
def t144931 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t144931_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,0,7,0,3,2] [11] [] t144931 = true := by
  decide +kernel
def t144930 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t144930_ok : checkTreeNode 12 85 12 [1,0,9,0,4,6,7,8,11,3,2] [] [] t144930 = true := by
  decide +kernel
def t144929 : CertTree := (.conflictDup 3 5 6 8)
theorem t144929_ok : checkTreeNode 12 85 12 [1,0,9,11,4,6,7,8,0,3,2] [] [] t144929 = true := by
  decide +kernel
def t144928 : CertTree := (.conflictDup 0 3 5 8)
theorem t144928_ok : checkTreeNode 12 85 12 [1,11,9,0,4,6,7,8,0,3,2] [] [] t144928 = true := by
  decide +kernel
def t144927 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t144927_ok : checkTreeNode 12 85 12 [1,0,9,0,4,6,7,8,0,3,2] [11] [] t144927 = true := by
  decide +kernel
def t144926 : CertTree := (.conflictDup 6 8 8 11)
theorem t144926_ok : checkTreeNode 12 85 12 [1,0,8,0,4,6,7,9,11,3,2] [] [] t144926 = true := by
  decide +kernel
def t144925 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t144925_ok : checkTreeNode 12 85 12 [1,0,8,11,4,6,7,9,0,3,2] [] [] t144925 = true := by
  decide +kernel
def t144924 : CertTree := (.advance 0 2 t177809)
theorem t144924_ok : checkTreeNode 12 85 12 [1,11,8,0,4,6,7,9,0,3,2] [] [] t144924 = true := by
  dsimp only [t144924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177809_ok]
  decide +kernel
def t144923 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t144923_ok : checkTreeNode 12 85 12 [1,0,8,0,4,6,7,9,0,3,2] [11] [] t144923 = true := by
  decide +kernel
def t144922 : CertTree := (.dual 4 [(1,p 0x890838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t144922_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,7,0,11,3,2] [] [] t144922 = true := by
  decide +kernel
def t144921 : CertTree := (.branch false t177805 [(2,t177806),(3,t177807),(8,t177808)])
theorem t144921_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,7,11,0,3,2] [] [] t144921 = true := by
  dsimp only [t144921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177805_ok,t177806_ok,t177807_ok,t177808_ok]
  decide +kernel
def t144920 : CertTree := (.branch false t177801 [(2,t177802),(7,t177803),(8,t177804)])
theorem t144920_ok : checkTreeNode 12 85 12 [1,8,0,11,4,6,7,0,0,3,2] [] [] t144920 = true := by
  dsimp only [t144920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177801_ok,t177802_ok,t177803_ok,t177804_ok]
  decide +kernel
def t144919 : CertTree := (.branch false t177797 [(3,t177798),(7,t177799),(8,t177800)])
theorem t144919_ok : checkTreeNode 12 85 12 [1,8,11,0,4,6,7,0,0,3,2] [] [] t144919 = true := by
  dsimp only [t144919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177797_ok,t177798_ok,t177799_ok,t177800_ok]
  decide +kernel
def t144918 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t144918_ok : checkTreeNode 12 85 12 [1,8,0,0,4,6,7,0,0,3,2] [11] [] t144918 = true := by
  decide +kernel
def t144917 : CertTree := (.branch false t177793 [(1,t177794),(3,t177795),(7,t177796)])
theorem t144917_ok : checkTreeNode 12 85 12 [1,0,7,0,4,6,9,0,8,3,2] [] [] t144917 = true := by
  dsimp only [t144917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177793_ok,t177794_ok,t177795_ok,t177796_ok]
  decide +kernel
def t144916 : CertTree := (.conflictDup 4 7 7 9)
theorem t144916_ok : checkTreeNode 12 85 12 [1,0,7,0,4,6,9,8,11,3,2] [] [] t144916 = true := by
  decide +kernel
def t144915 : CertTree := (.conflictDup 3 5 5 7)
theorem t144915_ok : checkTreeNode 12 85 12 [1,0,7,11,4,6,9,8,0,3,2] [] [] t144915 = true := by
  decide +kernel
def t144914 : CertTree := (.conflictDup 0 3 4 7)
theorem t144914_ok : checkTreeNode 12 85 12 [1,11,7,0,4,6,9,8,0,3,2] [] [] t144914 = true := by
  decide +kernel
def t144913 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t144913_ok : checkTreeNode 12 85 12 [1,0,7,0,4,6,9,8,0,3,2] [11] [] t144913 = true := by
  decide +kernel
def t144912 : CertTree := (.conflictDup 5 7 8 10)
theorem t144912_ok : checkTreeNode 12 85 12 [1,0,7,0,4,6,8,9,11,3,2] [] [] t144912 = true := by
  decide +kernel
def t144911 : CertTree := (.conflictDup 2 4 4 7)
theorem t144911_ok : checkTreeNode 12 85 12 [1,0,7,11,4,6,8,9,0,3,2] [] [] t144911 = true := by
  decide +kernel
def t144910 : CertTree := (.conflictDup 1 3 4 7)
theorem t144910_ok : checkTreeNode 12 85 12 [1,11,7,0,4,6,8,9,0,3,2] [] [] t144910 = true := by
  decide +kernel
def t144909 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t144909_ok : checkTreeNode 12 85 12 [1,0,7,0,4,6,8,9,0,3,2] [11] [] t144909 = true := by
  decide +kernel
def t144908 : CertTree := (.conflictDup 0 3 8 11)
theorem t144908_ok : checkTreeNode 12 85 12 [1,8,7,0,4,6,0,0,11,3,2] [] [] t144908 = true := by
  decide +kernel
def t144907 : CertTree := (.branch false t177789 [(3,t177790),(6,t177791),(8,t177792)])
theorem t144907_ok : checkTreeNode 12 85 12 [1,8,7,0,4,6,0,11,0,3,2] [] [] t144907 = true := by
  dsimp only [t144907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177789_ok,t177790_ok,t177791_ok,t177792_ok]
  decide +kernel
def t144906 : CertTree := (.branch false t177785 [(3,t177786),(7,t177787),(8,t177788)])
theorem t144906_ok : checkTreeNode 12 85 12 [1,8,7,0,4,6,11,0,0,3,2] [] [] t144906 = true := by
  dsimp only [t144906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177785_ok,t177786_ok,t177787_ok,t177788_ok]
  decide +kernel
def t144905 : CertTree := (.conflictDup 1 3 3 5)
theorem t144905_ok : checkTreeNode 12 85 12 [1,8,7,11,4,6,0,0,0,3,2] [] [] t144905 = true := by
  decide +kernel
def t144904 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t144904_ok : checkTreeNode 12 85 12 [1,8,7,0,4,6,0,0,0,3,2] [11] [] t144904 = true := by
  decide +kernel
def t144903 : CertTree := (.branch false t177781 [(2,t177782),(3,t177783),(6,t177784)])
theorem t144903_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,0,9,11,3,2] [] [] t144903 = true := by
  dsimp only [t144903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177781_ok,t177782_ok,t177783_ok,t177784_ok]
  decide +kernel
def t144902 : CertTree := (.branch false t177777 [(2,t177778),(3,t177779),(8,t177780)])
theorem t144902_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,11,9,0,3,2] [] [] t144902 = true := by
  dsimp only [t144902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177777_ok,t177778_ok,t177779_ok,t177780_ok]
  decide +kernel
def t144901 : CertTree := (.branch false t177773 [(2,t177774),(6,t177775),(8,t177776)])
theorem t144901_ok : checkTreeNode 12 85 12 [1,7,0,11,4,6,0,9,0,3,2] [] [] t144901 = true := by
  dsimp only [t144901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177773_ok,t177774_ok,t177775_ok,t177776_ok]
  decide +kernel
def t144900 : CertTree := (.branch false t177769 [(3,t177770),(6,t177771),(8,t177772)])
theorem t144900_ok : checkTreeNode 12 85 12 [1,7,11,0,4,6,0,9,0,3,2] [] [] t144900 = true := by
  dsimp only [t144900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177769_ok,t177770_ok,t177771_ok,t177772_ok]
  decide +kernel
def t144899 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t144899_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,0,9,0,3,2] [11] [] t144899 = true := by
  decide +kernel
def t144898 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t144898_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,9,0,11,3,2] [] [] t144898 = true := by
  decide +kernel
def t144897 : CertTree := (.branch false t177765 [(2,t177766),(3,t177767),(8,t177768)])
theorem t144897_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,9,11,0,3,2] [] [] t144897 = true := by
  dsimp only [t144897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177765_ok,t177766_ok,t177767_ok,t177768_ok]
  decide +kernel
def t144896 : CertTree := (.conflictDup 3 5 5 7)
theorem t144896_ok : checkTreeNode 12 85 12 [1,7,0,11,4,6,9,0,0,3,2] [] [] t144896 = true := by
  decide +kernel
def t144895 : CertTree := (.conflictDup 0 3 4 7)
theorem t144895_ok : checkTreeNode 12 85 12 [1,7,11,0,4,6,9,0,0,3,2] [] [] t144895 = true := by
  decide +kernel
def t144894 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t144894_ok : checkTreeNode 12 85 12 [1,7,0,0,4,6,9,0,0,3,2] [11] [] t144894 = true := by
  decide +kernel
def t144893 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t144893_ok : checkTreeNode 12 85 12 [1,7,0,9,4,6,0,0,11,3,2] [] [] t144893 = true := by
  decide +kernel
def t144892 : CertTree := (.branch false t177761 [(2,t177762),(6,t177763),(8,t177764)])
theorem t144892_ok : checkTreeNode 12 85 12 [1,7,0,9,4,6,0,11,0,3,2] [] [] t144892 = true := by
  dsimp only [t144892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177761_ok,t177762_ok,t177763_ok,t177764_ok]
  decide +kernel
def t144891 : CertTree := (.branch false t177757 [(2,t177758),(7,t177759),(8,t177760)])
theorem t144891_ok : checkTreeNode 12 85 12 [1,7,0,9,4,6,11,0,0,3,2] [] [] t144891 = true := by
  dsimp only [t144891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177757_ok,t177758_ok,t177759_ok,t177760_ok]
  decide +kernel
def t144890 : CertTree := (.conflictDup 0 3 3 6)
theorem t144890_ok : checkTreeNode 12 85 12 [1,7,11,9,4,6,0,0,0,3,2] [] [] t144890 = true := by
  decide +kernel
def t144889 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t144889_ok : checkTreeNode 12 85 12 [1,7,0,9,4,6,0,0,0,3,2] [11] [] t144889 = true := by
  decide +kernel
def t144888 : CertTree := (.conflictDup 1 3 8 11)
theorem t144888_ok : checkTreeNode 12 85 12 [1,7,9,0,4,6,0,0,11,3,2] [] [] t144888 = true := by
  decide +kernel
def t144887 : CertTree := (.branch false t177753 [(3,t177754),(6,t177755),(8,t177756)])
theorem t144887_ok : checkTreeNode 12 85 12 [1,7,9,0,4,6,0,11,0,3,2] [] [] t144887 = true := by
  dsimp only [t144887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177753_ok,t177754_ok,t177755_ok,t177756_ok]
  decide +kernel
def t144886 : CertTree := (.conflictDup 0 3 5 7)
theorem t144886_ok : checkTreeNode 12 85 12 [1,7,9,0,4,6,11,0,0,3,2] [] [] t144886 = true := by
  decide +kernel
def t144885 : CertTree := (.branch false t177749 [(6,t177750),(7,t177751),(8,t177752)])
theorem t144885_ok : checkTreeNode 12 85 12 [1,7,9,11,4,6,0,0,0,3,2] [] [] t144885 = true := by
  dsimp only [t144885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177749_ok,t177750_ok,t177751_ok,t177752_ok]
  decide +kernel
def t144884 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t144884_ok : checkTreeNode 12 85 12 [1,7,9,0,4,6,0,0,0,3,2] [11] [] t144884 = true := by
  decide +kernel
def t105668 : CertTree := (.branch false t144940 [(1,t144941),(3,t144942),(8,t144943)])
theorem t105668_ok : checkTreeNode 12 85 11 [1,0,9,0,4,6,8,7,0,3,2] [] [] t105668 = true := by
  dsimp only [t105668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144940_ok,t144941_ok,t144942_ok,t144943_ok]
  decide +kernel
def t105667 : CertTree := (.branch false t144936 [(1,t144937),(3,t144938),(8,t144939)])
theorem t105667_ok : checkTreeNode 12 85 11 [1,0,8,0,4,6,9,7,0,3,2] [] [] t105667 = true := by
  dsimp only [t105667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144936_ok,t144937_ok,t144938_ok,t144939_ok]
  decide +kernel
def t105666 : CertTree := (.branch false t144931 [(2,t144932),(3,t144933),(6,t144934),(8,t144935)])
theorem t105666_ok : checkTreeNode 12 85 11 [1,8,0,0,4,6,0,7,0,3,2] [] [] t105666 = true := by
  dsimp only [t105666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144931_ok,t144932_ok,t144933_ok,t144934_ok,t144935_ok]
  decide +kernel
def t105665 : CertTree := (.branch false t144927 [(1,t144928),(3,t144929),(8,t144930)])
theorem t105665_ok : checkTreeNode 12 85 11 [1,0,9,0,4,6,7,8,0,3,2] [] [] t105665 = true := by
  dsimp only [t105665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144927_ok,t144928_ok,t144929_ok,t144930_ok]
  decide +kernel
def t105664 : CertTree := (.branch false t144923 [(1,t144924),(3,t144925),(8,t144926)])
theorem t105664_ok : checkTreeNode 12 85 11 [1,0,8,0,4,6,7,9,0,3,2] [] [] t105664 = true := by
  dsimp only [t105664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144923_ok,t144924_ok,t144925_ok,t144926_ok]
  decide +kernel
def t105663 : CertTree := (.branch false t144918 [(2,t144919),(3,t144920),(7,t144921),(8,t144922)])
theorem t105663_ok : checkTreeNode 12 85 11 [1,8,0,0,4,6,7,0,0,3,2] [] [] t105663 = true := by
  dsimp only [t105663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144918_ok,t144919_ok,t144920_ok,t144921_ok,t144922_ok]
  decide +kernel
def t105662 : CertTree := (.advance 8 10 t144917)
theorem t105662_ok : checkTreeNode 12 85 11 [1,0,7,0,4,6,9,0,8,3,2] [] [] t105662 = true := by
  dsimp only [t105662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144917_ok]
  decide +kernel
def t105661 : CertTree := (.branch false t144913 [(1,t144914),(3,t144915),(8,t144916)])
theorem t105661_ok : checkTreeNode 12 85 11 [1,0,7,0,4,6,9,8,0,3,2] [] [] t105661 = true := by
  dsimp only [t105661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144913_ok,t144914_ok,t144915_ok,t144916_ok]
  decide +kernel
def t105660 : CertTree := (.branch false t144909 [(1,t144910),(3,t144911),(8,t144912)])
theorem t105660_ok : checkTreeNode 12 85 11 [1,0,7,0,4,6,8,9,0,3,2] [] [] t105660 = true := by
  dsimp only [t105660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144909_ok,t144910_ok,t144911_ok,t144912_ok]
  decide +kernel
def t105659 : CertTree := (.branch false t144904 [(3,t144905),(6,t144906),(7,t144907),(8,t144908)])
theorem t105659_ok : checkTreeNode 12 85 11 [1,8,7,0,4,6,0,0,0,3,2] [] [] t105659 = true := by
  dsimp only [t105659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144904_ok,t144905_ok,t144906_ok,t144907_ok,t144908_ok]
  decide +kernel
def t105658 : CertTree := (.branch false t144899 [(2,t144900),(3,t144901),(6,t144902),(8,t144903)])
theorem t105658_ok : checkTreeNode 12 85 11 [1,7,0,0,4,6,0,9,0,3,2] [] [] t105658 = true := by
  dsimp only [t105658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144899_ok,t144900_ok,t144901_ok,t144902_ok,t144903_ok]
  decide +kernel
def t105657 : CertTree := (.branch false t144894 [(2,t144895),(3,t144896),(7,t144897),(8,t144898)])
theorem t105657_ok : checkTreeNode 12 85 11 [1,7,0,0,4,6,9,0,0,3,2] [] [] t105657 = true := by
  dsimp only [t105657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144894_ok,t144895_ok,t144896_ok,t144897_ok,t144898_ok]
  decide +kernel
def t105656 : CertTree := (.branch false t144889 [(2,t144890),(6,t144891),(7,t144892),(8,t144893)])
theorem t105656_ok : checkTreeNode 12 85 11 [1,7,0,9,4,6,0,0,0,3,2] [] [] t105656 = true := by
  dsimp only [t105656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144889_ok,t144890_ok,t144891_ok,t144892_ok,t144893_ok]
  decide +kernel
def t105655 : CertTree := (.branch false t144884 [(3,t144885),(6,t144886),(7,t144887),(8,t144888)])
theorem t105655_ok : checkTreeNode 12 85 11 [1,7,9,0,4,6,0,0,0,3,2] [] [] t105655 = true := by
  dsimp only [t105655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144884_ok,t144885_ok,t144886_ok,t144887_ok,t144888_ok]
  decide +kernel
def t67835 : CertTree := (.conflictDup 5 7 8 11)
theorem t67835_ok : checkTreeNode 12 85 10 [1,0,0,0,4,6,8,7,9,3,2] [] [] t67835 = true := by
  decide +kernel
def t67834 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t67834_ok : checkTreeNode 12 85 10 [1,0,0,9,4,6,8,7,0,3,2] [] [] t67834 = true := by
  decide +kernel
def t67833 : CertTree := (.advance 4 6 t105668)
theorem t67833_ok : checkTreeNode 12 85 10 [1,0,9,0,4,6,8,7,0,3,2] [] [] t67833 = true := by
  dsimp only [t67833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105668_ok]
  decide +kernel
def t67832 : CertTree := (.conflictDup 0 2 4 6)
theorem t67832_ok : checkTreeNode 12 85 10 [1,9,0,0,4,6,8,7,0,3,2] [] [] t67832 = true := by
  decide +kernel
def t67831 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t67831_ok : checkTreeNode 12 85 10 [1,0,0,0,4,6,8,7,0,3,2] [9] [] t67831 = true := by
  decide +kernel
def t67830 : CertTree := (.conflictDup 3 5 8 10)
theorem t67830_ok : checkTreeNode 12 85 10 [1,0,0,8,4,6,0,7,9,3,2] [] [] t67830 = true := by
  decide +kernel
def t67829 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t67829_ok : checkTreeNode 12 85 10 [1,0,0,8,4,6,9,7,0,3,2] [] [] t67829 = true := by
  decide +kernel
def t67828 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67828_ok : checkTreeNode 12 85 10 [1,0,9,8,4,6,0,7,0,3,2] [] [] t67828 = true := by
  decide +kernel
def t67827 : CertTree := (.conflictDup 0 2 4 6)
theorem t67827_ok : checkTreeNode 12 85 10 [1,9,0,8,4,6,0,7,0,3,2] [] [] t67827 = true := by
  decide +kernel
def t67826 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67826_ok : checkTreeNode 12 85 10 [1,0,0,8,4,6,0,7,0,3,2] [9] [] t67826 = true := by
  decide +kernel
def t67825 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t67825_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,0,7,9,3,2] [] [] t67825 = true := by
  decide +kernel
def t67824 : CertTree := (.advance 4 6 t105667)
theorem t67824_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,9,7,0,3,2] [] [] t67824 = true := by
  dsimp only [t67824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105667_ok]
  decide +kernel
def t67823 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67823_ok : checkTreeNode 12 85 10 [1,0,8,9,4,6,0,7,0,3,2] [] [] t67823 = true := by
  decide +kernel
def t67822 : CertTree := (.conflictDup 0 2 4 6)
theorem t67822_ok : checkTreeNode 12 85 10 [1,9,8,0,4,6,0,7,0,3,2] [] [] t67822 = true := by
  decide +kernel
def t67821 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67821_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,0,7,0,3,2] [9] [] t67821 = true := by
  decide +kernel
def t67820 : CertTree := (.advance 4 6 t105666)
theorem t67820_ok : checkTreeNode 12 85 10 [1,8,0,0,4,6,0,7,0,3,2] [] [] t67820 = true := by
  dsimp only [t67820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105666_ok]
  decide +kernel
def t67819 : CertTree := (.conflictDup 4 7 7 9)
theorem t67819_ok : checkTreeNode 12 85 10 [1,0,0,0,4,6,7,8,9,3,2] [] [] t67819 = true := by
  decide +kernel
def t67818 : CertTree := (.conflictDup 3 5 5 7)
theorem t67818_ok : checkTreeNode 12 85 10 [1,0,0,9,4,6,7,8,0,3,2] [] [] t67818 = true := by
  decide +kernel
def t67817 : CertTree := (.advance 4 6 t105665)
theorem t67817_ok : checkTreeNode 12 85 10 [1,0,9,0,4,6,7,8,0,3,2] [] [] t67817 = true := by
  dsimp only [t67817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105665_ok]
  decide +kernel
def t67816 : CertTree := (.conflictDup 0 2 4 6)
theorem t67816_ok : checkTreeNode 12 85 10 [1,9,0,0,4,6,7,8,0,3,2] [] [] t67816 = true := by
  decide +kernel
def t67815 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t67815_ok : checkTreeNode 12 85 10 [1,0,0,0,4,6,7,8,0,3,2] [9] [] t67815 = true := by
  decide +kernel
def t67814 : CertTree := (.dual 10005 [(417,p 0x2e5a0e2d061682911c831a3082),(277,p 0x10840d10830a1082),(2639,p 0x421010840a1082)] [])
theorem t67814_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,7,0,9,3,2] [] [] t67814 = true := by
  decide +kernel
def t67813 : CertTree := (.advance 4 6 t105664)
theorem t67813_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,7,9,0,3,2] [] [] t67813 = true := by
  dsimp only [t67813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105664_ok]
  decide +kernel
def t67812 : CertTree := (.conflictDup 3 5 5 7)
theorem t67812_ok : checkTreeNode 12 85 10 [1,0,8,9,4,6,7,0,0,3,2] [] [] t67812 = true := by
  decide +kernel
def t67811 : CertTree := (.conflictDup 1 3 4 7)
theorem t67811_ok : checkTreeNode 12 85 10 [1,9,8,0,4,6,7,0,0,3,2] [] [] t67811 = true := by
  decide +kernel
def t67810 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67810_ok : checkTreeNode 12 85 10 [1,0,8,0,4,6,7,0,0,3,2] [9] [] t67810 = true := by
  decide +kernel
def t67809 : CertTree := (.advance 4 6 t105663)
theorem t67809_ok : checkTreeNode 12 85 10 [1,8,0,0,4,6,7,0,0,3,2] [] [] t67809 = true := by
  dsimp only [t67809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105663_ok]
  decide +kernel
def t67808 : CertTree := (.conflictDup 3 6 7 9)
theorem t67808_ok : checkTreeNode 12 85 10 [1,0,0,7,4,6,0,8,9,3,2] [] [] t67808 = true := by
  decide +kernel
def t67807 : CertTree := (.conflictDup 3 6 6 8)
theorem t67807_ok : checkTreeNode 12 85 10 [1,0,0,7,4,6,9,8,0,3,2] [] [] t67807 = true := by
  decide +kernel
def t67806 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67806_ok : checkTreeNode 12 85 10 [1,0,9,7,4,6,0,8,0,3,2] [] [] t67806 = true := by
  decide +kernel
def t67805 : CertTree := (.conflictDup 0 2 4 6)
theorem t67805_ok : checkTreeNode 12 85 10 [1,9,0,7,4,6,0,8,0,3,2] [] [] t67805 = true := by
  decide +kernel
def t67804 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t67804_ok : checkTreeNode 12 85 10 [1,0,0,7,4,6,0,8,0,3,2] [9] [] t67804 = true := by
  decide +kernel
def t67803 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t67803_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,0,9,8,3,2] [] [] t67803 = true := by
  decide +kernel
def t67802 : CertTree := (.advance 4 6 t105662)
theorem t67802_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,9,0,8,3,2] [] [] t67802 = true := by
  dsimp only [t67802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105662_ok]
  decide +kernel
def t67801 : CertTree := (.conflictDup 3 5 8 11)
theorem t67801_ok : checkTreeNode 12 85 10 [1,0,7,9,4,6,0,0,8,3,2] [] [] t67801 = true := by
  decide +kernel
def t67800 : CertTree := (.conflictDup 0 2 4 6)
theorem t67800_ok : checkTreeNode 12 85 10 [1,9,7,0,4,6,0,0,8,3,2] [] [] t67800 = true := by
  decide +kernel
def t67799 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t67799_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,0,0,8,3,2] [9] [] t67799 = true := by
  decide +kernel
def t67798 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t67798_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,0,8,9,3,2] [] [] t67798 = true := by
  decide +kernel
def t67797 : CertTree := (.advance 4 6 t105661)
theorem t67797_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,9,8,0,3,2] [] [] t67797 = true := by
  dsimp only [t67797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105661_ok]
  decide +kernel
def t67796 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67796_ok : checkTreeNode 12 85 10 [1,0,7,9,4,6,0,8,0,3,2] [] [] t67796 = true := by
  decide +kernel
def t67795 : CertTree := (.conflictDup 0 2 4 6)
theorem t67795_ok : checkTreeNode 12 85 10 [1,9,7,0,4,6,0,8,0,3,2] [] [] t67795 = true := by
  decide +kernel
def t67794 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67794_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,0,8,0,3,2] [9] [] t67794 = true := by
  decide +kernel
def t67793 : CertTree := (.conflictDup 5 7 8 11)
theorem t67793_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,8,0,9,3,2] [] [] t67793 = true := by
  decide +kernel
def t67792 : CertTree := (.advance 4 6 t105660)
theorem t67792_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,8,9,0,3,2] [] [] t67792 = true := by
  dsimp only [t67792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105660_ok]
  decide +kernel
def t67791 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t67791_ok : checkTreeNode 12 85 10 [1,0,7,9,4,6,8,0,0,3,2] [] [] t67791 = true := by
  decide +kernel
def t67790 : CertTree := (.conflictDup 0 2 4 6)
theorem t67790_ok : checkTreeNode 12 85 10 [1,9,7,0,4,6,8,0,0,3,2] [] [] t67790 = true := by
  decide +kernel
def t67789 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67789_ok : checkTreeNode 12 85 10 [1,0,7,0,4,6,8,0,0,3,2] [9] [] t67789 = true := by
  decide +kernel
def t67788 : CertTree := (.advance 4 6 t105659)
theorem t67788_ok : checkTreeNode 12 85 10 [1,8,7,0,4,6,0,0,0,3,2] [] [] t67788 = true := by
  dsimp only [t67788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105659_ok]
  decide +kernel
def t67787 : CertTree := (.dual 2 [(1,p 0x111ce71618c6),(1,p 0x44739c18c6)] [])
theorem t67787_ok : checkTreeNode 12 85 10 [1,7,0,0,4,6,0,0,9,3,2] [] [] t67787 = true := by
  decide +kernel
def t67786 : CertTree := (.advance 4 6 t105658)
theorem t67786_ok : checkTreeNode 12 85 10 [1,7,0,0,4,6,0,9,0,3,2] [] [] t67786 = true := by
  dsimp only [t67786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105658_ok]
  decide +kernel
def t67785 : CertTree := (.advance 4 6 t105657)
theorem t67785_ok : checkTreeNode 12 85 10 [1,7,0,0,4,6,9,0,0,3,2] [] [] t67785 = true := by
  dsimp only [t67785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105657_ok]
  decide +kernel
def t67784 : CertTree := (.advance 4 6 t105656)
theorem t67784_ok : checkTreeNode 12 85 10 [1,7,0,9,4,6,0,0,0,3,2] [] [] t67784 = true := by
  dsimp only [t67784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105656_ok]
  decide +kernel
def t67783 : CertTree := (.advance 4 6 t105655)
theorem t67783_ok : checkTreeNode 12 85 10 [1,7,9,0,4,6,0,0,0,3,2] [] [] t67783 = true := by
  dsimp only [t67783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105655_ok]
  decide +kernel
def t67782 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t67782_ok : checkTreeNode 12 85 10 [1,7,0,0,4,6,0,0,0,3,2] [9] [] t67782 = true := by
  decide +kernel
def t36463 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t36463_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,0,7,8,3,2] [] [] t36463 = true := by
  decide +kernel
def t36462 : CertTree := (.branch false t67831 [(1,t67832),(2,t67833),(3,t67834),(8,t67835)])
theorem t36462_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,8,7,0,3,2] [] [] t36462 = true := by
  dsimp only [t36462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67831_ok,t67832_ok,t67833_ok,t67834_ok,t67835_ok]
  decide +kernel
def t36461 : CertTree := (.branch false t67826 [(1,t67827),(2,t67828),(6,t67829),(8,t67830)])
theorem t36461_ok : checkTreeNode 12 85 9 [1,0,0,8,4,6,0,7,0,3,2] [] [] t36461 = true := by
  dsimp only [t36461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67826_ok,t67827_ok,t67828_ok,t67829_ok,t67830_ok]
  decide +kernel
def t36460 : CertTree := (.branch false t67821 [(1,t67822),(3,t67823),(6,t67824),(8,t67825)])
theorem t36460_ok : checkTreeNode 12 85 9 [1,0,8,0,4,6,0,7,0,3,2] [] [] t36460 = true := by
  dsimp only [t36460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67821_ok,t67822_ok,t67823_ok,t67824_ok,t67825_ok]
  decide +kernel
def t36459 : CertTree := (.advance 0 2 t67820)
theorem t36459_ok : checkTreeNode 12 85 9 [1,8,0,0,4,6,0,7,0,3,2] [] [] t36459 = true := by
  dsimp only [t36459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67820_ok]
  decide +kernel
def t36458 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t36458_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,0,7,0,3,2] [8] [] t36458 = true := by
  decide +kernel
def t36457 : CertTree := (.conflictDup 5 7 8 11)
theorem t36457_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,7,0,8,3,2] [] [] t36457 = true := by
  decide +kernel
def t36456 : CertTree := (.branch false t67815 [(1,t67816),(2,t67817),(3,t67818),(8,t67819)])
theorem t36456_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,7,8,0,3,2] [] [] t36456 = true := by
  dsimp only [t36456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67815_ok,t67816_ok,t67817_ok,t67818_ok,t67819_ok]
  decide +kernel
def t36455 : CertTree := (.dual 10005 [(96,p 0xbae5a0e2d0614828841079a3082),(289,p 0xbae5a0e250610828841079a3082),(1923,p 0x1744841c48a1082),(1154,p 0x842038a1082)] [])
theorem t36455_ok : checkTreeNode 12 85 9 [1,0,0,8,4,6,7,0,0,3,2] [] [] t36455 = true := by
  decide +kernel
def t36454 : CertTree := (.branch false t67810 [(1,t67811),(3,t67812),(7,t67813),(8,t67814)])
theorem t36454_ok : checkTreeNode 12 85 9 [1,0,8,0,4,6,7,0,0,3,2] [] [] t36454 = true := by
  dsimp only [t36454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67810_ok,t67811_ok,t67812_ok,t67813_ok,t67814_ok]
  decide +kernel
def t36453 : CertTree := (.advance 0 2 t67809)
theorem t36453_ok : checkTreeNode 12 85 9 [1,8,0,0,4,6,7,0,0,3,2] [] [] t36453 = true := by
  dsimp only [t36453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67809_ok]
  decide +kernel
def t36452 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t36452_ok : checkTreeNode 12 85 9 [1,0,0,0,4,6,7,0,0,3,2] [8] [] t36452 = true := by
  decide +kernel
def t36451 : CertTree := (.conflictDup 3 5 8 10)
theorem t36451_ok : checkTreeNode 12 85 9 [1,0,0,7,4,6,0,0,8,3,2] [] [] t36451 = true := by
  decide +kernel
def t36450 : CertTree := (.branch false t67804 [(1,t67805),(2,t67806),(6,t67807),(8,t67808)])
theorem t36450_ok : checkTreeNode 12 85 9 [1,0,0,7,4,6,0,8,0,3,2] [] [] t36450 = true := by
  dsimp only [t36450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67804_ok,t67805_ok,t67806_ok,t67807_ok,t67808_ok]
  decide +kernel
def t36449 : CertTree := (.dual 10005 [(96,p 0xbae5a0e2d0614828841079a3082),(289,p 0xbae5a0e250610828841079a3082),(1923,p 0x1744841c48a1082),(1154,p 0x842038a1082)] [])
theorem t36449_ok : checkTreeNode 12 85 9 [1,0,0,7,4,6,8,0,0,3,2] [] [] t36449 = true := by
  decide +kernel
def t36448 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36448_ok : checkTreeNode 12 85 9 [1,0,8,7,4,6,0,0,0,3,2] [] [] t36448 = true := by
  decide +kernel
def t36447 : CertTree := (.dual 1 [(1,p 0x1344739c18c6)] [])
theorem t36447_ok : checkTreeNode 12 85 9 [1,8,0,7,4,6,0,0,0,3,2] [] [] t36447 = true := by
  decide +kernel
def t36446 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t36446_ok : checkTreeNode 12 85 9 [1,0,0,7,4,6,0,0,0,3,2] [8] [] t36446 = true := by
  decide +kernel
def t36445 : CertTree := (.branch false t67799 [(1,t67800),(3,t67801),(6,t67802),(7,t67803)])
theorem t36445_ok : checkTreeNode 12 85 9 [1,0,7,0,4,6,0,0,8,3,2] [] [] t36445 = true := by
  dsimp only [t36445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67799_ok,t67800_ok,t67801_ok,t67802_ok,t67803_ok]
  decide +kernel
def t36444 : CertTree := (.branch false t67794 [(1,t67795),(3,t67796),(6,t67797),(8,t67798)])
theorem t36444_ok : checkTreeNode 12 85 9 [1,0,7,0,4,6,0,8,0,3,2] [] [] t36444 = true := by
  dsimp only [t36444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67794_ok,t67795_ok,t67796_ok,t67797_ok,t67798_ok]
  decide +kernel
def t36443 : CertTree := (.branch false t67789 [(1,t67790),(3,t67791),(7,t67792),(8,t67793)])
theorem t36443_ok : checkTreeNode 12 85 9 [1,0,7,0,4,6,8,0,0,3,2] [] [] t36443 = true := by
  dsimp only [t36443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67789_ok,t67790_ok,t67791_ok,t67792_ok,t67793_ok]
  decide +kernel
def t36442 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36442_ok : checkTreeNode 12 85 9 [1,0,7,8,4,6,0,0,0,3,2] [] [] t36442 = true := by
  decide +kernel
def t36441 : CertTree := (.advance 0 2 t67788)
theorem t36441_ok : checkTreeNode 12 85 9 [1,8,7,0,4,6,0,0,0,3,2] [] [] t36441 = true := by
  dsimp only [t36441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67788_ok]
  decide +kernel
def t36440 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t36440_ok : checkTreeNode 12 85 9 [1,0,7,0,4,6,0,0,0,3,2] [8] [] t36440 = true := by
  decide +kernel
def t36439 : CertTree := (.branch false t67782 [(2,t67783),(3,t67784),(6,t67785),(7,t67786),(8,t67787)])
theorem t36439_ok : checkTreeNode 12 85 9 [1,7,0,0,4,6,0,0,0,3,2] [] [] t36439 = true := by
  dsimp only [t36439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67782_ok,t67783_ok,t67784_ok,t67785_ok,t67786_ok,t67787_ok]
  decide +kernel
def t18472 : CertTree := (.conflictDup 4 6 8 10)
theorem t18472_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,0,7,3,2] [] [] t18472 = true := by
  decide +kernel
def t18471 : CertTree := (.branch false t36458 [(1,t36459),(2,t36460),(3,t36461),(6,t36462),(8,t36463)])
theorem t18471_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,7,0,3,2] [] [] t18471 = true := by
  dsimp only [t18471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36458_ok,t36459_ok,t36460_ok,t36461_ok,t36462_ok,t36463_ok]
  decide +kernel
def t18470 : CertTree := (.branch false t36452 [(1,t36453),(2,t36454),(3,t36455),(7,t36456),(8,t36457)])
theorem t18470_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,7,0,0,3,2] [] [] t18470 = true := by
  dsimp only [t18470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36452_ok,t36453_ok,t36454_ok,t36455_ok,t36456_ok,t36457_ok]
  decide +kernel
def t18469 : CertTree := (.branch false t36446 [(1,t36447),(2,t36448),(6,t36449),(7,t36450),(8,t36451)])
theorem t18469_ok : checkTreeNode 12 85 8 [1,0,0,7,4,6,0,0,0,3,2] [] [] t18469 = true := by
  dsimp only [t18469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36446_ok,t36447_ok,t36448_ok,t36449_ok,t36450_ok,t36451_ok]
  decide +kernel
def t18468 : CertTree := (.branch false t36440 [(1,t36441),(3,t36442),(6,t36443),(7,t36444),(8,t36445)])
theorem t18468_ok : checkTreeNode 12 85 8 [1,0,7,0,4,6,0,0,0,3,2] [] [] t18468 = true := by
  dsimp only [t18468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36440_ok,t36441_ok,t36442_ok,t36443_ok,t36444_ok,t36445_ok]
  decide +kernel
def t18467 : CertTree := (.advance 0 2 t36439)
theorem t18467_ok : checkTreeNode 12 85 8 [1,7,0,0,4,6,0,0,0,3,2] [] [] t18467 = true := by
  dsimp only [t18467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36439_ok]
  decide +kernel
def t18466 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t18466_ok : checkTreeNode 12 85 8 [1,0,0,0,4,6,0,0,0,3,2] [7] [] t18466 = true := by
  decide +kernel
def t8624 : CertTree := (.branch false t18466 [(1,t18467),(2,t18468),(3,t18469),(6,t18470),(7,t18471),(8,t18472)])
theorem t8624_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,0,0,0,3,2] [] [] t8624 = true := by
  dsimp only [t8624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18466_ok,t18467_ok,t18468_ok,t18469_ok,t18470_ok,t18471_ok,t18472_ok]
  decide +kernel
end Pure12L85
