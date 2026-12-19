import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208470 : CertTree := (.conflictDup 3 6 8 11)
theorem t208470_ok : checkTreeNode 12 85 16 [1,4,12,14,8,2,11,7,15,3,6] [] [] t208470 = true := by
  decide +kernel
def t208469 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208469_ok : checkTreeNode 12 85 16 [1,4,12,14,8,2,11,7,0,3,6] [15] [] t208469 = true := by
  decide +kernel
def t202361 : CertTree := (.conflictDup 0 3 8 10)
theorem t202361_ok : checkTreeNode 12 85 15 [1,4,12,0,8,2,11,7,14,3,6] [] [] t202361 = true := by
  decide +kernel
def t202360 : CertTree := (.branch false t208469 [(8,t208470)])
theorem t202360_ok : checkTreeNode 12 85 15 [1,4,12,14,8,2,11,7,0,3,6] [] [] t202360 = true := by
  dsimp only [t202360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208469_ok,t208470_ok]
  decide +kernel
def t202359 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202359_ok : checkTreeNode 12 85 15 [1,4,12,0,8,2,11,7,0,3,6] [14] [] t202359 = true := by
  decide +kernel
def t202358 : CertTree := (.conflictDup 3 5 7 9)
theorem t202358_ok : checkTreeNode 12 85 15 [1,4,0,7,14,2,10,13,8,3,6] [] [] t202358 = true := by
  decide +kernel
def t202357 : CertTree := (.conflictDup 2 4 7 9)
theorem t202357_ok : checkTreeNode 12 85 15 [1,4,14,7,0,2,10,13,8,3,6] [] [] t202357 = true := by
  decide +kernel
def t202356 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202356_ok : checkTreeNode 12 85 15 [1,4,0,7,0,2,10,13,8,3,6] [14] [] t202356 = true := by
  decide +kernel
def t202355 : CertTree := (.conflictDup 4 7 7 10)
theorem t202355_ok : checkTreeNode 12 85 15 [1,4,0,7,13,2,10,14,8,3,6] [] [] t202355 = true := by
  decide +kernel
def t202354 : CertTree := (.conflictDup 1 4 4 7)
theorem t202354_ok : checkTreeNode 12 85 15 [1,4,14,7,13,2,10,0,8,3,6] [] [] t202354 = true := by
  decide +kernel
def t202353 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202353_ok : checkTreeNode 12 85 15 [1,4,0,7,13,2,10,0,8,3,6] [14] [] t202353 = true := by
  decide +kernel
def t188480 : CertTree := (.conflictDup 4 7 7 11)
theorem t188480_ok : checkTreeNode 12 85 14 [1,4,0,8,12,2,13,11,7,3,6] [] [] t188480 = true := by
  decide +kernel
def t188479 : CertTree := (.conflictDup 2 4 7 10)
theorem t188479_ok : checkTreeNode 12 85 14 [1,4,13,8,12,2,0,11,7,3,6] [] [] t188479 = true := by
  decide +kernel
def t188478 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188478_ok : checkTreeNode 12 85 14 [1,4,0,8,12,2,0,11,7,3,6] [13] [] t188478 = true := by
  decide +kernel
def t188477 : CertTree := (.conflictDup 6 8 8 11)
theorem t188477_ok : checkTreeNode 12 85 14 [1,4,12,0,8,2,13,7,11,3,6] [] [] t188477 = true := by
  decide +kernel
def t188476 : CertTree := (.conflictDup 3 5 7 10)
theorem t188476_ok : checkTreeNode 12 85 14 [1,4,12,13,8,2,0,7,11,3,6] [] [] t188476 = true := by
  decide +kernel
def t188475 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188475_ok : checkTreeNode 12 85 14 [1,4,12,0,8,2,0,7,11,3,6] [13] [] t188475 = true := by
  decide +kernel
def t188474 : CertTree := (.branch false t202359 [(3,t202360),(8,t202361)])
theorem t188474_ok : checkTreeNode 12 85 14 [1,4,12,0,8,2,11,7,0,3,6] [] [] t188474 = true := by
  dsimp only [t188474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202359_ok,t202360_ok,t202361_ok]
  decide +kernel
def t188473 : CertTree := (.conflictDup 1 3 8 10)
theorem t188473_ok : checkTreeNode 12 85 14 [1,4,12,11,8,2,0,7,13,3,6] [] [] t188473 = true := by
  decide +kernel
def t188472 : CertTree := (.conflictDup 2 4 4 7)
theorem t188472_ok : checkTreeNode 12 85 14 [1,4,12,11,8,2,13,7,0,3,6] [] [] t188472 = true := by
  decide +kernel
def t188471 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188471_ok : checkTreeNode 12 85 14 [1,4,12,11,8,2,0,7,0,3,6] [13] [] t188471 = true := by
  decide +kernel
def t188470 : CertTree := (.conflictDup 4 7 8 11)
theorem t188470_ok : checkTreeNode 12 85 14 [1,4,11,0,8,2,12,7,13,3,6] [] [] t188470 = true := by
  decide +kernel
def t188469 : CertTree := (.conflictDup 3 5 5 8)
theorem t188469_ok : checkTreeNode 12 85 14 [1,4,11,13,8,2,12,7,0,3,6] [] [] t188469 = true := by
  decide +kernel
def t188468 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188468_ok : checkTreeNode 12 85 14 [1,4,11,0,8,2,12,7,0,3,6] [13] [] t188468 = true := by
  decide +kernel
def t188467 : CertTree := (.conflictDup 3 6 8 11)
theorem t188467_ok : checkTreeNode 12 85 14 [1,4,11,12,8,2,0,7,13,3,6] [] [] t188467 = true := by
  decide +kernel
def t188466 : CertTree := (.conflictDup 3 5 6 8)
theorem t188466_ok : checkTreeNode 12 85 14 [1,4,11,12,8,2,13,7,0,3,6] [] [] t188466 = true := by
  decide +kernel
def t188465 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188465_ok : checkTreeNode 12 85 14 [1,4,11,12,8,2,0,7,0,3,6] [13] [] t188465 = true := by
  decide +kernel
def t188464 : CertTree := (.branch false t202356 [(2,t202357),(4,t202358)])
theorem t188464_ok : checkTreeNode 12 85 14 [1,4,0,7,0,2,10,13,8,3,6] [] [] t188464 = true := by
  dsimp only [t188464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202356_ok,t202357_ok,t202358_ok]
  decide +kernel
def t188463 : CertTree := (.branch false t202353 [(2,t202354),(7,t202355)])
theorem t188463_ok : checkTreeNode 12 85 14 [1,4,0,7,13,2,10,0,8,3,6] [] [] t188463 = true := by
  dsimp only [t188463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202353_ok,t202354_ok,t202355_ok]
  decide +kernel
def t188462 : CertTree := (.conflictDup 1 3 8 11)
theorem t188462_ok : checkTreeNode 12 85 14 [1,4,13,7,0,2,10,0,8,3,6] [] [] t188462 = true := by
  decide +kernel
def t188461 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t188461_ok : checkTreeNode 12 85 14 [1,4,0,7,0,2,10,0,8,3,6] [13] [] t188461 = true := by
  decide +kernel
def t161536 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t161536_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,12,11,7,3,6] [] [] t161536 = true := by
  decide +kernel
def t161535 : CertTree := (.branch false t188478 [(2,t188479),(6,t188480)])
theorem t161535_ok : checkTreeNode 12 85 13 [1,4,0,8,12,2,0,11,7,3,6] [] [] t161535 = true := by
  dsimp only [t161535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188478_ok,t188479_ok,t188480_ok]
  decide +kernel
def t161534 : CertTree := (.conflictDup 1 3 8 11)
theorem t161534_ok : checkTreeNode 12 85 13 [1,4,12,8,0,2,0,11,7,3,6] [] [] t161534 = true := by
  decide +kernel
def t161533 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161533_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,0,11,7,3,6] [12] [] t161533 = true := by
  decide +kernel
def t161532 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t161532_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,11,12,7,3,6] [] [] t161532 = true := by
  decide +kernel
def t161531 : CertTree := (.dual 10002 [(1429,p 0x54841c420c24418820c2),(1428,p 0x842018c6),(1429,p 0x4210)] [])
theorem t161531_ok : checkTreeNode 12 85 13 [1,4,0,8,12,2,11,0,7,3,6] [] [] t161531 = true := by
  decide +kernel
def t161530 : CertTree := (.conflictDup 1 3 8 11)
theorem t161530_ok : checkTreeNode 12 85 13 [1,4,12,8,0,2,11,0,7,3,6] [] [] t161530 = true := by
  decide +kernel
def t161529 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161529_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,11,0,7,3,6] [12] [] t161529 = true := by
  decide +kernel
def t161528 : CertTree := (.conflictDup 5 7 8 10)
theorem t161528_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,12,7,11,3,6] [] [] t161528 = true := by
  decide +kernel
def t161527 : CertTree := (.conflictDup 3 5 8 11)
theorem t161527_ok : checkTreeNode 12 85 13 [1,4,0,12,8,2,0,7,11,3,6] [] [] t161527 = true := by
  decide +kernel
def t161526 : CertTree := (.branch false t188475 [(3,t188476),(6,t188477)])
theorem t161526_ok : checkTreeNode 12 85 13 [1,4,12,0,8,2,0,7,11,3,6] [] [] t161526 = true := by
  dsimp only [t161526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188475_ok,t188476_ok,t188477_ok]
  decide +kernel
def t161525 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161525_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,0,7,11,3,6] [12] [] t161525 = true := by
  decide +kernel
def t161524 : CertTree := (.conflictDup 4 7 8 11)
theorem t161524_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,11,7,12,3,6] [] [] t161524 = true := by
  decide +kernel
def t161523 : CertTree := (.conflictDup 3 5 5 8)
theorem t161523_ok : checkTreeNode 12 85 13 [1,4,0,12,8,2,11,7,0,3,6] [] [] t161523 = true := by
  decide +kernel
def t161522 : CertTree := (.advance 5 7 t188474)
theorem t161522_ok : checkTreeNode 12 85 13 [1,4,12,0,8,2,11,7,0,3,6] [] [] t161522 = true := by
  dsimp only [t161522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188474_ok]
  decide +kernel
def t161521 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161521_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,11,7,0,3,6] [12] [] t161521 = true := by
  decide +kernel
def t161520 : CertTree := (.conflictDup 3 6 8 11)
theorem t161520_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,0,7,12,3,6] [] [] t161520 = true := by
  decide +kernel
def t161519 : CertTree := (.conflictDup 3 5 6 8)
theorem t161519_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,12,7,0,3,6] [] [] t161519 = true := by
  decide +kernel
def t161518 : CertTree := (.branch false t188471 [(6,t188472),(8,t188473)])
theorem t161518_ok : checkTreeNode 12 85 13 [1,4,12,11,8,2,0,7,0,3,6] [] [] t161518 = true := by
  dsimp only [t161518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188471_ok,t188472_ok,t188473_ok]
  decide +kernel
def t161517 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161517_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,0,7,0,3,6] [12] [] t161517 = true := by
  decide +kernel
def t161516 : CertTree := (.conflictDup 1 3 8 10)
theorem t161516_ok : checkTreeNode 12 85 13 [1,4,11,0,8,2,0,7,12,3,6] [] [] t161516 = true := by
  decide +kernel
def t161515 : CertTree := (.branch false t188468 [(3,t188469),(8,t188470)])
theorem t161515_ok : checkTreeNode 12 85 13 [1,4,11,0,8,2,12,7,0,3,6] [] [] t161515 = true := by
  dsimp only [t161515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188468_ok,t188469_ok,t188470_ok]
  decide +kernel
def t161514 : CertTree := (.branch false t188465 [(6,t188466),(8,t188467)])
theorem t161514_ok : checkTreeNode 12 85 13 [1,4,11,12,8,2,0,7,0,3,6] [] [] t161514 = true := by
  dsimp only [t161514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188465_ok,t188466_ok,t188467_ok]
  decide +kernel
def t161513 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161513_ok : checkTreeNode 12 85 13 [1,4,11,0,8,2,0,7,0,3,6] [12] [] t161513 = true := by
  decide +kernel
def t161512 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t161512_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,12,10,8,3,6] [] [] t161512 = true := by
  decide +kernel
def t161511 : CertTree := (.conflictDup 3 6 7 10)
theorem t161511_ok : checkTreeNode 12 85 13 [1,4,0,7,12,2,0,10,8,3,6] [] [] t161511 = true := by
  decide +kernel
def t161510 : CertTree := (.conflictDup 0 3 8 11)
theorem t161510_ok : checkTreeNode 12 85 13 [1,4,12,7,0,2,0,10,8,3,6] [] [] t161510 = true := by
  decide +kernel
def t161509 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161509_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,0,10,8,3,6] [12] [] t161509 = true := by
  decide +kernel
def t161508 : CertTree := (.branch false t188461 [(2,t188462),(4,t188463),(7,t188464)])
theorem t161508_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,10,0,8,3,6] [] [] t161508 = true := by
  dsimp only [t161508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188461_ok,t188462_ok,t188463_ok,t188464_ok]
  decide +kernel
def t161507 : CertTree := (.conflictDup 6 8 8 11)
theorem t161507_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,8,12,11,3,6] [] [] t161507 = true := by
  decide +kernel
def t161506 : CertTree := (.conflictDup 4 6 8 10)
theorem t161506_ok : checkTreeNode 12 85 13 [1,4,0,7,12,2,8,0,11,3,6] [] [] t161506 = true := by
  decide +kernel
def t161505 : CertTree := (.dual 5 [(1,p 0x26420e21061e3148),(1,p 0x4210)] [])
theorem t161505_ok : checkTreeNode 12 85 13 [1,4,12,7,0,2,8,0,11,3,6] [] [] t161505 = true := by
  decide +kernel
def t161504 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161504_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,8,0,11,3,6] [12] [] t161504 = true := by
  decide +kernel
def t161503 : CertTree := (.conflictDup 5 8 8 11)
theorem t161503_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,8,11,12,3,6] [] [] t161503 = true := by
  decide +kernel
def t161502 : CertTree := (.conflictDup 3 5 6 8)
theorem t161502_ok : checkTreeNode 12 85 13 [1,4,0,7,12,2,8,11,0,3,6] [] [] t161502 = true := by
  decide +kernel
def t161501 : CertTree := (.conflictDup 2 4 6 8)
theorem t161501_ok : checkTreeNode 12 85 13 [1,4,12,7,0,2,8,11,0,3,6] [] [] t161501 = true := by
  decide +kernel
def t161500 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161500_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,8,11,0,3,6] [12] [] t161500 = true := by
  decide +kernel
def t123343 : CertTree := (.branch false t161533 [(2,t161534),(4,t161535),(6,t161536)])
theorem t123343_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,0,11,7,3,6] [] [] t123343 = true := by
  dsimp only [t123343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161533_ok,t161534_ok,t161535_ok,t161536_ok]
  decide +kernel
def t123342 : CertTree := (.branch false t161529 [(2,t161530),(4,t161531),(7,t161532)])
theorem t123342_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,11,0,7,3,6] [] [] t123342 = true := by
  dsimp only [t123342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161529_ok,t161530_ok,t161531_ok,t161532_ok]
  decide +kernel
def t123341 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x113c739818c6),(1,p 0x2239ce)] [])
theorem t123341_ok : checkTreeNode 12 85 12 [1,4,0,8,11,2,0,0,7,3,6] [] [] t123341 = true := by
  decide +kernel
def t123340 : CertTree := (.conflictDup 0 3 8 11)
theorem t123340_ok : checkTreeNode 12 85 12 [1,4,11,8,0,2,0,0,7,3,6] [] [] t123340 = true := by
  decide +kernel
def t123339 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t123339_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,0,0,7,3,6] [11] [] t123339 = true := by
  decide +kernel
def t123338 : CertTree := (.branch false t161525 [(2,t161526),(3,t161527),(6,t161528)])
theorem t123338_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,0,7,11,3,6] [] [] t123338 = true := by
  dsimp only [t123338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161525_ok,t161526_ok,t161527_ok,t161528_ok]
  decide +kernel
def t123337 : CertTree := (.branch false t161521 [(2,t161522),(3,t161523),(8,t161524)])
theorem t123337_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,11,7,0,3,6] [] [] t123337 = true := by
  dsimp only [t123337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161521_ok,t161522_ok,t161523_ok,t161524_ok]
  decide +kernel
def t123336 : CertTree := (.branch false t161517 [(2,t161518),(6,t161519),(8,t161520)])
theorem t123336_ok : checkTreeNode 12 85 12 [1,4,0,11,8,2,0,7,0,3,6] [] [] t123336 = true := by
  dsimp only [t123336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161517_ok,t161518_ok,t161519_ok,t161520_ok]
  decide +kernel
def t123335 : CertTree := (.branch false t161513 [(3,t161514),(6,t161515),(8,t161516)])
theorem t123335_ok : checkTreeNode 12 85 12 [1,4,11,0,8,2,0,7,0,3,6] [] [] t123335 = true := by
  dsimp only [t123335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161513_ok,t161514_ok,t161515_ok,t161516_ok]
  decide +kernel
def t123334 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123334_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,0,7,0,3,6] [11] [] t123334 = true := by
  decide +kernel
def t123333 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t123333_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,10,7,11,3,6] [] [] t123333 = true := by
  decide +kernel
def t123332 : CertTree := (.conflictDup 3 5 5 8)
theorem t123332_ok : checkTreeNode 12 85 12 [1,4,0,8,11,2,10,7,0,3,6] [] [] t123332 = true := by
  decide +kernel
def t123331 : CertTree := (.conflictDup 2 4 5 8)
theorem t123331_ok : checkTreeNode 12 85 12 [1,4,11,8,0,2,10,7,0,3,6] [] [] t123331 = true := by
  decide +kernel
def t123330 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123330_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,10,7,0,3,6] [11] [] t123330 = true := by
  decide +kernel
def t123329 : CertTree := (.conflictDup 3 6 8 11)
theorem t123329_ok : checkTreeNode 12 85 12 [1,4,0,8,10,2,0,7,11,3,6] [] [] t123329 = true := by
  decide +kernel
def t123328 : CertTree := (.conflictDup 3 5 6 8)
theorem t123328_ok : checkTreeNode 12 85 12 [1,4,0,8,10,2,11,7,0,3,6] [] [] t123328 = true := by
  decide +kernel
def t123327 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123327_ok : checkTreeNode 12 85 12 [1,4,11,8,10,2,0,7,0,3,6] [] [] t123327 = true := by
  decide +kernel
def t123326 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123326_ok : checkTreeNode 12 85 12 [1,4,0,8,10,2,0,7,0,3,6] [11] [] t123326 = true := by
  decide +kernel
def t123325 : CertTree := (.branch false t161509 [(2,t161510),(4,t161511),(6,t161512)])
theorem t123325_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,0,10,8,3,6] [] [] t123325 = true := by
  dsimp only [t123325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161509_ok,t161510_ok,t161511_ok,t161512_ok]
  decide +kernel
def t123324 : CertTree := (.advance 5 7 t161508)
theorem t123324_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,10,0,8,3,6] [] [] t123324 = true := by
  dsimp only [t123324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161508_ok]
  decide +kernel
def t123323 : CertTree := (.conflictDup 6 8 8 11)
theorem t123323_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,11,8,10,3,6] [] [] t123323 = true := by
  decide +kernel
def t123322 : CertTree := (.conflictDup 4 6 8 10)
theorem t123322_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,0,8,10,3,6] [] [] t123322 = true := by
  decide +kernel
def t123321 : CertTree := (.conflictDup 2 4 7 9)
theorem t123321_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,0,8,10,3,6] [] [] t123321 = true := by
  decide +kernel
def t123320 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123320_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,0,8,10,3,6] [11] [] t123320 = true := by
  decide +kernel
def t123319 : CertTree := (.conflictDup 5 8 8 11)
theorem t123319_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,10,8,11,3,6] [] [] t123319 = true := by
  decide +kernel
def t123318 : CertTree := (.conflictDup 3 5 6 8)
theorem t123318_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,10,8,0,3,6] [] [] t123318 = true := by
  decide +kernel
def t123317 : CertTree := (.conflictDup 2 4 6 8)
theorem t123317_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,10,8,0,3,6] [] [] t123317 = true := by
  decide +kernel
def t123316 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123316_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,10,8,0,3,6] [11] [] t123316 = true := by
  decide +kernel
def t123315 : CertTree := (.conflictDup 3 6 7 9)
theorem t123315_ok : checkTreeNode 12 85 12 [1,4,0,7,10,2,0,8,11,3,6] [] [] t123315 = true := by
  decide +kernel
def t123314 : CertTree := (.conflictDup 3 6 6 8)
theorem t123314_ok : checkTreeNode 12 85 12 [1,4,0,7,10,2,11,8,0,3,6] [] [] t123314 = true := by
  decide +kernel
def t123313 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t123313_ok : checkTreeNode 12 85 12 [1,4,11,7,10,2,0,8,0,3,6] [] [] t123313 = true := by
  decide +kernel
def t123312 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123312_ok : checkTreeNode 12 85 12 [1,4,0,7,10,2,0,8,0,3,6] [11] [] t123312 = true := by
  decide +kernel
def t123311 : CertTree := (.branch false t161504 [(2,t161505),(4,t161506),(7,t161507)])
theorem t123311_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,0,11,3,6] [] [] t123311 = true := by
  dsimp only [t123311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161504_ok,t161505_ok,t161506_ok,t161507_ok]
  decide +kernel
def t123310 : CertTree := (.branch false t161500 [(2,t161501),(4,t161502),(8,t161503)])
theorem t123310_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,11,0,3,6] [] [] t123310 = true := by
  dsimp only [t123310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161500_ok,t161501_ok,t161502_ok,t161503_ok]
  decide +kernel
def t123309 : CertTree := (.dual 10002 [(1667,p 0x1754841c420c24418820c2),(1666,p 0x264210)] [])
theorem t123309_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,8,0,0,3,6] [] [] t123309 = true := by
  decide +kernel
def t123308 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t123308_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,8,0,0,3,6] [] [] t123308 = true := by
  decide +kernel
def t123307 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123307_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,0,0,3,6] [11] [] t123307 = true := by
  decide +kernel
def t86358 : CertTree := (.branch false t123339 [(2,t123340),(4,t123341),(6,t123342),(7,t123343)])
theorem t86358_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,0,7,3,6] [] [] t86358 = true := by
  dsimp only [t86358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123339_ok,t123340_ok,t123341_ok,t123342_ok,t123343_ok]
  decide +kernel
def t86357 : CertTree := (.branch false t123334 [(2,t123335),(3,t123336),(6,t123337),(8,t123338)])
theorem t86357_ok : checkTreeNode 12 85 11 [1,4,0,0,8,2,0,7,0,3,6] [] [] t86357 = true := by
  dsimp only [t86357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123334_ok,t123335_ok,t123336_ok,t123337_ok,t123338_ok]
  decide +kernel
def t86356 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t86356_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,7,10,3,6] [] [] t86356 = true := by
  decide +kernel
def t86355 : CertTree := (.branch false t123330 [(2,t123331),(4,t123332),(8,t123333)])
theorem t86355_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,10,7,0,3,6] [] [] t86355 = true := by
  dsimp only [t86355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123330_ok,t123331_ok,t123332_ok,t123333_ok]
  decide +kernel
def t86354 : CertTree := (.branch false t123326 [(2,t123327),(6,t123328),(8,t123329)])
theorem t86354_ok : checkTreeNode 12 85 11 [1,4,0,8,10,2,0,7,0,3,6] [] [] t86354 = true := by
  dsimp only [t86354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123326_ok,t123327_ok,t123328_ok,t123329_ok]
  decide +kernel
def t86353 : CertTree := (.dual 9995 [(370,p 0x5cb4a0b96731120a40e51862883142),(1111,p 0xb94941120e61a3148)] [])
theorem t86353_ok : checkTreeNode 12 85 11 [1,4,10,8,0,2,0,7,0,3,6] [] [] t86353 = true := by
  decide +kernel
def t86352 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86352_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,7,0,3,6] [10] [] t86352 = true := by
  decide +kernel
def t86351 : CertTree := (.advance 8 10 t123325)
theorem t86351_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,10,8,3,6] [] [] t86351 = true := by
  dsimp only [t86351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123325_ok]
  decide +kernel
def t86350 : CertTree := (.advance 8 10 t123324)
theorem t86350_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,10,0,8,3,6] [] [] t86350 = true := by
  dsimp only [t86350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123324_ok]
  decide +kernel
def t86349 : CertTree := (.conflictDup 3 5 8 11)
theorem t86349_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,0,0,8,3,6] [] [] t86349 = true := by
  decide +kernel
def t86348 : CertTree := (.conflictDup 2 4 8 11)
theorem t86348_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,0,0,8,3,6] [] [] t86348 = true := by
  decide +kernel
def t86347 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86347_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,0,8,3,6] [10] [] t86347 = true := by
  decide +kernel
def t86346 : CertTree := (.branch false t123320 [(2,t123321),(4,t123322),(6,t123323)])
theorem t86346_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,8,10,3,6] [] [] t86346 = true := by
  dsimp only [t86346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123320_ok,t123321_ok,t123322_ok,t123323_ok]
  decide +kernel
def t86345 : CertTree := (.branch false t123316 [(2,t123317),(4,t123318),(8,t123319)])
theorem t86345_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,10,8,0,3,6] [] [] t86345 = true := by
  dsimp only [t86345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123316_ok,t123317_ok,t123318_ok,t123319_ok]
  decide +kernel
def t86344 : CertTree := (.branch false t123312 [(2,t123313),(6,t123314),(8,t123315)])
theorem t86344_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,0,8,0,3,6] [] [] t86344 = true := by
  dsimp only [t86344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123312_ok,t123313_ok,t123314_ok,t123315_ok]
  decide +kernel
def t86343 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t86343_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,0,8,0,3,6] [] [] t86343 = true := by
  decide +kernel
def t86342 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86342_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,8,0,3,6] [10] [] t86342 = true := by
  decide +kernel
def t86341 : CertTree := (.branch false t123307 [(2,t123308),(4,t123309),(7,t123310),(8,t123311)])
theorem t86341_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,8,0,0,3,6] [] [] t86341 = true := by
  dsimp only [t86341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123307_ok,t123308_ok,t123309_ok,t123310_ok,t123311_ok]
  decide +kernel
def t50507 : CertTree := (.advance 8 10 t86358)
theorem t50507_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,0,7,3,6] [] [] t50507 = true := by
  dsimp only [t50507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86358_ok]
  decide +kernel
def t50506 : CertTree := (.advance 4 6 t86357)
theorem t50506_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,0,7,0,3,6] [] [] t50506 = true := by
  dsimp only [t50506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86357_ok]
  decide +kernel
def t50505 : CertTree := (.branch false t86352 [(2,t86353),(4,t86354),(6,t86355),(8,t86356)])
theorem t50505_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,7,0,3,6] [] [] t50505 = true := by
  dsimp only [t50505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86352_ok,t86353_ok,t86354_ok,t86355_ok,t86356_ok]
  decide +kernel
def t50504 : CertTree := (.branch false t86347 [(2,t86348),(4,t86349),(6,t86350),(7,t86351)])
theorem t50504_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,0,8,3,6] [] [] t50504 = true := by
  dsimp only [t50504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86347_ok,t86348_ok,t86349_ok,t86350_ok,t86351_ok]
  decide +kernel
def t50503 : CertTree := (.branch false t86342 [(2,t86343),(4,t86344),(6,t86345),(8,t86346)])
theorem t50503_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,8,0,3,6] [] [] t50503 = true := by
  dsimp only [t50503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86342_ok,t86343_ok,t86344_ok,t86345_ok,t86346_ok]
  decide +kernel
def t50502 : CertTree := (.advance 5 7 t86341)
theorem t50502_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,8,0,0,3,6] [] [] t50502 = true := by
  dsimp only [t50502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86341_ok]
  decide +kernel
def t26349 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t26349_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,8,7,3,6] [] [] t26349 = true := by
  decide +kernel
def t26348 : CertTree := (.conflictDup 5 7 8 10)
theorem t26348_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,0,7,3,6] [] [] t26348 = true := by
  decide +kernel
def t26347 : CertTree := (.conflictDup 4 6 8 10)
theorem t26347_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,0,7,3,6] [] [] t26347 = true := by
  decide +kernel
def t26346 : CertTree := (.advance 9 11 t50507)
theorem t26346_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,0,7,3,6] [] [] t26346 = true := by
  dsimp only [t26346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50507_ok]
  decide +kernel
def t26345 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t26345_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,0,7,3,6] [] [] t26345 = true := by
  decide +kernel
def t26344 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26344_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,0,7,3,6] [8] [] t26344 = true := by
  decide +kernel
def t26343 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t26343_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,7,8,3,6] [] [] t26343 = true := by
  decide +kernel
def t26342 : CertTree := (.dual 10002 [(323,p 0xb96940b49c5a4c4d13c618830c2),(322,p 0xb96940a49c524c44f24418820c2),(1290,p 0x52523491c318818c2),(1613,p 0x2108)] [])
theorem t26342_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,7,0,3,6] [] [] t26342 = true := by
  decide +kernel
def t26341 : CertTree := (.advance 9 11 t50506)
theorem t26341_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,7,0,3,6] [] [] t26341 = true := by
  dsimp only [t26341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50506_ok]
  decide +kernel
def t26340 : CertTree := (.advance 9 11 t50505)
theorem t26340_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,7,0,3,6] [] [] t26340 = true := by
  dsimp only [t26340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50505_ok]
  decide +kernel
def t26339 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(1428,p 0x12948f1ce61a2108)] [])
theorem t26339_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,7,0,3,6] [] [] t26339 = true := by
  decide +kernel
def t26338 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26338_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,7,0,3,6] [8] [] t26338 = true := by
  decide +kernel
def t26337 : CertTree := (.advance 9 11 t50504)
theorem t26337_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,0,8,3,6] [] [] t26337 = true := by
  dsimp only [t26337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50504_ok]
  decide +kernel
def t26336 : CertTree := (.advance 9 11 t50503)
theorem t26336_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,8,0,3,6] [] [] t26336 = true := by
  dsimp only [t26336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50503_ok]
  decide +kernel
def t26335 : CertTree := (.advance 9 11 t50502)
theorem t26335_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,8,0,0,3,6] [] [] t26335 = true := by
  dsimp only [t26335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50502_ok]
  decide +kernel
def t26334 : CertTree := (.dual 10002 [(682,p 0xbaea94730839441c834618830c2),(454,p 0x2e89e39cc1c318818c2),(455,p 0x5513c739818c6),(909,p 0x264210)] [])
theorem t26334_ok : checkTreeNode 12 85 9 [1,4,0,7,8,2,0,0,0,3,6] [] [] t26334 = true := by
  decide +kernel
def t26333 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26333_ok : checkTreeNode 12 85 9 [1,4,8,7,0,2,0,0,0,3,6] [] [] t26333 = true := by
  decide +kernel
def t26332 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26332_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,0,0,3,6] [8] [] t26332 = true := by
  decide +kernel
def t26331 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t26331_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,6,8,3,7] [] [] t26331 = true := by
  decide +kernel
def t26330 : CertTree := (.conflictDup 5 7 9 11)
theorem t26330_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,6,0,3,7] [] [] t26330 = true := by
  decide +kernel
def t26329 : CertTree := (.conflictDup 4 6 9 11)
theorem t26329_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,6,0,3,7] [] [] t26329 = true := by
  decide +kernel
def t26328 : CertTree := (.dual 10003 [(417,p 0xb9694172ce622414834618830c2),(833,p 0xb96941120e61e314824418820c2)] [])
theorem t26328_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,6,0,3,7] [] [] t26328 = true := by
  decide +kernel
def t26327 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(1428,p 0x12948f1ce61a2108)] [])
theorem t26327_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,6,0,3,7] [] [] t26327 = true := by
  decide +kernel
def t26326 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26326_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,6,0,3,7] [8] [] t26326 = true := by
  decide +kernel
def t13044 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t13044_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,6,7,3,5] [] [] t13044 = true := by
  decide +kernel
def t13043 : CertTree := (.dual 10001 [(189,p 0xb96940b49c5a4c4511c83162882),(660,p 0xb96940b49c4a4c44d1883122082),(1132,p 0x4a5234910830e1882)] [])
theorem t13043_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,7,6,0,3,5] [] [] t13043 = true := by
  decide +kernel
def t13042 : CertTree := (.dual 16 [(1,p 0xb96941120e610728d1883122082),(2,p 0xb94941120e60e728d10830e1882),(1,p 0xa1082)] [])
theorem t13042_ok : checkTreeNode 12 85 8 [1,0,4,0,7,2,0,6,0,3,5] [] [] t13042 = true := by
  decide +kernel
def t13041 : CertTree := (.dual 10000 [(238,p 0xb9694172ce622414820a31a3082),(1111,p 0x5cb4a0890730f18a4122082),(159,p 0x5494a0890730d18a4122082)] [])
theorem t13041_ok : checkTreeNode 12 85 8 [1,0,4,7,0,2,0,6,0,3,5] [] [] t13041 = true := by
  decide +kernel
def t13040 : CertTree := (.conflictDup 0 2 9 11)
theorem t13040_ok : checkTreeNode 12 85 8 [1,7,4,0,0,2,0,6,0,3,5] [] [] t13040 = true := by
  decide +kernel
def t13039 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13039_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,6,0,3,5] [7] [] t13039 = true := by
  decide +kernel
def t13038 : CertTree := (.branch false t26344 [(2,t26345),(3,t26346),(4,t26347),(6,t26348),(7,t26349)])
theorem t13038_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,0,7,3,6] [] [] t13038 = true := by
  dsimp only [t13038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26344_ok,t26345_ok,t26346_ok,t26347_ok,t26348_ok,t26349_ok]
  decide +kernel
def t13037 : CertTree := (.branch false t26338 [(2,t26339),(3,t26340),(4,t26341),(6,t26342),(8,t26343)])
theorem t13037_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,7,0,3,6] [] [] t13037 = true := by
  dsimp only [t13037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26338_ok,t26339_ok,t26340_ok,t26341_ok,t26342_ok,t26343_ok]
  decide +kernel
def t13036 : CertTree := (.conflictDup 5 7 9 11)
theorem t13036_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,7,0,0,3,6] [] [] t13036 = true := by
  decide +kernel
def t13035 : CertTree := (.conflictDup 4 6 9 11)
theorem t13035_ok : checkTreeNode 12 85 8 [1,4,0,0,7,2,0,0,0,3,6] [] [] t13035 = true := by
  decide +kernel
def t13034 : CertTree := (.branch false t26332 [(2,t26333),(4,t26334),(6,t26335),(7,t26336),(8,t26337)])
theorem t13034_ok : checkTreeNode 12 85 8 [1,4,0,7,0,2,0,0,0,3,6] [] [] t13034 = true := by
  dsimp only [t13034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26332_ok,t26333_ok,t26334_ok,t26335_ok,t26336_ok,t26337_ok]
  decide +kernel
def t13033 : CertTree := (.dual 10002 [(1429,p 0x175d120e61e68841842082102),(1428,p 0x1344f1ce61a2108)] [])
theorem t13033_ok : checkTreeNode 12 85 8 [1,4,7,0,0,2,0,0,0,3,6] [] [] t13033 = true := by
  decide +kernel
def t13032 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t13032_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,0,0,3,6] [7] [] t13032 = true := by
  decide +kernel
def t13031 : CertTree := (.branch false t26326 [(2,t26327),(3,t26328),(4,t26329),(6,t26330),(8,t26331)])
theorem t13031_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,6,0,3,7] [] [] t13031 = true := by
  dsimp only [t13031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26326_ok,t26327_ok,t26328_ok,t26329_ok,t26330_ok,t26331_ok]
  decide +kernel
def t13030 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t13030_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,6,7,3,0] [] [] t13030 = true := by
  decide +kernel
def t13029 : CertTree := (.dual 5 [(1,p 0x172d6a2e52503cd24418818c2),(2,p 0x5ad6)] [])
theorem t13029_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,7,6,0,3,0] [] [] t13029 = true := by
  decide +kernel
def t13028 : CertTree := (.dual 5 [(1,p 0x5cb5a8b94941120e60e728d24418818c2),(2,p 0x5ad6)] [])
theorem t13028_ok : checkTreeNode 12 85 8 [1,4,0,0,7,2,0,6,0,3,0] [] [] t13028 = true := by
  decide +kernel
def t13027 : CertTree := (.dual 5 [(1,p 0x5cb5a8b94941120e61e314824418818c2),(2,p 0x5ad6)] [])
theorem t13027_ok : checkTreeNode 12 85 8 [1,4,0,7,0,2,0,6,0,3,0] [] [] t13027 = true := by
  decide +kernel
def t13026 : CertTree := (.dual 5 [(1,p 0x2e5ad45ca4a0890730f34420c2104),(2,p 0x5ad6)] [])
theorem t13026_ok : checkTreeNode 12 85 8 [1,4,7,0,0,2,0,6,0,3,0] [] [] t13026 = true := by
  decide +kernel
def t13025 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e49cc44f34518828c2),(1,p 0xb96b5172d282641cc3cd2c418820c2),(2,p 0xb96b5172d282241cc3cd24418820c2),(3,p 0x2e5ad42d292239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t13025_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,6,0,3,0] [7] [] t13025 = true := by
  decide +kernel
def t5729 : CertTree := (.dual 9998 [(227,p 0xbae59cc44f1c83162882),(455,p 0xbaa41cc3cd1883122082),(454,p 0xaa239cc3cb14830e1882),(682,p 0x99e39cc34910830e1882),(227,p 0x89e39cc34910830e1882)] [])
theorem t5729_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,0,6,3,5] [] [] t5729 = true := by
  decide +kernel
def t5728 : CertTree := (.branch false t13039 [(1,t13040),(3,t13041),(4,t13042),(6,t13043),(8,t13044)])
theorem t5728_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,6,0,3,5] [] [] t5728 = true := by
  dsimp only [t5728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13039_ok,t13040_ok,t13041_ok,t13042_ok,t13043_ok,t13044_ok]
  decide +kernel
def t5727 : CertTree := (.conflictDup 5 7 9 11)
theorem t5727_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,6,0,0,3,5] [] [] t5727 = true := by
  decide +kernel
def t5726 : CertTree := (.conflictDup 4 6 9 11)
theorem t5726_ok : checkTreeNode 12 85 7 [1,0,4,0,6,2,0,0,0,3,5] [] [] t5726 = true := by
  decide +kernel
def t5725 : CertTree := (.dual 10002 [(278,p 0x175d320e61e394818a3122082),(833,p 0x175d320e61e314814a3122082),(556,p 0x174d120e61a314814a3122082),(833,p 0x39ce)] [])
theorem t5725_ok : checkTreeNode 12 85 7 [1,0,4,6,0,2,0,0,0,3,5] [] [] t5725 = true := by
  decide +kernel
def t5724 : CertTree := (.dual 2 [(1,p 0x5513c73986922106)] [])
theorem t5724_ok : checkTreeNode 12 85 7 [1,6,4,0,0,2,0,0,0,3,5] [] [] t5724 = true := by
  decide +kernel
def t5723 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5723_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,0,0,3,5] [6] [] t5723 = true := by
  decide +kernel
def t5722 : CertTree := (.branch false t13032 [(2,t13033),(3,t13034),(4,t13035),(6,t13036),(7,t13037),(8,t13038)])
theorem t5722_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,0,0,3,6] [] [] t5722 = true := by
  dsimp only [t5722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13032_ok,t13033_ok,t13034_ok,t13035_ok,t13036_ok,t13037_ok,t13038_ok]
  decide +kernel
def t5721 : CertTree := (.dual 10002 [(1429,p 0xb96b50b5a4ba241cc3cd24418820c2),(1428,p 0x172d6a16b4913c739869218c6)] [])
theorem t5721_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,0,6,3,0] [] [] t5721 = true := by
  decide +kernel
def t5720 : CertTree := (.branch false t13025 [(2,t13026),(3,t13027),(4,t13028),(6,t13029),(8,t13030),(10,t13031)])
theorem t5720_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,6,0,3,0] [] [] t5720 = true := by
  dsimp only [t5720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13025_ok,t13026_ok,t13027_ok,t13028_ok,t13029_ok,t13030_ok,t13031_ok]
  decide +kernel
def t5719 : CertTree := (.dual 10003 [(104,p 0xb96b5175cb41c5a0c5513c718838c2),(260,p 0xb96b5175ca41c520c44f2c418820c2),(909,p 0xb96b51754841c420c3cd24418820c2),(233,p 0x5cb5a8aa2420e3491c318818c2),(468,p 0x2e5ad454842069218c6)] [])
theorem t5719_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,6,0,0,3,0] [] [] t5719 = true := by
  decide +kernel
def t5718 : CertTree := (.dual 10000 [(652,p 0xb96b5175d528e612728f34618830c2),(218,p 0xb96b51755120e60e728d1c318818c2),(217,p 0xb96b51754f1ce60e728d1c318818c2),(217,p 0x5cb5a8aa278e73091c318818c2),(218,p 0x2e5ad44c842018c6)] [])
theorem t5718_ok : checkTreeNode 12 85 7 [1,4,0,0,6,2,0,0,0,3,0] [] [] t5718 = true := by
  decide +kernel
def t5717 : CertTree := (.dual 9998 [(185,p 0xb96b5175d72ce626414834618830c2),(371,p 0xb96b5175d120e61e314824418820c2),(925,p 0xb96b51755120e61e314824418820c2),(371,p 0x2e5ad45513c7398314a)] [])
theorem t5717_ok : checkTreeNode 12 85 7 [1,4,0,6,0,2,0,0,0,3,0] [] [] t5717 = true := by
  decide +kernel
def t5716 : CertTree := (.dual 8 [(1,p 0xb96b5175d120e61e68841842082102),(1,p 0xb96b51544f1ce61a2108),(1,p 0xb96b5111ce7162108)] [])
theorem t5716_ok : checkTreeNode 12 85 7 [1,4,6,0,0,2,0,0,0,3,0] [] [] t5716 = true := by
  decide +kernel
def t5715 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t5715_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,0,0,3,0] [6] [] t5715 = true := by
  decide +kernel
def t2087 : CertTree := (.branch false t5723 [(1,t5724),(3,t5725),(4,t5726),(6,t5727),(7,t5728),(8,t5729)])
theorem t2087_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,0,0,0,3,5] [] [] t2087 = true := by
  dsimp only [t2087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5723_ok,t5724_ok,t5725_ok,t5726_ok,t5727_ok,t5728_ok,t5729_ok]
  decide +kernel
def t2086 : CertTree := (.dual 9998 [(52,p 0xb96b50b5a4bae59cc5cf1c831a3082),(156,p 0xb96b50b5a4bae59cc4cf1c831a3082),(625,p 0xb96b50b5a4ba641cc3cd1883122082),(313,p 0xb96b50b5a4ba241cc3c910830e1882),(729,p 0xb96b50b5a489e39cc34910830e1882)] [])
theorem t2086_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,0,0,5,3,0] [] [] t2086 = true := by
  decide +kernel
def t2085 : CertTree := (.dual 20 [(2,p 0xb96b5172d282241cc44d1883122082),(1,p 0xb96b51729282241cc34910830e1882),(1,p 0xb96b51525282241cc34910830e1882)] [])
theorem t2085_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,0,5,0,3,0] [] [] t2085 = true := by
  decide +kernel
def t2084 : CertTree := (.dual 10005 [(333,p 0xb96b5175cb41c5a0c44f1c83162882),(223,p 0xb96b5175cb41c520c44f1883122082),(1000,p 0xb96b51744841c420c3cb10830e1882),(555,p 0x5cb5a84a5210840a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t2084_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,5,0,0,3,0] [] [] t2084 = true := by
  decide +kernel
def t2083 : CertTree := (.dual 10004 [(738,p 0xb96b5175d528e612728f18831a3082),(205,p 0xb96b51754f1ce60e728910830e1882),(41,p 0x172d6a2ea9e39cc1ce50e1882),(205,p 0xb96b51544f1ce60e1882),(204,p 0xb96b51321080e1882),(41,p 0xb5ac4a52)] [])
theorem t2083_ok : checkTreeNode 12 85 6 [1,0,4,0,5,2,0,0,0,3,0] [] [] t2083 = true := by
  decide +kernel
def t2082 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t2082_ok : checkTreeNode 12 85 6 [1,0,4,5,0,2,0,0,0,3,0] [] [] t2082 = true := by
  decide +kernel
def t2081 : CertTree := (.dual 10000 [(81,p 0xb96b5175d528e62268c41842082102),(204,p 0xb96b5175d324e62268c41842082102),(81,p 0xb96b5175d324e62268a41842082102),(569,p 0xb96b5175d320e61e68a41842082102),(81,p 0x2e5ad45d74c83987922106),(244,p 0x2e5ad45533c73986922106),(1260,p 0x2e5ad44d13c73986922106),(244,p 0x2e5ad44c8420314a),(2439,p 0x5ad6)] [])
theorem t2081_ok : checkTreeNode 12 85 6 [1,5,4,0,0,2,0,0,0,3,0] [] [] t2081 = true := by
  decide +kernel
def t2080 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f1883162882),(1,p 0x172d6a2eba641cc3cd1483122082),(2,p 0x172d6a2eba241cc3cd1083122082),(3,p 0x5cb5a8ba288e730d14840e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t2080_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,0,0,0,3,0] [5] [] t2080 = true := by
  decide +kernel
def t2079 : CertTree := (.branch false t5715 [(2,t5716),(3,t5717),(4,t5718),(6,t5719),(7,t5720),(8,t5721),(10,t5722)])
theorem t2079_ok : checkTreeNode 12 85 6 [1,4,0,0,0,2,0,0,0,3,0] [] [] t2079 = true := by
  dsimp only [t2079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5715_ok,t5716_ok,t5717_ok,t5718_ok,t5719_ok,t5720_ok,t5721_ok,t5722_ok]
  decide +kernel
def t602 : CertTree := (.branch false t2080 [(1,t2081),(3,t2082),(4,t2083),(6,t2084),(7,t2085),(8,t2086),(10,t2087)])
theorem t602_ok : checkTreeNode 12 85 5 [1,0,4,0,0,2,0,0,0,3,0] [] [] t602 = true := by
  dsimp only [t602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2080_ok,t2081_ok,t2082_ok,t2083_ok,t2084_ok,t2085_ok,t2086_ok,t2087_ok]
  decide +kernel
def t601 : CertTree := (.advance 0 2 t2079)
theorem t601_ok : checkTreeNode 12 85 5 [1,4,0,0,0,2,0,0,0,3,0] [] [] t601 = true := by
  dsimp only [t601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2079_ok]
  decide +kernel
def t600 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75c939889e6962882),(1,p 0x2e5ad45d74c839879a5922082),(2,p 0x2e5ad45d744839879a4922082),(3,p 0x2e5ad45d144739869638e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t600_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,0,0,3,0] [4] [] t600 = true := by
  decide +kernel
end Pure12L85
