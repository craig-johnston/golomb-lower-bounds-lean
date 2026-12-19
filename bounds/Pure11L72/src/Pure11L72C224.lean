import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229546 : CertTree := (.conflictDup 0 4 7 10)
theorem t229546_ok : checkTreeNode 11 72 17 [5,1,13,9,8,3,4,16,10,2] [] [] t229546 = true := by
  decide +kernel
def t229545 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229545_ok : checkTreeNode 11 72 17 [5,1,13,9,8,3,4,0,10,2] [16] [] t229545 = true := by
  decide +kernel
def t227866 : CertTree := (.conflictDup 1 4 7 10)
theorem t227866_ok : checkTreeNode 11 72 16 [5,1,13,11,9,3,4,15,8,2] [] [] t227866 = true := by
  decide +kernel
def t227865 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227865_ok : checkTreeNode 11 72 16 [5,1,13,11,9,3,4,0,8,2] [15] [] t227865 = true := by
  decide +kernel
def t227864 : CertTree := (.branch false t229545 [(7,t229546)])
theorem t227864_ok : checkTreeNode 11 72 16 [5,1,13,9,8,3,4,0,10,2] [] [] t227864 = true := by
  dsimp only [t227864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229545_ok,t229546_ok]
  decide +kernel
def t227863 : CertTree := (.conflictDup 2 6 6 9)
theorem t227863_ok : checkTreeNode 11 72 16 [5,1,15,9,4,3,11,12,8,2] [] [] t227863 = true := by
  decide +kernel
def t227862 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227862_ok : checkTreeNode 11 72 16 [5,1,0,9,4,3,11,12,8,2] [15] [] t227862 = true := by
  decide +kernel
def t224651 : CertTree := (.branch false t227865 [(7,t227866)])
theorem t224651_ok : checkTreeNode 11 72 15 [5,1,13,11,9,3,4,0,8,2] [] [] t224651 = true := by
  dsimp only [t224651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227865_ok,t227866_ok]
  decide +kernel
def t224650 : CertTree := (.advance 4 7 t227864)
theorem t224650_ok : checkTreeNode 11 72 15 [5,1,13,9,8,3,4,0,10,2] [] [] t224650 = true := by
  dsimp only [t224650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227864_ok]
  decide +kernel
def t224649 : CertTree := (.conflictDup 2 6 6 10)
theorem t224649_ok : checkTreeNode 11 72 15 [5,1,14,11,4,3,9,13,8,2] [] [] t224649 = true := by
  decide +kernel
def t224648 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224648_ok : checkTreeNode 11 72 15 [5,1,0,11,4,3,9,13,8,2] [14] [] t224648 = true := by
  decide +kernel
def t224647 : CertTree := (.branch false t227862 [(2,t227863)])
theorem t224647_ok : checkTreeNode 11 72 15 [5,1,0,9,4,3,11,12,8,2] [] [] t224647 = true := by
  dsimp only [t224647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227862_ok,t227863_ok]
  decide +kernel
def t224646 : CertTree := (.conflictDup 0 5 6 9)
theorem t224646_ok : checkTreeNode 11 72 15 [5,1,14,8,4,3,13,10,9,2] [] [] t224646 = true := by
  decide +kernel
def t224645 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224645_ok : checkTreeNode 11 72 15 [5,1,0,8,4,3,13,10,9,2] [14] [] t224645 = true := by
  decide +kernel
def t217305 : CertTree := (.conflictDup 3 6 7 10)
theorem t217305_ok : checkTreeNode 11 72 14 [5,1,0,11,9,3,4,13,8,2] [] [] t217305 = true := by
  decide +kernel
def t217304 : CertTree := (.advance 1 3 t224651)
theorem t217304_ok : checkTreeNode 11 72 14 [5,1,13,11,9,3,4,0,8,2] [] [] t217304 = true := by
  dsimp only [t217304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224651_ok]
  decide +kernel
def t217303 : CertTree := (.dual 2 [(1,p 0x21080e18c4)] [])
theorem t217303_ok : checkTreeNode 11 72 14 [5,1,0,11,9,3,4,0,8,2] [13] [] t217303 = true := by
  decide +kernel
def t217302 : CertTree := (.conflictDup 1 4 7 9)
theorem t217302_ok : checkTreeNode 11 72 14 [5,1,11,9,0,3,4,13,8,2] [] [] t217302 = true := by
  decide +kernel
def t217301 : CertTree := (.conflictDup 2 4 4 7)
theorem t217301_ok : checkTreeNode 11 72 14 [5,1,11,9,13,3,4,0,8,2] [] [] t217301 = true := by
  decide +kernel
def t217300 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t217300_ok : checkTreeNode 11 72 14 [5,1,11,9,0,3,4,0,8,2] [13] [] t217300 = true := by
  decide +kernel
def t217299 : CertTree := (.conflictDup 5 8 8 10)
theorem t217299_ok : checkTreeNode 11 72 14 [5,1,10,9,0,3,4,8,13,2] [] [] t217299 = true := by
  decide +kernel
def t217298 : CertTree := (.conflictDup 1 4 4 7)
theorem t217298_ok : checkTreeNode 11 72 14 [5,1,10,9,13,3,4,8,0,2] [] [] t217298 = true := by
  decide +kernel
def t217297 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t217297_ok : checkTreeNode 11 72 14 [5,1,10,9,0,3,4,8,0,2] [13] [] t217297 = true := by
  decide +kernel
def t217296 : CertTree := (.conflictDup 3 5 6 8)
theorem t217296_ok : checkTreeNode 11 72 14 [5,1,0,9,8,3,4,13,10,2] [] [] t217296 = true := by
  decide +kernel
def t217295 : CertTree := (.advance 1 3 t224650)
theorem t217295_ok : checkTreeNode 11 72 14 [5,1,13,9,8,3,4,0,10,2] [] [] t217295 = true := by
  dsimp only [t217295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224650_ok]
  decide +kernel
def t217294 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217294_ok : checkTreeNode 11 72 14 [5,1,0,9,8,3,4,0,10,2] [13] [] t217294 = true := by
  decide +kernel
def t217293 : CertTree := (.conflictDup 3 6 6 8)
theorem t217293_ok : checkTreeNode 11 72 14 [5,1,0,13,4,3,9,11,8,2] [] [] t217293 = true := by
  decide +kernel
def t217292 : CertTree := (.conflictDup 0 3 7 9)
theorem t217292_ok : checkTreeNode 11 72 14 [5,1,13,0,4,3,9,11,8,2] [] [] t217292 = true := by
  decide +kernel
def t217291 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t217291_ok : checkTreeNode 11 72 14 [5,1,0,0,4,3,9,11,8,2] [13] [] t217291 = true := by
  decide +kernel
def t217290 : CertTree := (.branch false t224648 [(2,t224649)])
theorem t217290_ok : checkTreeNode 11 72 14 [5,1,0,11,4,3,9,13,8,2] [] [] t217290 = true := by
  dsimp only [t217290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224648_ok,t224649_ok]
  decide +kernel
def t217289 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t217289_ok : checkTreeNode 11 72 14 [5,1,13,11,4,3,9,0,8,2] [] [] t217289 = true := by
  decide +kernel
def t217288 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t217288_ok : checkTreeNode 11 72 14 [5,1,0,11,4,3,9,0,8,2] [13] [] t217288 = true := by
  decide +kernel
def t217287 : CertTree := (.advance 5 7 t224647)
theorem t217287_ok : checkTreeNode 11 72 14 [5,1,0,9,4,3,11,12,8,2] [] [] t217287 = true := by
  dsimp only [t217287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224647_ok]
  decide +kernel
def t217286 : CertTree := (.branch false t224645 [(2,t224646)])
theorem t217286_ok : checkTreeNode 11 72 14 [5,1,0,8,4,3,13,10,9,2] [] [] t217286 = true := by
  dsimp only [t217286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224645_ok,t224646_ok]
  decide +kernel
def t217285 : CertTree := (.conflictDup 2 4 7 10)
theorem t217285_ok : checkTreeNode 11 72 14 [5,1,13,8,4,3,0,10,9,2] [] [] t217285 = true := by
  decide +kernel
def t217284 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t217284_ok : checkTreeNode 11 72 14 [5,1,0,8,4,3,0,10,9,2] [13] [] t217284 = true := by
  decide +kernel
def t202489 : CertTree := (.branch false t217303 [(2,t217304),(7,t217305)])
theorem t202489_ok : checkTreeNode 11 72 13 [5,1,0,11,9,3,4,0,8,2] [] [] t202489 = true := by
  dsimp only [t202489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217303_ok,t217304_ok,t217305_ok]
  decide +kernel
def t202488 : CertTree := (.conflictDup 3 5 7 10)
theorem t202488_ok : checkTreeNode 11 72 13 [5,1,0,9,12,3,4,11,8,2] [] [] t202488 = true := by
  decide +kernel
def t202487 : CertTree := (.conflictDup 2 4 7 10)
theorem t202487_ok : checkTreeNode 11 72 13 [5,1,12,9,0,3,4,11,8,2] [] [] t202487 = true := by
  decide +kernel
def t202486 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202486_ok : checkTreeNode 11 72 13 [5,1,0,9,0,3,4,11,8,2] [12] [] t202486 = true := by
  decide +kernel
def t202485 : CertTree := (.conflictDup 3 5 7 9)
theorem t202485_ok : checkTreeNode 11 72 13 [5,1,0,9,11,3,4,12,8,2] [] [] t202485 = true := by
  decide +kernel
def t202484 : CertTree := (.conflictDup 0 3 4 7)
theorem t202484_ok : checkTreeNode 11 72 13 [5,1,12,9,11,3,4,0,8,2] [] [] t202484 = true := by
  decide +kernel
def t202483 : CertTree := (.dual 9998 [(833,p 0x54a41c520c24418820c2),(2500,p 0x21080e18c4)] [])
theorem t202483_ok : checkTreeNode 11 72 13 [5,1,0,9,11,3,4,0,8,2] [12] [] t202483 = true := by
  decide +kernel
def t202482 : CertTree := (.branch false t217300 [(4,t217301),(7,t217302)])
theorem t202482_ok : checkTreeNode 11 72 13 [5,1,11,9,0,3,4,0,8,2] [] [] t202482 = true := by
  dsimp only [t202482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217300_ok,t217301_ok,t217302_ok]
  decide +kernel
def t202481 : CertTree := (.branch false t217297 [(4,t217298),(8,t217299)])
theorem t202481_ok : checkTreeNode 11 72 13 [5,1,10,9,0,3,4,8,0,2] [] [] t202481 = true := by
  dsimp only [t202481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217297_ok,t217298_ok,t217299_ok]
  decide +kernel
def t202480 : CertTree := (.branch false t217294 [(2,t217295),(7,t217296)])
theorem t202480_ok : checkTreeNode 11 72 13 [5,1,0,9,8,3,4,0,10,2] [] [] t202480 = true := by
  dsimp only [t202480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217294_ok,t217295_ok,t217296_ok]
  decide +kernel
def t202479 : CertTree := (.conflictDup 3 6 7 9)
theorem t202479_ok : checkTreeNode 11 72 13 [5,1,0,8,10,3,4,12,9,2] [] [] t202479 = true := by
  decide +kernel
def t202478 : CertTree := (.conflictDup 1 3 4 6)
theorem t202478_ok : checkTreeNode 11 72 13 [5,1,12,8,10,3,4,0,9,2] [] [] t202478 = true := by
  decide +kernel
def t202477 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202477_ok : checkTreeNode 11 72 13 [5,1,0,8,10,3,4,0,9,2] [12] [] t202477 = true := by
  decide +kernel
def t202476 : CertTree := (.conflictDup 0 4 7 9)
theorem t202476_ok : checkTreeNode 11 72 13 [5,1,9,8,0,3,4,12,11,2] [] [] t202476 = true := by
  decide +kernel
def t202475 : CertTree := (.conflictDup 0 3 4 6)
theorem t202475_ok : checkTreeNode 11 72 13 [5,1,9,8,12,3,4,0,11,2] [] [] t202475 = true := by
  decide +kernel
def t202474 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t202474_ok : checkTreeNode 11 72 13 [5,1,9,8,0,3,4,0,11,2] [12] [] t202474 = true := by
  decide +kernel
def t202473 : CertTree := (.conflictDup 1 4 5 8)
theorem t202473_ok : checkTreeNode 11 72 13 [5,1,8,10,0,3,4,12,11,2] [] [] t202473 = true := by
  decide +kernel
def t202472 : CertTree := (.conflictDup 1 4 4 7)
theorem t202472_ok : checkTreeNode 11 72 13 [5,1,8,10,12,3,4,0,11,2] [] [] t202472 = true := by
  decide +kernel
def t202471 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t202471_ok : checkTreeNode 11 72 13 [5,1,8,10,0,3,4,0,11,2] [12] [] t202471 = true := by
  decide +kernel
def t202470 : CertTree := (.conflictDup 3 6 7 10)
theorem t202470_ok : checkTreeNode 11 72 13 [5,1,0,12,4,3,11,9,8,2] [] [] t202470 = true := by
  decide +kernel
def t202469 : CertTree := (.conflictDup 0 3 4 7)
theorem t202469_ok : checkTreeNode 11 72 13 [5,1,12,0,4,3,11,9,8,2] [] [] t202469 = true := by
  decide +kernel
def t202468 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t202468_ok : checkTreeNode 11 72 13 [5,1,0,0,4,3,11,9,8,2] [12] [] t202468 = true := by
  decide +kernel
def t202467 : CertTree := (.conflictDup 4 7 7 10)
theorem t202467_ok : checkTreeNode 11 72 13 [5,1,0,11,4,3,12,9,8,2] [] [] t202467 = true := by
  decide +kernel
def t202466 : CertTree := (.conflictDup 0 3 3 6)
theorem t202466_ok : checkTreeNode 11 72 13 [5,1,12,11,4,3,0,9,8,2] [] [] t202466 = true := by
  decide +kernel
def t202465 : CertTree := (.dual 3 [(1,p 0x3c739839ca1c318818c2)] [])
theorem t202465_ok : checkTreeNode 11 72 13 [5,1,0,11,4,3,0,9,8,2] [12] [] t202465 = true := by
  decide +kernel
def t202464 : CertTree := (.branch false t217291 [(2,t217292),(3,t217293)])
theorem t202464_ok : checkTreeNode 11 72 13 [5,1,0,0,4,3,9,11,8,2] [] [] t202464 = true := by
  dsimp only [t202464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217291_ok,t217292_ok,t217293_ok]
  decide +kernel
def t202463 : CertTree := (.branch false t217288 [(2,t217289),(7,t217290)])
theorem t202463_ok : checkTreeNode 11 72 13 [5,1,0,11,4,3,9,0,8,2] [] [] t202463 = true := by
  dsimp only [t202463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217288_ok,t217289_ok,t217290_ok]
  decide +kernel
def t202462 : CertTree := (.conflictDup 4 7 7 9)
theorem t202462_ok : checkTreeNode 11 72 13 [5,1,0,9,4,3,12,11,8,2] [] [] t202462 = true := by
  decide +kernel
def t202461 : CertTree := (.conflictDup 2 4 7 10)
theorem t202461_ok : checkTreeNode 11 72 13 [5,1,12,9,4,3,0,11,8,2] [] [] t202461 = true := by
  decide +kernel
def t202460 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t202460_ok : checkTreeNode 11 72 13 [5,1,0,9,4,3,0,11,8,2] [12] [] t202460 = true := by
  decide +kernel
def t202459 : CertTree := (.advance 3 5 t217287)
theorem t202459_ok : checkTreeNode 11 72 13 [5,1,0,9,4,3,11,12,8,2] [] [] t202459 = true := by
  dsimp only [t202459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217287_ok]
  decide +kernel
def t202458 : CertTree := (.conflictDup 0 3 4 7)
theorem t202458_ok : checkTreeNode 11 72 13 [5,1,12,9,4,3,11,0,8,2] [] [] t202458 = true := by
  decide +kernel
def t202457 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202457_ok : checkTreeNode 11 72 13 [5,1,0,9,4,3,11,0,8,2] [12] [] t202457 = true := by
  decide +kernel
def t202456 : CertTree := (.conflictDup 4 7 7 9)
theorem t202456_ok : checkTreeNode 11 72 13 [5,1,9,0,4,3,12,8,11,2] [] [] t202456 = true := by
  decide +kernel
def t202455 : CertTree := (.conflictDup 2 4 7 10)
theorem t202455_ok : checkTreeNode 11 72 13 [5,1,9,12,4,3,0,8,11,2] [] [] t202455 = true := by
  decide +kernel
def t202454 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202454_ok : checkTreeNode 11 72 13 [5,1,9,0,4,3,0,8,11,2] [12] [] t202454 = true := by
  decide +kernel
def t202453 : CertTree := (.conflictDup 5 7 8 10)
theorem t202453_ok : checkTreeNode 11 72 13 [5,1,9,0,4,3,11,8,12,2] [] [] t202453 = true := by
  decide +kernel
def t202452 : CertTree := (.conflictDup 3 6 6 8)
theorem t202452_ok : checkTreeNode 11 72 13 [5,1,9,12,4,3,11,8,0,2] [] [] t202452 = true := by
  decide +kernel
def t202451 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202451_ok : checkTreeNode 11 72 13 [5,1,9,0,4,3,11,8,0,2] [12] [] t202451 = true := by
  decide +kernel
def t202450 : CertTree := (.branch false t217284 [(2,t217285),(6,t217286)])
theorem t202450_ok : checkTreeNode 11 72 13 [5,1,0,8,4,3,0,10,9,2] [] [] t202450 = true := by
  dsimp only [t202450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217284_ok,t217285_ok,t217286_ok]
  decide +kernel
def t202449 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t202449_ok : checkTreeNode 11 72 13 [5,1,8,0,4,3,12,10,11,2] [] [] t202449 = true := by
  decide +kernel
def t202448 : CertTree := (.conflictDup 1 4 7 9)
theorem t202448_ok : checkTreeNode 11 72 13 [5,1,8,12,4,3,0,10,11,2] [] [] t202448 = true := by
  decide +kernel
def t202447 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t202447_ok : checkTreeNode 11 72 13 [5,1,8,0,4,3,0,10,11,2] [12] [] t202447 = true := by
  decide +kernel
def t176128 : CertTree := (.dual 10002 [(1429,p 0xf24418818c2),(1428,p 0x48e18c4)] [])
theorem t176128_ok : checkTreeNode 11 72 12 [5,1,0,0,9,3,4,11,8,2] [] [] t176128 = true := by
  decide +kernel
def t176127 : CertTree := (.advance 4 6 t202489)
theorem t176127_ok : checkTreeNode 11 72 12 [5,1,0,11,9,3,4,0,8,2] [] [] t176127 = true := by
  dsimp only [t176127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202489_ok]
  decide +kernel
def t176126 : CertTree := (.conflictDup 1 3 4 6)
theorem t176126_ok : checkTreeNode 11 72 12 [5,1,11,0,9,3,4,0,8,2] [] [] t176126 = true := by
  decide +kernel
def t176125 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t176125_ok : checkTreeNode 11 72 12 [5,1,0,0,9,3,4,0,8,2] [11] [] t176125 = true := by
  decide +kernel
def t176124 : CertTree := (.branch false t202486 [(2,t202487),(4,t202488)])
theorem t176124_ok : checkTreeNode 11 72 12 [5,1,0,9,0,3,4,11,8,2] [] [] t176124 = true := by
  dsimp only [t176124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202486_ok,t202487_ok,t202488_ok]
  decide +kernel
def t176123 : CertTree := (.branch false t202483 [(2,t202484),(7,t202485)])
theorem t176123_ok : checkTreeNode 11 72 12 [5,1,0,9,11,3,4,0,8,2] [] [] t176123 = true := by
  dsimp only [t176123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202483_ok,t202484_ok,t202485_ok]
  decide +kernel
def t176122 : CertTree := (.advance 1 3 t202482)
theorem t176122_ok : checkTreeNode 11 72 12 [5,1,11,9,0,3,4,0,8,2] [] [] t176122 = true := by
  dsimp only [t176122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202482_ok]
  decide +kernel
def t176121 : CertTree := (.dual 10 [(1,p 0x2a520e25061e394824418820c2),(2,p 0x421018a50e18c4)] [])
theorem t176121_ok : checkTreeNode 11 72 12 [5,1,0,9,0,3,4,0,8,2] [11] [] t176121 = true := by
  decide +kernel
def t176120 : CertTree := (.advance 6 8 t202481)
theorem t176120_ok : checkTreeNode 11 72 12 [5,1,10,9,0,3,4,8,0,2] [] [] t176120 = true := by
  dsimp only [t176120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202481_ok]
  decide +kernel
def t176119 : CertTree := (.advance 8 10 t202480)
theorem t176119_ok : checkTreeNode 11 72 12 [5,1,0,9,8,3,4,0,10,2] [] [] t176119 = true := by
  dsimp only [t176119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202480_ok]
  decide +kernel
def t176118 : CertTree := (.branch false t202477 [(2,t202478),(7,t202479)])
theorem t176118_ok : checkTreeNode 11 72 12 [5,1,0,8,10,3,4,0,9,2] [] [] t176118 = true := by
  dsimp only [t176118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202477_ok,t202478_ok,t202479_ok]
  decide +kernel
def t176117 : CertTree := (.branch false t202474 [(4,t202475),(7,t202476)])
theorem t176117_ok : checkTreeNode 11 72 12 [5,1,9,8,0,3,4,0,11,2] [] [] t176117 = true := by
  dsimp only [t176117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202474_ok,t202475_ok,t202476_ok]
  decide +kernel
def t176116 : CertTree := (.conflictDup 0 3 6 8)
theorem t176116_ok : checkTreeNode 11 72 12 [5,1,9,8,0,3,4,11,0,2] [] [] t176116 = true := by
  decide +kernel
def t176115 : CertTree := (.conflictDup 1 4 4 7)
theorem t176115_ok : checkTreeNode 11 72 12 [5,1,9,8,11,3,4,0,0,2] [] [] t176115 = true := by
  decide +kernel
def t176114 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t176114_ok : checkTreeNode 11 72 12 [5,1,9,8,0,3,4,0,0,2] [11] [] t176114 = true := by
  decide +kernel
def t176113 : CertTree := (.branch false t202471 [(4,t202472),(7,t202473)])
theorem t176113_ok : checkTreeNode 11 72 12 [5,1,8,10,0,3,4,0,11,2] [] [] t176113 = true := by
  dsimp only [t176113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202471_ok,t202472_ok,t202473_ok]
  decide +kernel
def t176112 : CertTree := (.conflictDup 2 4 5 8)
theorem t176112_ok : checkTreeNode 11 72 12 [5,1,8,10,0,3,4,11,0,2] [] [] t176112 = true := by
  decide +kernel
def t176111 : CertTree := (.conflictDup 2 4 4 7)
theorem t176111_ok : checkTreeNode 11 72 12 [5,1,8,10,11,3,4,0,0,2] [] [] t176111 = true := by
  decide +kernel
def t176110 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t176110_ok : checkTreeNode 11 72 12 [5,1,8,10,0,3,4,0,0,2] [11] [] t176110 = true := by
  decide +kernel
def t176109 : CertTree := (.branch false t202468 [(2,t202469),(3,t202470)])
theorem t176109_ok : checkTreeNode 11 72 12 [5,1,0,0,4,3,11,9,8,2] [] [] t176109 = true := by
  dsimp only [t176109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202468_ok,t202469_ok,t202470_ok]
  decide +kernel
def t176108 : CertTree := (.branch false t202465 [(2,t202466),(6,t202467)])
theorem t176108_ok : checkTreeNode 11 72 12 [5,1,0,11,4,3,0,9,8,2] [] [] t176108 = true := by
  dsimp only [t176108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202465_ok,t202466_ok,t202467_ok]
  decide +kernel
def t176107 : CertTree := (.conflictDup 0 3 7 9)
theorem t176107_ok : checkTreeNode 11 72 12 [5,1,11,0,4,3,0,9,8,2] [] [] t176107 = true := by
  decide +kernel
def t176106 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t176106_ok : checkTreeNode 11 72 12 [5,1,0,0,4,3,0,9,8,2] [11] [] t176106 = true := by
  decide +kernel
def t176105 : CertTree := (.advance 5 7 t202464)
theorem t176105_ok : checkTreeNode 11 72 12 [5,1,0,0,4,3,9,11,8,2] [] [] t176105 = true := by
  dsimp only [t176105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202464_ok]
  decide +kernel
def t176104 : CertTree := (.advance 5 7 t202463)
theorem t176104_ok : checkTreeNode 11 72 12 [5,1,0,11,4,3,9,0,8,2] [] [] t176104 = true := by
  dsimp only [t176104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202463_ok]
  decide +kernel
def t176103 : CertTree := (.conflictDup 1 3 5 7)
theorem t176103_ok : checkTreeNode 11 72 12 [5,1,11,0,4,3,9,0,8,2] [] [] t176103 = true := by
  decide +kernel
def t176102 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t176102_ok : checkTreeNode 11 72 12 [5,1,0,0,4,3,9,0,8,2] [11] [] t176102 = true := by
  decide +kernel
def t176101 : CertTree := (.branch false t202460 [(2,t202461),(6,t202462)])
theorem t176101_ok : checkTreeNode 11 72 12 [5,1,0,9,4,3,0,11,8,2] [] [] t176101 = true := by
  dsimp only [t176101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202460_ok,t202461_ok,t202462_ok]
  decide +kernel
def t176100 : CertTree := (.branch false t202457 [(2,t202458),(7,t202459)])
theorem t176100_ok : checkTreeNode 11 72 12 [5,1,0,9,4,3,11,0,8,2] [] [] t176100 = true := by
  dsimp only [t176100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202457_ok,t202458_ok,t202459_ok]
  decide +kernel
def t176099 : CertTree := (.dual 2 [(1,p 0x89e39cc),(1,p 0x4210)] [])
theorem t176099_ok : checkTreeNode 11 72 12 [5,1,11,9,4,3,0,0,8,2] [] [] t176099 = true := by
  decide +kernel
def t176098 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176098_ok : checkTreeNode 11 72 12 [5,1,0,9,4,3,0,0,8,2] [11] [] t176098 = true := by
  decide +kernel
def t176097 : CertTree := (.conflictDup 4 7 7 9)
theorem t176097_ok : checkTreeNode 11 72 12 [5,1,0,9,4,3,11,8,10,2] [] [] t176097 = true := by
  decide +kernel
def t176096 : CertTree := (.conflictDup 1 3 8 10)
theorem t176096_ok : checkTreeNode 11 72 12 [5,1,11,9,4,3,0,8,10,2] [] [] t176096 = true := by
  decide +kernel
def t176095 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176095_ok : checkTreeNode 11 72 12 [5,1,0,9,4,3,0,8,10,2] [11] [] t176095 = true := by
  decide +kernel
def t176094 : CertTree := (.branch false t202454 [(3,t202455),(6,t202456)])
theorem t176094_ok : checkTreeNode 11 72 12 [5,1,9,0,4,3,0,8,11,2] [] [] t176094 = true := by
  dsimp only [t176094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202454_ok,t202455_ok,t202456_ok]
  decide +kernel
def t176093 : CertTree := (.branch false t202451 [(3,t202452),(8,t202453)])
theorem t176093_ok : checkTreeNode 11 72 12 [5,1,9,0,4,3,11,8,0,2] [] [] t176093 = true := by
  dsimp only [t176093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202451_ok,t202452_ok,t202453_ok]
  decide +kernel
def t176092 : CertTree := (.conflictDup 0 3 3 5)
theorem t176092_ok : checkTreeNode 11 72 12 [5,1,9,11,4,3,0,8,0,2] [] [] t176092 = true := by
  decide +kernel
def t176091 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t176091_ok : checkTreeNode 11 72 12 [5,1,9,0,4,3,0,8,0,2] [11] [] t176091 = true := by
  decide +kernel
def t176090 : CertTree := (.advance 3 5 t202450)
theorem t176090_ok : checkTreeNode 11 72 12 [5,1,0,8,4,3,0,10,9,2] [] [] t176090 = true := by
  dsimp only [t176090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202450_ok]
  decide +kernel
def t176089 : CertTree := (.branch false t202447 [(3,t202448),(6,t202449)])
theorem t176089_ok : checkTreeNode 11 72 12 [5,1,8,0,4,3,0,10,11,2] [] [] t176089 = true := by
  dsimp only [t176089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202447_ok,t202448_ok,t202449_ok]
  decide +kernel
def t176088 : CertTree := (.conflictDup 0 3 5 7)
theorem t176088_ok : checkTreeNode 11 72 12 [5,1,8,0,4,3,11,10,0,2] [] [] t176088 = true := by
  decide +kernel
def t176087 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t176087_ok : checkTreeNode 11 72 12 [5,1,8,11,4,3,0,10,0,2] [] [] t176087 = true := by
  decide +kernel
def t176086 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t176086_ok : checkTreeNode 11 72 12 [5,1,8,0,4,3,0,10,0,2] [11] [] t176086 = true := by
  decide +kernel
def t141656 : CertTree := (.branch false t176125 [(2,t176126),(3,t176127),(7,t176128)])
theorem t141656_ok : checkTreeNode 11 72 11 [5,1,0,0,9,3,4,0,8,2] [] [] t141656 = true := by
  dsimp only [t141656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176125_ok,t176126_ok,t176127_ok,t176128_ok]
  decide +kernel
def t141655 : CertTree := (.branch false t176121 [(2,t176122),(4,t176123),(7,t176124)])
theorem t141655_ok : checkTreeNode 11 72 11 [5,1,0,9,0,3,4,0,8,2] [] [] t141655 = true := by
  dsimp only [t141655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176121_ok,t176122_ok,t176123_ok,t176124_ok]
  decide +kernel
def t141654 : CertTree := (.conflictDup 6 8 8 10)
theorem t141654_ok : checkTreeNode 11 72 11 [5,1,0,9,0,3,4,8,10,2] [] [] t141654 = true := by
  decide +kernel
def t141653 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t141653_ok : checkTreeNode 11 72 11 [5,1,0,9,10,3,4,8,0,2] [] [] t141653 = true := by
  decide +kernel
def t141652 : CertTree := (.advance 1 3 t176120)
theorem t141652_ok : checkTreeNode 11 72 11 [5,1,10,9,0,3,4,8,0,2] [] [] t141652 = true := by
  dsimp only [t141652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176120_ok]
  decide +kernel
def t141651 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141651_ok : checkTreeNode 11 72 11 [5,1,0,9,0,3,4,8,0,2] [10] [] t141651 = true := by
  decide +kernel
def t141650 : CertTree := (.advance 4 6 t176119)
theorem t141650_ok : checkTreeNode 11 72 11 [5,1,0,9,8,3,4,0,10,2] [] [] t141650 = true := by
  dsimp only [t141650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176119_ok]
  decide +kernel
def t141649 : CertTree := (.conflictDup 3 5 5 8)
theorem t141649_ok : checkTreeNode 11 72 11 [5,1,0,9,8,3,4,10,0,2] [] [] t141649 = true := by
  decide +kernel
def t141648 : CertTree := (.conflictDup 1 3 4 6)
theorem t141648_ok : checkTreeNode 11 72 11 [5,1,10,9,8,3,4,0,0,2] [] [] t141648 = true := by
  decide +kernel
def t141647 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141647_ok : checkTreeNode 11 72 11 [5,1,0,9,8,3,4,0,0,2] [10] [] t141647 = true := by
  decide +kernel
def t141646 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t141646_ok : checkTreeNode 11 72 11 [5,1,0,8,0,3,4,10,9,2] [] [] t141646 = true := by
  decide +kernel
def t141645 : CertTree := (.advance 8 10 t176118)
theorem t141645_ok : checkTreeNode 11 72 11 [5,1,0,8,10,3,4,0,9,2] [] [] t141645 = true := by
  dsimp only [t141645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176118_ok]
  decide +kernel
def t141644 : CertTree := (.conflictDup 1 3 8 10)
theorem t141644_ok : checkTreeNode 11 72 11 [5,1,10,8,0,3,4,0,9,2] [] [] t141644 = true := by
  decide +kernel
def t141643 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t141643_ok : checkTreeNode 11 72 11 [5,1,0,8,0,3,4,0,9,2] [10] [] t141643 = true := by
  decide +kernel
def t141642 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t141642_ok : checkTreeNode 11 72 11 [5,1,0,8,0,3,4,9,10,2] [] [] t141642 = true := by
  decide +kernel
def t141641 : CertTree := (.conflictDup 4 6 6 8)
theorem t141641_ok : checkTreeNode 11 72 11 [5,1,0,8,10,3,4,9,0,2] [] [] t141641 = true := by
  decide +kernel
def t141640 : CertTree := (.conflictDup 0 3 5 8)
theorem t141640_ok : checkTreeNode 11 72 11 [5,1,10,8,0,3,4,9,0,2] [] [] t141640 = true := by
  decide +kernel
def t141639 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t141639_ok : checkTreeNode 11 72 11 [5,1,0,8,0,3,4,9,0,2] [10] [] t141639 = true := by
  decide +kernel
def t141638 : CertTree := (.conflictDup 4 6 8 10)
theorem t141638_ok : checkTreeNode 11 72 11 [5,1,0,8,9,3,4,0,10,2] [] [] t141638 = true := by
  decide +kernel
def t141637 : CertTree := (.conflictDup 3 5 5 8)
theorem t141637_ok : checkTreeNode 11 72 11 [5,1,0,8,9,3,4,10,0,2] [] [] t141637 = true := by
  decide +kernel
def t141636 : CertTree := (.conflictDup 0 3 4 7)
theorem t141636_ok : checkTreeNode 11 72 11 [5,1,10,8,9,3,4,0,0,2] [] [] t141636 = true := by
  decide +kernel
def t141635 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141635_ok : checkTreeNode 11 72 11 [5,1,0,8,9,3,4,0,0,2] [10] [] t141635 = true := by
  decide +kernel
def t141634 : CertTree := (.branch false t176114 [(4,t176115),(7,t176116),(8,t176117)])
theorem t141634_ok : checkTreeNode 11 72 11 [5,1,9,8,0,3,4,0,0,2] [] [] t141634 = true := by
  dsimp only [t141634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176114_ok,t176115_ok,t176116_ok,t176117_ok]
  decide +kernel
def t141633 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t141633_ok : checkTreeNode 11 72 11 [5,1,8,0,0,3,4,0,10,2] [] [] t141633 = true := by
  decide +kernel
def t141632 : CertTree := (.conflictDup 0 3 6 8)
theorem t141632_ok : checkTreeNode 11 72 11 [5,1,8,0,0,3,4,10,0,2] [] [] t141632 = true := by
  decide +kernel
def t141631 : CertTree := (.dual 4 [(1,p 0x1544841c420c24420c2104),(1,p 0x5484202108)] [])
theorem t141631_ok : checkTreeNode 11 72 11 [5,1,8,0,10,3,4,0,0,2] [] [] t141631 = true := by
  decide +kernel
def t141630 : CertTree := (.branch false t176110 [(4,t176111),(7,t176112),(8,t176113)])
theorem t141630_ok : checkTreeNode 11 72 11 [5,1,8,10,0,3,4,0,0,2] [] [] t141630 = true := by
  dsimp only [t141630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176110_ok,t176111_ok,t176112_ok,t176113_ok]
  decide +kernel
def t141629 : CertTree := (.dual 30 [(1,p 0xaaa520e29062278c41852082902),(2,p 0xaaa520e21061e68a41842082102),(2,p 0x1529081a2908),(1,p 0x2929162108)] [])
theorem t141629_ok : checkTreeNode 11 72 11 [5,1,8,0,0,3,4,0,0,2] [10] [] t141629 = true := by
  decide +kernel
def t141628 : CertTree := (.branch false t176106 [(2,t176107),(3,t176108),(6,t176109)])
theorem t141628_ok : checkTreeNode 11 72 11 [5,1,0,0,4,3,0,9,8,2] [] [] t141628 = true := by
  dsimp only [t141628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176106_ok,t176107_ok,t176108_ok,t176109_ok]
  decide +kernel
def t141627 : CertTree := (.branch false t176102 [(2,t176103),(3,t176104),(7,t176105)])
theorem t141627_ok : checkTreeNode 11 72 11 [5,1,0,0,4,3,9,0,8,2] [] [] t141627 = true := by
  dsimp only [t141627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176102_ok,t176103_ok,t176104_ok,t176105_ok]
  decide +kernel
def t141626 : CertTree := (.branch false t176098 [(2,t176099),(6,t176100),(7,t176101)])
theorem t141626_ok : checkTreeNode 11 72 11 [5,1,0,9,4,3,0,0,8,2] [] [] t141626 = true := by
  dsimp only [t141626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176098_ok,t176099_ok,t176100_ok,t176101_ok]
  decide +kernel
def t141625 : CertTree := (.conflictDup 4 7 7 9)
theorem t141625_ok : checkTreeNode 11 72 11 [5,1,0,0,4,3,10,8,9,2] [] [] t141625 = true := by
  decide +kernel
def t141624 : CertTree := (.conflictDup 3 6 7 9)
theorem t141624_ok : checkTreeNode 11 72 11 [5,1,0,10,4,3,0,8,9,2] [] [] t141624 = true := by
  decide +kernel
def t141623 : CertTree := (.conflictDup 1 3 8 10)
theorem t141623_ok : checkTreeNode 11 72 11 [5,1,10,0,4,3,0,8,9,2] [] [] t141623 = true := by
  decide +kernel
def t141622 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t141622_ok : checkTreeNode 11 72 11 [5,1,0,0,4,3,0,8,9,2] [10] [] t141622 = true := by
  decide +kernel
def t141621 : CertTree := (.conflictDup 5 7 8 10)
theorem t141621_ok : checkTreeNode 11 72 11 [5,1,0,0,4,3,9,8,10,2] [] [] t141621 = true := by
  decide +kernel
def t141620 : CertTree := (.conflictDup 3 6 6 8)
theorem t141620_ok : checkTreeNode 11 72 11 [5,1,0,10,4,3,9,8,0,2] [] [] t141620 = true := by
  decide +kernel
def t141619 : CertTree := (.conflictDup 0 3 4 7)
theorem t141619_ok : checkTreeNode 11 72 11 [5,1,10,0,4,3,9,8,0,2] [] [] t141619 = true := by
  decide +kernel
def t141618 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141618_ok : checkTreeNode 11 72 11 [5,1,0,0,4,3,9,8,0,2] [10] [] t141618 = true := by
  decide +kernel
def t141617 : CertTree := (.branch false t176095 [(2,t176096),(6,t176097)])
theorem t141617_ok : checkTreeNode 11 72 11 [5,1,0,9,4,3,0,8,10,2] [] [] t141617 = true := by
  dsimp only [t141617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176095_ok,t176096_ok,t176097_ok]
  decide +kernel
def t141616 : CertTree := (.conflictDup 3 5 5 7)
theorem t141616_ok : checkTreeNode 11 72 11 [5,1,0,9,4,3,10,8,0,2] [] [] t141616 = true := by
  decide +kernel
def t141615 : CertTree := (.conflictDup 0 3 3 6)
theorem t141615_ok : checkTreeNode 11 72 11 [5,1,10,9,4,3,0,8,0,2] [] [] t141615 = true := by
  decide +kernel
def t141614 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141614_ok : checkTreeNode 11 72 11 [5,1,0,9,4,3,0,8,0,2] [10] [] t141614 = true := by
  decide +kernel
def t141613 : CertTree := (.branch false t176091 [(3,t176092),(6,t176093),(8,t176094)])
theorem t141613_ok : checkTreeNode 11 72 11 [5,1,9,0,4,3,0,8,0,2] [] [] t141613 = true := by
  dsimp only [t141613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176091_ok,t176092_ok,t176093_ok,t176094_ok]
  decide +kernel
def t141612 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t141612_ok : checkTreeNode 11 72 11 [5,1,0,0,4,3,8,9,10,2] [] [] t141612 = true := by
  decide +kernel
def t141611 : CertTree := (.conflictDup 3 6 6 8)
theorem t141611_ok : checkTreeNode 11 72 11 [5,1,0,10,4,3,8,9,0,2] [] [] t141611 = true := by
  decide +kernel
def t141610 : CertTree := (.conflictDup 1 3 5 7)
theorem t141610_ok : checkTreeNode 11 72 11 [5,1,10,0,4,3,8,9,0,2] [] [] t141610 = true := by
  decide +kernel
def t141609 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t141609_ok : checkTreeNode 11 72 11 [5,1,0,0,4,3,8,9,0,2] [10] [] t141609 = true := by
  decide +kernel
def t141608 : CertTree := (.advance 8 10 t176090)
theorem t141608_ok : checkTreeNode 11 72 11 [5,1,0,8,4,3,0,10,9,2] [] [] t141608 = true := by
  dsimp only [t141608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176090_ok]
  decide +kernel
def t141607 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t141607_ok : checkTreeNode 11 72 11 [5,1,0,8,4,3,10,0,9,2] [] [] t141607 = true := by
  decide +kernel
def t141606 : CertTree := (.conflictDup 1 3 8 10)
theorem t141606_ok : checkTreeNode 11 72 11 [5,1,10,8,4,3,0,0,9,2] [] [] t141606 = true := by
  decide +kernel
def t141605 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t141605_ok : checkTreeNode 11 72 11 [5,1,0,8,4,3,0,0,9,2] [10] [] t141605 = true := by
  decide +kernel
def t141604 : CertTree := (.conflictDup 3 5 8 10)
theorem t141604_ok : checkTreeNode 11 72 11 [5,1,0,8,4,3,0,9,10,2] [] [] t141604 = true := by
  decide +kernel
def t141603 : CertTree := (.dual 12 [(1,p 0x15292814938a498524a34618830c2)] [])
theorem t141603_ok : checkTreeNode 11 72 11 [5,1,0,8,4,3,10,9,0,2] [] [] t141603 = true := by
  decide +kernel
def t141602 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t141602_ok : checkTreeNode 11 72 11 [5,1,10,8,4,3,0,9,0,2] [] [] t141602 = true := by
  decide +kernel
def t141601 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141601_ok : checkTreeNode 11 72 11 [5,1,0,8,4,3,0,9,0,2] [10] [] t141601 = true := by
  decide +kernel
def t141600 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t141600_ok : checkTreeNode 11 72 11 [5,1,8,0,4,3,0,0,10,2] [] [] t141600 = true := by
  decide +kernel
def t141599 : CertTree := (.branch false t176086 [(3,t176087),(6,t176088),(8,t176089)])
theorem t141599_ok : checkTreeNode 11 72 11 [5,1,8,0,4,3,0,10,0,2] [] [] t141599 = true := by
  dsimp only [t141599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176086_ok,t176087_ok,t176088_ok,t176089_ok]
  decide +kernel
def t141598 : CertTree := (.dual 10007 [(455,p 0x555290714830a41488e41872083102),(2727,p 0x5484202108)] [])
theorem t141598_ok : checkTreeNode 11 72 11 [5,1,8,0,4,3,10,0,0,2] [] [] t141598 = true := by
  decide +kernel
def t141597 : CertTree := (.conflictDup 0 3 3 5)
theorem t141597_ok : checkTreeNode 11 72 11 [5,1,8,10,4,3,0,0,0,2] [] [] t141597 = true := by
  decide +kernel
def t141596 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t141596_ok : checkTreeNode 11 72 11 [5,1,8,0,4,3,0,0,0,2] [10] [] t141596 = true := by
  decide +kernel
def t102229 : CertTree := (.dual 11 [(1,p 0x44d24418820c2),(1,p 0x3cd24418818c2)] [])
theorem t102229_ok : checkTreeNode 11 72 10 [5,1,0,0,0,3,4,9,8,2] [] [] t102229 = true := by
  decide +kernel
def t102228 : CertTree := (.advance 8 10 t141656)
theorem t102228_ok : checkTreeNode 11 72 10 [5,1,0,0,9,3,4,0,8,2] [] [] t102228 = true := by
  dsimp only [t102228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141656_ok]
  decide +kernel
def t102227 : CertTree := (.advance 8 10 t141655)
theorem t102227_ok : checkTreeNode 11 72 10 [5,1,0,9,0,3,4,0,8,2] [] [] t102227 = true := by
  dsimp only [t102227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141655_ok]
  decide +kernel
def t102226 : CertTree := (.conflictDup 1 3 8 10)
theorem t102226_ok : checkTreeNode 11 72 10 [5,1,9,0,0,3,4,0,8,2] [] [] t102226 = true := by
  decide +kernel
def t102225 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t102225_ok : checkTreeNode 11 72 10 [5,1,0,0,0,3,4,0,8,2] [9] [] t102225 = true := by
  decide +kernel
def t102224 : CertTree := (.dual 9999 [(833,p 0x3cd24418820c2),(2500,p 0x1a48e18c4),(834,p 0x162108)] [])
theorem t102224_ok : checkTreeNode 11 72 10 [5,1,0,0,0,3,4,8,9,2] [] [] t102224 = true := by
  decide +kernel
def t102223 : CertTree := (.conflictDup 4 6 6 8)
theorem t102223_ok : checkTreeNode 11 72 10 [5,1,0,0,9,3,4,8,0,2] [] [] t102223 = true := by
  decide +kernel
def t102222 : CertTree := (.branch false t141651 [(2,t141652),(4,t141653),(8,t141654)])
theorem t102222_ok : checkTreeNode 11 72 10 [5,1,0,9,0,3,4,8,0,2] [] [] t102222 = true := by
  dsimp only [t102222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141651_ok,t141652_ok,t141653_ok,t141654_ok]
  decide +kernel
def t102221 : CertTree := (.conflictDup 0 3 5 8)
theorem t102221_ok : checkTreeNode 11 72 10 [5,1,9,0,0,3,4,8,0,2] [] [] t102221 = true := by
  decide +kernel
def t102220 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t102220_ok : checkTreeNode 11 72 10 [5,1,0,0,0,3,4,8,0,2] [9] [] t102220 = true := by
  decide +kernel
def t102219 : CertTree := (.conflictDup 4 6 8 10)
theorem t102219_ok : checkTreeNode 11 72 10 [5,1,0,0,8,3,4,0,9,2] [] [] t102219 = true := by
  decide +kernel
def t102218 : CertTree := (.dual 2 [(1,p 0xa4a458e18c4)] [])
theorem t102218_ok : checkTreeNode 11 72 10 [5,1,0,0,8,3,4,9,0,2] [] [] t102218 = true := by
  decide +kernel
def t102217 : CertTree := (.branch false t141647 [(2,t141648),(7,t141649),(8,t141650)])
theorem t102217_ok : checkTreeNode 11 72 10 [5,1,0,9,8,3,4,0,0,2] [] [] t102217 = true := by
  dsimp only [t102217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141647_ok,t141648_ok,t141649_ok,t141650_ok]
  decide +kernel
def t102216 : CertTree := (.conflictDup 0 3 4 7)
theorem t102216_ok : checkTreeNode 11 72 10 [5,1,9,0,8,3,4,0,0,2] [] [] t102216 = true := by
  decide +kernel
def t102215 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102215_ok : checkTreeNode 11 72 10 [5,1,0,0,8,3,4,0,0,2] [9] [] t102215 = true := by
  decide +kernel
def t102214 : CertTree := (.branch false t141643 [(2,t141644),(4,t141645),(7,t141646)])
theorem t102214_ok : checkTreeNode 11 72 10 [5,1,0,8,0,3,4,0,9,2] [] [] t102214 = true := by
  dsimp only [t102214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141643_ok,t141644_ok,t141645_ok,t141646_ok]
  decide +kernel
def t102213 : CertTree := (.branch false t141639 [(2,t141640),(4,t141641),(8,t141642)])
theorem t102213_ok : checkTreeNode 11 72 10 [5,1,0,8,0,3,4,9,0,2] [] [] t102213 = true := by
  dsimp only [t102213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141639_ok,t141640_ok,t141641_ok,t141642_ok]
  decide +kernel
def t102212 : CertTree := (.branch false t141635 [(2,t141636),(7,t141637),(8,t141638)])
theorem t102212_ok : checkTreeNode 11 72 10 [5,1,0,8,9,3,4,0,0,2] [] [] t102212 = true := by
  dsimp only [t102212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141635_ok,t141636_ok,t141637_ok,t141638_ok]
  decide +kernel
def t102211 : CertTree := (.advance 1 3 t141634)
theorem t102211_ok : checkTreeNode 11 72 10 [5,1,9,8,0,3,4,0,0,2] [] [] t102211 = true := by
  dsimp only [t102211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141634_ok]
  decide +kernel
def t102210 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t102210_ok : checkTreeNode 11 72 10 [5,1,0,8,0,3,4,0,0,2] [9] [] t102210 = true := by
  decide +kernel
def t102209 : CertTree := (.branch false t141629 [(3,t141630),(4,t141631),(7,t141632),(8,t141633)])
theorem t102209_ok : checkTreeNode 11 72 10 [5,1,8,0,0,3,4,0,0,2] [] [] t102209 = true := by
  dsimp only [t102209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141629_ok,t141630_ok,t141631_ok,t141632_ok,t141633_ok]
  decide +kernel
def t102208 : CertTree := (.advance 8 10 t141628)
theorem t102208_ok : checkTreeNode 11 72 10 [5,1,0,0,4,3,0,9,8,2] [] [] t102208 = true := by
  dsimp only [t102208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141628_ok]
  decide +kernel
def t102207 : CertTree := (.advance 8 10 t141627)
theorem t102207_ok : checkTreeNode 11 72 10 [5,1,0,0,4,3,9,0,8,2] [] [] t102207 = true := by
  dsimp only [t102207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141627_ok]
  decide +kernel
def t102206 : CertTree := (.advance 8 10 t141626)
theorem t102206_ok : checkTreeNode 11 72 10 [5,1,0,9,4,3,0,0,8,2] [] [] t102206 = true := by
  dsimp only [t102206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141626_ok]
  decide +kernel
def t102205 : CertTree := (.conflictDup 1 3 8 10)
theorem t102205_ok : checkTreeNode 11 72 10 [5,1,9,0,4,3,0,0,8,2] [] [] t102205 = true := by
  decide +kernel
def t102204 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t102204_ok : checkTreeNode 11 72 10 [5,1,0,0,4,3,0,0,8,2] [9] [] t102204 = true := by
  decide +kernel
def t102203 : CertTree := (.branch false t141622 [(2,t141623),(3,t141624),(6,t141625)])
theorem t102203_ok : checkTreeNode 11 72 10 [5,1,0,0,4,3,0,8,9,2] [] [] t102203 = true := by
  dsimp only [t102203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141622_ok,t141623_ok,t141624_ok,t141625_ok]
  decide +kernel
def t102202 : CertTree := (.branch false t141618 [(2,t141619),(3,t141620),(8,t141621)])
theorem t102202_ok : checkTreeNode 11 72 10 [5,1,0,0,4,3,9,8,0,2] [] [] t102202 = true := by
  dsimp only [t102202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141618_ok,t141619_ok,t141620_ok,t141621_ok]
  decide +kernel
def t102201 : CertTree := (.branch false t141614 [(2,t141615),(6,t141616),(8,t141617)])
theorem t102201_ok : checkTreeNode 11 72 10 [5,1,0,9,4,3,0,8,0,2] [] [] t102201 = true := by
  dsimp only [t102201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141614_ok,t141615_ok,t141616_ok,t141617_ok]
  decide +kernel
def t102200 : CertTree := (.advance 1 3 t141613)
theorem t102200_ok : checkTreeNode 11 72 10 [5,1,9,0,4,3,0,8,0,2] [] [] t102200 = true := by
  dsimp only [t102200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141613_ok]
  decide +kernel
def t102199 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t102199_ok : checkTreeNode 11 72 10 [5,1,0,0,4,3,0,8,0,2] [9] [] t102199 = true := by
  decide +kernel
def t102198 : CertTree := (.conflictDup 5 7 8 10)
theorem t102198_ok : checkTreeNode 11 72 10 [5,1,0,0,4,3,8,0,9,2] [] [] t102198 = true := by
  decide +kernel
def t102197 : CertTree := (.branch false t141609 [(2,t141610),(3,t141611),(8,t141612)])
theorem t102197_ok : checkTreeNode 11 72 10 [5,1,0,0,4,3,8,9,0,2] [] [] t102197 = true := by
  dsimp only [t102197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141609_ok,t141610_ok,t141611_ok,t141612_ok]
  decide +kernel
def t102196 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t102196_ok : checkTreeNode 11 72 10 [5,1,0,9,4,3,8,0,0,2] [] [] t102196 = true := by
  decide +kernel
def t102195 : CertTree := (.conflictDup 0 3 4 7)
theorem t102195_ok : checkTreeNode 11 72 10 [5,1,9,0,4,3,8,0,0,2] [] [] t102195 = true := by
  decide +kernel
def t102194 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t102194_ok : checkTreeNode 11 72 10 [5,1,0,0,4,3,8,0,0,2] [9] [] t102194 = true := by
  decide +kernel
def t102193 : CertTree := (.branch false t141605 [(2,t141606),(6,t141607),(7,t141608)])
theorem t102193_ok : checkTreeNode 11 72 10 [5,1,0,8,4,3,0,0,9,2] [] [] t102193 = true := by
  dsimp only [t102193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141605_ok,t141606_ok,t141607_ok,t141608_ok]
  decide +kernel
def t102192 : CertTree := (.branch false t141601 [(2,t141602),(6,t141603),(8,t141604)])
theorem t102192_ok : checkTreeNode 11 72 10 [5,1,0,8,4,3,0,9,0,2] [] [] t102192 = true := by
  dsimp only [t102192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141601_ok,t141602_ok,t141603_ok,t141604_ok]
  decide +kernel
def t102191 : CertTree := (.conflictDup 3 5 5 7)
theorem t102191_ok : checkTreeNode 11 72 10 [5,1,0,8,4,3,9,0,0,2] [] [] t102191 = true := by
  decide +kernel
def t102190 : CertTree := (.conflictDup 0 3 3 6)
theorem t102190_ok : checkTreeNode 11 72 10 [5,1,9,8,4,3,0,0,0,2] [] [] t102190 = true := by
  decide +kernel
def t102189 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t102189_ok : checkTreeNode 11 72 10 [5,1,0,8,4,3,0,0,0,2] [9] [] t102189 = true := by
  decide +kernel
def t102188 : CertTree := (.branch false t141596 [(3,t141597),(6,t141598),(7,t141599),(8,t141600)])
theorem t102188_ok : checkTreeNode 11 72 10 [5,1,8,0,4,3,0,0,0,2] [] [] t102188 = true := by
  dsimp only [t102188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141596_ok,t141597_ok,t141598_ok,t141599_ok,t141600_ok]
  decide +kernel
def t63133 : CertTree := (.branch false t102225 [(2,t102226),(3,t102227),(4,t102228),(7,t102229)])
theorem t63133_ok : checkTreeNode 11 72 9 [5,1,0,0,0,3,4,0,8,2] [] [] t63133 = true := by
  dsimp only [t63133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102225_ok,t102226_ok,t102227_ok,t102228_ok,t102229_ok]
  decide +kernel
def t63132 : CertTree := (.branch false t102220 [(2,t102221),(3,t102222),(4,t102223),(8,t102224)])
theorem t63132_ok : checkTreeNode 11 72 9 [5,1,0,0,0,3,4,8,0,2] [] [] t63132 = true := by
  dsimp only [t63132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102220_ok,t102221_ok,t102222_ok,t102223_ok,t102224_ok]
  decide +kernel
def t63131 : CertTree := (.branch false t102215 [(2,t102216),(3,t102217),(7,t102218),(8,t102219)])
theorem t63131_ok : checkTreeNode 11 72 9 [5,1,0,0,8,3,4,0,0,2] [] [] t63131 = true := by
  dsimp only [t63131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102215_ok,t102216_ok,t102217_ok,t102218_ok,t102219_ok]
  decide +kernel
def t63130 : CertTree := (.branch false t102210 [(2,t102211),(4,t102212),(7,t102213),(8,t102214)])
theorem t63130_ok : checkTreeNode 11 72 9 [5,1,0,8,0,3,4,0,0,2] [] [] t63130 = true := by
  dsimp only [t63130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102210_ok,t102211_ok,t102212_ok,t102213_ok,t102214_ok]
  decide +kernel
def t63129 : CertTree := (.advance 1 3 t102209)
theorem t63129_ok : checkTreeNode 11 72 9 [5,1,8,0,0,3,4,0,0,2] [] [] t63129 = true := by
  dsimp only [t63129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102209_ok]
  decide +kernel
def t63128 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63128_ok : checkTreeNode 11 72 9 [5,1,0,0,0,3,4,0,0,2] [8] [] t63128 = true := by
  decide +kernel
def t63127 : CertTree := (.branch false t102204 [(2,t102205),(3,t102206),(6,t102207),(7,t102208)])
theorem t63127_ok : checkTreeNode 11 72 9 [5,1,0,0,4,3,0,0,8,2] [] [] t63127 = true := by
  dsimp only [t63127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102204_ok,t102205_ok,t102206_ok,t102207_ok,t102208_ok]
  decide +kernel
def t63126 : CertTree := (.branch false t102199 [(2,t102200),(3,t102201),(6,t102202),(8,t102203)])
theorem t63126_ok : checkTreeNode 11 72 9 [5,1,0,0,4,3,0,8,0,2] [] [] t63126 = true := by
  dsimp only [t63126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102199_ok,t102200_ok,t102201_ok,t102202_ok,t102203_ok]
  decide +kernel
def t63125 : CertTree := (.branch false t102194 [(2,t102195),(3,t102196),(7,t102197),(8,t102198)])
theorem t63125_ok : checkTreeNode 11 72 9 [5,1,0,0,4,3,8,0,0,2] [] [] t63125 = true := by
  dsimp only [t63125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102194_ok,t102195_ok,t102196_ok,t102197_ok,t102198_ok]
  decide +kernel
def t63124 : CertTree := (.branch false t102189 [(2,t102190),(6,t102191),(7,t102192),(8,t102193)])
theorem t63124_ok : checkTreeNode 11 72 9 [5,1,0,8,4,3,0,0,0,2] [] [] t63124 = true := by
  dsimp only [t63124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102189_ok,t102190_ok,t102191_ok,t102192_ok,t102193_ok]
  decide +kernel
def t63123 : CertTree := (.advance 1 3 t102188)
theorem t63123_ok : checkTreeNode 11 72 9 [5,1,8,0,4,3,0,0,0,2] [] [] t63123 = true := by
  dsimp only [t63123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102188_ok]
  decide +kernel
def t63122 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t63122_ok : checkTreeNode 11 72 9 [5,1,0,0,4,3,0,0,0,2] [8] [] t63122 = true := by
  decide +kernel
def t32215 : CertTree := (.branch false t63128 [(2,t63129),(3,t63130),(4,t63131),(7,t63132),(8,t63133)])
theorem t32215_ok : checkTreeNode 11 72 8 [5,1,0,0,0,3,4,0,0,2] [] [] t32215 = true := by
  dsimp only [t32215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63128_ok,t63129_ok,t63130_ok,t63131_ok,t63132_ok,t63133_ok]
  decide +kernel
def t32214 : CertTree := (.branch false t63122 [(2,t63123),(3,t63124),(6,t63125),(7,t63126),(8,t63127)])
theorem t32214_ok : checkTreeNode 11 72 8 [5,1,0,0,4,3,0,0,0,2] [] [] t32214 = true := by
  dsimp only [t32214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63122_ok,t63123_ok,t63124_ok,t63125_ok,t63126_ok,t63127_ok]
  decide +kernel
def t13597 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t13597_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,4,0,6,2] [] [] t13597 = true := by
  decide +kernel
def t13596 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13596_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,4,6,0,2] [] [] t13596 = true := by
  decide +kernel
def t13595 : CertTree := (.dual 30 [(1,p 0x555290714830841468a310b),(2,p 0x2aa9483884185883109),(2,p 0x54a4203863107),(1,p 0x149485),(9,p 0x3)] [])
theorem t13595_ok : checkTreeNode 11 72 7 [0,1,0,5,6,3,4,0,0,2] [] [] t13595 = true := by
  decide +kernel
def t13594 : CertTree := (.conflictDup 1 3 5 7)
theorem t13594_ok : checkTreeNode 11 72 7 [0,1,6,5,0,3,4,0,0,2] [] [] t13594 = true := by
  decide +kernel
def t13593 : CertTree := (.conflictDup 0 2 5 7)
theorem t13593_ok : checkTreeNode 11 72 7 [6,1,0,5,0,3,4,0,0,2] [] [] t13593 = true := by
  decide +kernel
def t13592 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t13592_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,4,0,0,2] [6] [] t13592 = true := by
  decide +kernel
def t13591 : CertTree := (.advance 5 7 t32215)
theorem t13591_ok : checkTreeNode 11 72 7 [5,1,0,0,0,3,4,0,0,2] [] [] t13591 = true := by
  dsimp only [t13591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32215_ok]
  decide +kernel
def t13590 : CertTree := (.dual 16 [(1,p 0x2a51cc28e51e68c310b),(1,p 0xf1ce6163863107),(1,p 0x1ce7163863105),(3,p 0x5)] [])
theorem t13590_ok : checkTreeNode 11 72 7 [0,1,0,0,4,3,0,5,6,2] [] [] t13590 = true := by
  decide +kernel
def t13589 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e68a310b),(2,p 0x2a525029271a5883109),(2,p 0x152928163863107),(1,p 0x2929084205),(9,p 0x3)] [])
theorem t13589_ok : checkTreeNode 11 72 7 [0,1,0,0,4,3,6,5,0,2] [] [] t13589 = true := by
  decide +kernel
def t13588 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13588_ok : checkTreeNode 11 72 7 [0,1,0,6,4,3,0,5,0,2] [] [] t13588 = true := by
  decide +kernel
def t13587 : CertTree := (.conflictDup 1 3 4 6)
theorem t13587_ok : checkTreeNode 11 72 7 [0,1,6,0,4,3,0,5,0,2] [] [] t13587 = true := by
  decide +kernel
def t13586 : CertTree := (.conflictDup 0 2 4 6)
theorem t13586_ok : checkTreeNode 11 72 7 [6,1,0,0,4,3,0,5,0,2] [] [] t13586 = true := by
  decide +kernel
def t13585 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13585_ok : checkTreeNode 11 72 7 [0,1,0,0,4,3,0,5,0,2] [6] [] t13585 = true := by
  decide +kernel
def t13584 : CertTree := (.advance 4 6 t32214)
theorem t13584_ok : checkTreeNode 11 72 7 [5,1,0,0,4,3,0,0,0,2] [] [] t13584 = true := by
  dsimp only [t13584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32214_ok]
  decide +kernel
def t4427 : CertTree := (.conflictDup 5 7 8 10)
theorem t4427_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,4,0,5,2] [] [] t4427 = true := by
  decide +kernel
def t4426 : CertTree := (.dual 10002 [(313,p 0x15292814938a49889e68a310b),(937,p 0x15292814938a49889e4883109),(4688,p 0x3)] [])
theorem t4426_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,4,5,0,2] [] [] t4426 = true := by
  decide +kernel
def t4425 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4425_ok : checkTreeNode 11 72 6 [0,1,0,0,5,3,4,0,0,2] [] [] t4425 = true := by
  decide +kernel
def t4424 : CertTree := (.branch false t13592 [(0,t13593),(2,t13594),(4,t13595),(7,t13596),(8,t13597)])
theorem t4424_ok : checkTreeNode 11 72 6 [0,1,0,5,0,3,4,0,0,2] [] [] t4424 = true := by
  dsimp only [t4424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13592_ok,t13593_ok,t13594_ok,t13595_ok,t13596_ok,t13597_ok]
  decide +kernel
def t4423 : CertTree := (.dual 10001 [(141,p 0x1554a41c520c44f1c830e410b),(915,p 0x1554841c420c3c91083084107),(1338,p 0x1544841c420c3c91083084107),(1268,p 0xa4a45884205)] [])
theorem t4423_ok : checkTreeNode 11 72 6 [0,1,5,0,0,3,4,0,0,2] [] [] t4423 = true := by
  decide +kernel
def t4422 : CertTree := (.advance 0 2 t13591)
theorem t4422_ok : checkTreeNode 11 72 6 [5,1,0,0,0,3,4,0,0,2] [] [] t4422 = true := by
  dsimp only [t4422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13591_ok]
  decide +kernel
def t4421 : CertTree := (.dual 30 [(1,p 0x2aa94838a41889e68a310b),(2,p 0x2aa94838841879a5883109),(2,p 0x54a4206963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t4421_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,4,0,0,2] [5] [] t4421 = true := by
  decide +kernel
def t4420 : CertTree := (.conflictDup 4 6 8 10)
theorem t4420_ok : checkTreeNode 11 72 6 [0,1,0,0,4,3,0,0,5,2] [] [] t4420 = true := by
  decide +kernel
def t4419 : CertTree := (.branch false t13585 [(0,t13586),(2,t13587),(3,t13588),(6,t13589),(8,t13590)])
theorem t4419_ok : checkTreeNode 11 72 6 [0,1,0,0,4,3,0,5,0,2] [] [] t4419 = true := by
  dsimp only [t4419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13585_ok,t13586_ok,t13587_ok,t13588_ok,t13589_ok,t13590_ok]
  decide +kernel
def t4418 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t4418_ok : checkTreeNode 11 72 6 [0,1,0,0,4,3,5,0,0,2] [] [] t4418 = true := by
  decide +kernel
def t4417 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4417_ok : checkTreeNode 11 72 6 [0,1,0,5,4,3,0,0,0,2] [] [] t4417 = true := by
  decide +kernel
def t4416 : CertTree := (.dual 9999 [(714,p 0x1555528e614728f1c830c410d),(715,p 0xa908405),(714,p 0xa908403),(3571,p 0x3)] [])
theorem t4416_ok : checkTreeNode 11 72 6 [0,1,5,0,4,3,0,0,0,2] [] [] t4416 = true := by
  decide +kernel
def t4415 : CertTree := (.advance 0 2 t13584)
theorem t4415_ok : checkTreeNode 11 72 6 [5,1,0,0,4,3,0,0,0,2] [] [] t4415 = true := by
  dsimp only [t4415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13584_ok]
  decide +kernel
def t4414 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc20e51e68a310b),(2,p 0x2aaaa41cc1ce51a5883109),(2,p 0x1554f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t4414_ok : checkTreeNode 11 72 6 [0,1,0,0,4,3,0,0,0,2] [5] [] t4414 = true := by
  decide +kernel
def t1109 : CertTree := (.branch false t4421 [(0,t4422),(2,t4423),(3,t4424),(4,t4425),(7,t4426),(8,t4427)])
theorem t1109_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,4,0,0,2] [] [] t1109 = true := by
  dsimp only [t1109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4421_ok,t4422_ok,t4423_ok,t4424_ok,t4425_ok,t4426_ok,t4427_ok]
  decide +kernel
def t1108 : CertTree := (.branch false t4414 [(0,t4415),(2,t4416),(3,t4417),(6,t4418),(7,t4419),(8,t4420)])
theorem t1108_ok : checkTreeNode 11 72 5 [0,1,0,0,4,3,0,0,0,2] [] [] t1108 = true := by
  dsimp only [t1108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4414_ok,t4415_ok,t4416_ok,t4417_ok,t4418_ok,t4419_ok,t4420_ok]
  decide +kernel
end Pure11L72
