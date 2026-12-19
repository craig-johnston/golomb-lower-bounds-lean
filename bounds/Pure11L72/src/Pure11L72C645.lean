import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229845 : CertTree := (.conflictDup 2 4 6 10)
theorem t229845_ok : checkTreeNode 11 72 18 [1,2,10,17,6,8,7,11,5,4] [] [] t229845 = true := by
  decide +kernel
def t229844 : CertTree := (.dual 1 [] [])
theorem t229844_ok : checkTreeNode 11 72 18 [1,2,10,0,6,8,7,11,5,4] [17] [] t229844 = true := by
  decide +kernel
def t228491 : CertTree := (.branch false t229844 [(3,t229845)])
theorem t228491_ok : checkTreeNode 11 72 17 [1,2,10,0,6,8,7,11,5,4] [] [] t228491 = true := by
  dsimp only [t228491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229844_ok,t229845_ok]
  decide +kernel
def t228490 : CertTree := (.conflictDup 0 3 7 10)
theorem t228490_ok : checkTreeNode 11 72 17 [1,2,16,7,6,8,12,10,5,4] [11] [] t228490 = true := by
  decide +kernel
def t228489 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228489_ok : checkTreeNode 11 72 17 [1,2,0,7,6,8,12,10,5,4] [16,11] [] t228489 = true := by
  decide +kernel
def t225887 : CertTree := (.conflictDup 0 4 6 10)
theorem t225887_ok : checkTreeNode 11 72 16 [1,2,15,10,7,6,8,11,5,4] [12] [] t225887 = true := by
  decide +kernel
def t225886 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225886_ok : checkTreeNode 11 72 16 [1,2,0,10,7,6,8,11,5,4] [15,12] [] t225886 = true := by
  decide +kernel
def t225885 : CertTree := (.advance 7 9 t228491)
theorem t225885_ok : checkTreeNode 11 72 16 [1,2,10,0,6,8,7,11,5,4] [] [] t225885 = true := by
  dsimp only [t225885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228491_ok]
  decide +kernel
def t225884 : CertTree := (.conflictDup 0 5 6 10)
theorem t225884_ok : checkTreeNode 11 72 16 [1,2,15,8,6,7,12,11,5,4] [10] [] t225884 = true := by
  decide +kernel
def t225883 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225883_ok : checkTreeNode 11 72 16 [1,2,0,8,6,7,12,11,5,4] [15,10] [] t225883 = true := by
  decide +kernel
def t225882 : CertTree := (.branch false t228489 [(2,t228490)])
theorem t225882_ok : checkTreeNode 11 72 16 [1,2,0,7,6,8,12,10,5,4] [11] [] t225882 = true := by
  dsimp only [t225882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228489_ok,t228490_ok]
  decide +kernel
def t220489 : CertTree := (.branch false t225886 [(2,t225887)])
theorem t220489_ok : checkTreeNode 11 72 15 [1,2,0,10,7,6,8,11,5,4] [12] [] t220489 = true := by
  dsimp only [t220489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225886_ok,t225887_ok]
  decide +kernel
def t220488 : CertTree := (.conflictDup 1 3 7 9)
theorem t220488_ok : checkTreeNode 11 72 15 [1,2,14,8,7,6,12,11,5,4] [10] [] t220488 = true := by
  decide +kernel
def t220487 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220487_ok : checkTreeNode 11 72 15 [1,2,0,8,7,6,12,11,5,4] [14,10] [] t220487 = true := by
  decide +kernel
def t220486 : CertTree := (.advance 5 7 t225885)
theorem t220486_ok : checkTreeNode 11 72 15 [1,2,10,0,6,8,7,11,5,4] [] [] t220486 = true := by
  dsimp only [t220486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225885_ok]
  decide +kernel
def t220485 : CertTree := (.branch false t225883 [(2,t225884)])
theorem t220485_ok : checkTreeNode 11 72 15 [1,2,0,8,6,7,12,11,5,4] [10] [] t220485 = true := by
  dsimp only [t220485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225883_ok,t225884_ok]
  decide +kernel
def t220484 : CertTree := (.conflictDup 2 4 7 10)
theorem t220484_ok : checkTreeNode 11 72 15 [1,2,14,7,6,10,8,12,5,4] [11] [] t220484 = true := by
  decide +kernel
def t220483 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220483_ok : checkTreeNode 11 72 15 [1,2,0,7,6,10,8,12,5,4] [14,11] [] t220483 = true := by
  decide +kernel
def t220482 : CertTree := (.advance 7 9 t225882)
theorem t220482_ok : checkTreeNode 11 72 15 [1,2,0,7,6,8,12,10,5,4] [11] [] t220482 = true := by
  dsimp only [t220482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225882_ok]
  decide +kernel
def t208039 : CertTree := (.advance 5 7 t220489)
theorem t208039_ok : checkTreeNode 11 72 14 [1,2,0,10,7,6,8,11,5,4] [12] [] t208039 = true := by
  dsimp only [t208039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220489_ok]
  decide +kernel
def t208038 : CertTree := (.branch false t220487 [(2,t220488)])
theorem t208038_ok : checkTreeNode 11 72 14 [1,2,0,8,7,6,12,11,5,4] [10] [] t208038 = true := by
  dsimp only [t208038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220487_ok,t220488_ok]
  decide +kernel
def t208037 : CertTree := (.conflictDup 2 4 7 10)
theorem t208037_ok : checkTreeNode 11 72 14 [1,2,13,7,8,6,12,11,5,4] [10] [] t208037 = true := by
  decide +kernel
def t208036 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208036_ok : checkTreeNode 11 72 14 [1,2,0,7,8,6,12,11,5,4] [13,10] [] t208036 = true := by
  decide +kernel
def t208035 : CertTree := (.advance 4 6 t220486)
theorem t208035_ok : checkTreeNode 11 72 14 [1,2,10,0,6,8,7,11,5,4] [] [] t208035 = true := by
  dsimp only [t208035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220486_ok]
  decide +kernel
def t208034 : CertTree := (.advance 3 5 t220485)
theorem t208034_ok : checkTreeNode 11 72 14 [1,2,0,8,6,7,12,11,5,4] [10] [] t208034 = true := by
  dsimp only [t208034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220485_ok]
  decide +kernel
def t208033 : CertTree := (.branch false t220483 [(2,t220484)])
theorem t208033_ok : checkTreeNode 11 72 14 [1,2,0,7,6,10,8,12,5,4] [11] [] t208033 = true := by
  dsimp only [t208033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220483_ok,t220484_ok]
  decide +kernel
def t208032 : CertTree := (.advance 4 6 t220482)
theorem t208032_ok : checkTreeNode 11 72 14 [1,2,0,7,6,8,12,10,5,4] [11] [] t208032 = true := by
  dsimp only [t208032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220482_ok]
  decide +kernel
def t184511 : CertTree := (.conflictDup 4 7 7 10)
theorem t184511_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,7,12,5,4] [11] [] t184511 = true := by
  decide +kernel
def t184510 : CertTree := (.conflictDup 1 3 4 6)
theorem t184510_ok : checkTreeNode 11 72 13 [1,2,12,10,8,6,7,0,5,4] [11] [] t184510 = true := by
  decide +kernel
def t184509 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184509_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,7,0,5,4] [12,11] [] t184509 = true := by
  decide +kernel
def t184508 : CertTree := (.conflictDup 4 7 7 10)
theorem t184508_ok : checkTreeNode 11 72 13 [1,2,0,11,8,6,7,12,5,4] [10] [] t184508 = true := by
  decide +kernel
def t184507 : CertTree := (.conflictDup 1 3 4 6)
theorem t184507_ok : checkTreeNode 11 72 13 [1,2,12,11,8,6,7,0,5,4] [10] [] t184507 = true := by
  decide +kernel
def t184506 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184506_ok : checkTreeNode 11 72 13 [1,2,0,11,8,6,7,0,5,4] [12,10] [] t184506 = true := by
  decide +kernel
def t184505 : CertTree := (.conflictDup 3 6 6 9)
theorem t184505_ok : checkTreeNode 11 72 13 [1,2,0,8,10,6,7,12,5,4] [11] [] t184505 = true := by
  decide +kernel
def t184504 : CertTree := (.conflictDup 0 4 4 7)
theorem t184504_ok : checkTreeNode 11 72 13 [1,2,12,8,10,6,7,0,5,4] [11] [] t184504 = true := by
  decide +kernel
def t184503 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184503_ok : checkTreeNode 11 72 13 [1,2,0,8,10,6,7,0,5,4] [12,11] [] t184503 = true := by
  decide +kernel
def t184502 : CertTree := (.conflictDup 4 6 7 9)
theorem t184502_ok : checkTreeNode 11 72 13 [1,2,0,8,11,6,7,12,5,4] [10] [] t184502 = true := by
  decide +kernel
def t184501 : CertTree := (.dual 5 [(1,p 0x2a420e),(1,p 0x4210)] [])
theorem t184501_ok : checkTreeNode 11 72 13 [1,2,12,8,11,6,7,0,5,4] [10] [] t184501 = true := by
  decide +kernel
def t184500 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184500_ok : checkTreeNode 11 72 13 [1,2,0,8,11,6,7,0,5,4] [12,10] [] t184500 = true := by
  decide +kernel
def t184499 : CertTree := (.conflictDup 1 4 6 9)
theorem t184499_ok : checkTreeNode 11 72 13 [1,2,12,10,7,6,8,11,5,4] [] [] t184499 = true := by
  decide +kernel
def t184498 : CertTree := (.advance 4 6 t208039)
theorem t184498_ok : checkTreeNode 11 72 13 [1,2,0,10,7,6,8,11,5,4] [12] [] t184498 = true := by
  dsimp only [t184498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208039_ok]
  decide +kernel
def t184497 : CertTree := (.conflictDup 4 7 7 10)
theorem t184497_ok : checkTreeNode 11 72 13 [1,2,0,10,7,6,8,12,5,4] [11] [] t184497 = true := by
  decide +kernel
def t184496 : CertTree := (.conflictDup 1 3 5 7)
theorem t184496_ok : checkTreeNode 11 72 13 [1,2,12,10,7,6,8,0,5,4] [11] [] t184496 = true := by
  decide +kernel
def t184495 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184495_ok : checkTreeNode 11 72 13 [1,2,0,10,7,6,8,0,5,4] [12,11] [] t184495 = true := by
  decide +kernel
def t184494 : CertTree := (.conflictDup 3 6 7 10)
theorem t184494_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,10,12,5,4] [11] [] t184494 = true := by
  decide +kernel
def t184493 : CertTree := (.conflictDup 0 4 4 7)
theorem t184493_ok : checkTreeNode 11 72 13 [1,2,12,8,7,6,10,0,5,4] [11] [] t184493 = true := by
  decide +kernel
def t184492 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184492_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,10,0,5,4] [12,11] [] t184492 = true := by
  decide +kernel
def t184491 : CertTree := (.advance 4 6 t208038)
theorem t184491_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,12,11,5,4] [10] [] t184491 = true := by
  dsimp only [t184491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208038_ok]
  decide +kernel
def t184490 : CertTree := (.conflictDup 2 4 7 10)
theorem t184490_ok : checkTreeNode 11 72 13 [1,2,12,8,7,6,0,11,5,4] [10] [] t184490 = true := by
  decide +kernel
def t184489 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t184489_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,0,11,5,4] [12,10] [] t184489 = true := by
  decide +kernel
def t184488 : CertTree := (.conflictDup 3 6 7 10)
theorem t184488_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,11,12,5,4] [10] [] t184488 = true := by
  decide +kernel
def t184487 : CertTree := (.conflictDup 0 3 3 5)
theorem t184487_ok : checkTreeNode 11 72 13 [1,2,12,8,7,6,11,0,5,4] [10] [] t184487 = true := by
  decide +kernel
def t184486 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184486_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,11,0,5,4] [12,10] [] t184486 = true := by
  decide +kernel
def t184485 : CertTree := (.conflictDup 3 5 7 9)
theorem t184485_ok : checkTreeNode 11 72 13 [1,2,0,7,10,6,8,12,5,4] [11] [] t184485 = true := by
  decide +kernel
def t184484 : CertTree := (.conflictDup 1 3 5 7)
theorem t184484_ok : checkTreeNode 11 72 13 [1,2,12,7,10,6,8,0,5,4] [11] [] t184484 = true := by
  decide +kernel
def t184483 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184483_ok : checkTreeNode 11 72 13 [1,2,0,7,10,6,8,0,5,4] [12,11] [] t184483 = true := by
  decide +kernel
def t184482 : CertTree := (.conflictDup 4 6 7 9)
theorem t184482_ok : checkTreeNode 11 72 13 [1,2,0,7,11,6,8,12,5,4] [10] [] t184482 = true := by
  decide +kernel
def t184481 : CertTree := (.conflictDup 1 3 5 7)
theorem t184481_ok : checkTreeNode 11 72 13 [1,2,12,7,11,6,8,0,5,4] [10] [] t184481 = true := by
  decide +kernel
def t184480 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184480_ok : checkTreeNode 11 72 13 [1,2,0,7,11,6,8,0,5,4] [12,10] [] t184480 = true := by
  decide +kernel
def t184479 : CertTree := (.conflictDup 3 6 7 10)
theorem t184479_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,10,12,5,4] [11] [] t184479 = true := by
  decide +kernel
def t184478 : CertTree := (.conflictDup 1 3 4 6)
theorem t184478_ok : checkTreeNode 11 72 13 [1,2,12,7,8,6,10,0,5,4] [11] [] t184478 = true := by
  decide +kernel
def t184477 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184477_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,10,0,5,4] [12,11] [] t184477 = true := by
  decide +kernel
def t184476 : CertTree := (.branch false t208036 [(2,t208037)])
theorem t184476_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,12,11,5,4] [10] [] t184476 = true := by
  dsimp only [t184476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208036_ok,t208037_ok]
  decide +kernel
def t184475 : CertTree := (.conflictDup 1 3 4 6)
theorem t184475_ok : checkTreeNode 11 72 13 [1,2,12,7,8,6,0,11,5,4] [10] [] t184475 = true := by
  decide +kernel
def t184474 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t184474_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,0,11,5,4] [12,10] [] t184474 = true := by
  decide +kernel
def t184473 : CertTree := (.conflictDup 3 6 7 10)
theorem t184473_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,11,12,5,4] [10] [] t184473 = true := by
  decide +kernel
def t184472 : CertTree := (.conflictDup 1 3 4 6)
theorem t184472_ok : checkTreeNode 11 72 13 [1,2,12,7,8,6,11,0,5,4] [10] [] t184472 = true := by
  decide +kernel
def t184471 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184471_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,11,0,5,4] [12,10] [] t184471 = true := by
  decide +kernel
def t184470 : CertTree := (.conflictDup 4 7 7 10)
theorem t184470_ok : checkTreeNode 11 72 13 [1,2,0,10,6,8,7,12,5,4] [11] [] t184470 = true := by
  decide +kernel
def t184469 : CertTree := (.conflictDup 0 3 5 7)
theorem t184469_ok : checkTreeNode 11 72 13 [1,2,12,10,6,8,7,0,5,4] [11] [] t184469 = true := by
  decide +kernel
def t184468 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184468_ok : checkTreeNode 11 72 13 [1,2,0,10,6,8,7,0,5,4] [12,11] [] t184468 = true := by
  decide +kernel
def t184467 : CertTree := (.advance 0 3 t208035)
theorem t184467_ok : checkTreeNode 11 72 13 [1,2,10,0,6,8,7,11,5,4] [] [] t184467 = true := by
  dsimp only [t184467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208035_ok]
  decide +kernel
def t184466 : CertTree := (.conflictDup 4 7 7 10)
theorem t184466_ok : checkTreeNode 11 72 13 [1,2,0,11,6,8,7,12,5,4] [10] [] t184466 = true := by
  decide +kernel
def t184465 : CertTree := (.conflictDup 0 3 5 7)
theorem t184465_ok : checkTreeNode 11 72 13 [1,2,12,11,6,8,7,0,5,4] [10] [] t184465 = true := by
  decide +kernel
def t184464 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184464_ok : checkTreeNode 11 72 13 [1,2,0,11,6,8,7,0,5,4] [12,10] [] t184464 = true := by
  decide +kernel
def t184463 : CertTree := (.conflictDup 5 7 7 10)
theorem t184463_ok : checkTreeNode 11 72 13 [1,2,0,8,6,12,7,10,5,4] [11] [] t184463 = true := by
  decide +kernel
def t184462 : CertTree := (.conflictDup 0 3 7 9)
theorem t184462_ok : checkTreeNode 11 72 13 [1,2,12,8,6,0,7,10,5,4] [11] [] t184462 = true := by
  decide +kernel
def t184461 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184461_ok : checkTreeNode 11 72 13 [1,2,0,8,6,0,7,10,5,4] [12,11] [] t184461 = true := by
  decide +kernel
def t184460 : CertTree := (.conflictDup 5 7 7 9)
theorem t184460_ok : checkTreeNode 11 72 13 [1,2,0,8,6,10,7,12,5,4] [11] [] t184460 = true := by
  decide +kernel
def t184459 : CertTree := (.conflictDup 0 4 4 7)
theorem t184459_ok : checkTreeNode 11 72 13 [1,2,12,8,6,10,7,0,5,4] [11] [] t184459 = true := by
  decide +kernel
def t184458 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184458_ok : checkTreeNode 11 72 13 [1,2,0,8,6,10,7,0,5,4] [12,11] [] t184458 = true := by
  decide +kernel
def t184457 : CertTree := (.conflictDup 4 6 6 8)
theorem t184457_ok : checkTreeNode 11 72 13 [1,2,0,8,6,12,7,11,5,4] [10] [] t184457 = true := by
  decide +kernel
def t184456 : CertTree := (.conflictDup 2 4 7 10)
theorem t184456_ok : checkTreeNode 11 72 13 [1,2,12,8,6,0,7,11,5,4] [10] [] t184456 = true := by
  decide +kernel
def t184455 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184455_ok : checkTreeNode 11 72 13 [1,2,0,8,6,0,7,11,5,4] [12,10] [] t184455 = true := by
  decide +kernel
def t184454 : CertTree := (.conflictDup 4 6 7 9)
theorem t184454_ok : checkTreeNode 11 72 13 [1,2,0,8,6,11,7,12,5,4] [10] [] t184454 = true := by
  decide +kernel
def t184453 : CertTree := (.conflictDup 1 3 3 5)
theorem t184453_ok : checkTreeNode 11 72 13 [1,2,12,8,6,11,7,0,5,4] [10] [] t184453 = true := by
  decide +kernel
def t184452 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184452_ok : checkTreeNode 11 72 13 [1,2,0,8,6,11,7,0,5,4] [12,10] [] t184452 = true := by
  decide +kernel
def t184451 : CertTree := (.conflictDup 4 7 7 10)
theorem t184451_ok : checkTreeNode 11 72 13 [1,2,0,10,6,7,8,12,5,4] [11] [] t184451 = true := by
  decide +kernel
def t184450 : CertTree := (.conflictDup 0 3 5 7)
theorem t184450_ok : checkTreeNode 11 72 13 [1,2,12,10,6,7,8,0,5,4] [11] [] t184450 = true := by
  decide +kernel
def t184449 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184449_ok : checkTreeNode 11 72 13 [1,2,0,10,6,7,8,0,5,4] [12,11] [] t184449 = true := by
  decide +kernel
def t184448 : CertTree := (.conflictDup 5 7 7 10)
theorem t184448_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,12,10,5,4] [11] [] t184448 = true := by
  decide +kernel
def t184447 : CertTree := (.conflictDup 0 3 7 9)
theorem t184447_ok : checkTreeNode 11 72 13 [1,2,12,8,6,7,0,10,5,4] [11] [] t184447 = true := by
  decide +kernel
def t184446 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t184446_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,0,10,5,4] [12,11] [] t184446 = true := by
  decide +kernel
def t184445 : CertTree := (.conflictDup 3 6 7 10)
theorem t184445_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,10,12,5,4] [11] [] t184445 = true := by
  decide +kernel
def t184444 : CertTree := (.conflictDup 0 4 4 7)
theorem t184444_ok : checkTreeNode 11 72 13 [1,2,12,8,6,7,10,0,5,4] [11] [] t184444 = true := by
  decide +kernel
def t184443 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184443_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,10,0,5,4] [12,11] [] t184443 = true := by
  decide +kernel
def t184442 : CertTree := (.advance 4 6 t208034)
theorem t184442_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,12,11,5,4] [10] [] t184442 = true := by
  dsimp only [t184442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208034_ok]
  decide +kernel
def t184441 : CertTree := (.conflictDup 2 4 7 10)
theorem t184441_ok : checkTreeNode 11 72 13 [1,2,12,8,6,7,0,11,5,4] [10] [] t184441 = true := by
  decide +kernel
def t184440 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t184440_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,0,11,5,4] [12,10] [] t184440 = true := by
  decide +kernel
def t184439 : CertTree := (.conflictDup 3 6 7 10)
theorem t184439_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,11,12,5,4] [10] [] t184439 = true := by
  decide +kernel
def t184438 : CertTree := (.conflictDup 1 3 3 5)
theorem t184438_ok : checkTreeNode 11 72 13 [1,2,12,8,6,7,11,0,5,4] [10] [] t184438 = true := by
  decide +kernel
def t184437 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184437_ok : checkTreeNode 11 72 13 [1,2,0,8,6,7,11,0,5,4] [12,10] [] t184437 = true := by
  decide +kernel
def t184436 : CertTree := (.conflictDup 4 6 6 8)
theorem t184436_ok : checkTreeNode 11 72 13 [1,2,0,7,6,12,8,10,5,4] [11] [] t184436 = true := by
  decide +kernel
def t184435 : CertTree := (.conflictDup 2 4 7 10)
theorem t184435_ok : checkTreeNode 11 72 13 [1,2,12,7,6,0,8,10,5,4] [11] [] t184435 = true := by
  decide +kernel
def t184434 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184434_ok : checkTreeNode 11 72 13 [1,2,0,7,6,0,8,10,5,4] [12,11] [] t184434 = true := by
  decide +kernel
def t184433 : CertTree := (.advance 3 5 t208033)
theorem t184433_ok : checkTreeNode 11 72 13 [1,2,0,7,6,10,8,12,5,4] [11] [] t184433 = true := by
  dsimp only [t184433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208033_ok]
  decide +kernel
def t184432 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t184432_ok : checkTreeNode 11 72 13 [1,2,12,7,6,10,8,0,5,4] [11] [] t184432 = true := by
  decide +kernel
def t184431 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184431_ok : checkTreeNode 11 72 13 [1,2,0,7,6,10,8,0,5,4] [12,11] [] t184431 = true := by
  decide +kernel
def t184430 : CertTree := (.conflictDup 5 7 7 10)
theorem t184430_ok : checkTreeNode 11 72 13 [1,2,0,7,6,12,8,11,5,4] [10] [] t184430 = true := by
  decide +kernel
def t184429 : CertTree := (.conflictDup 0 5 6 10)
theorem t184429_ok : checkTreeNode 11 72 13 [1,2,12,7,6,0,8,11,5,4] [10] [] t184429 = true := by
  decide +kernel
def t184428 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184428_ok : checkTreeNode 11 72 13 [1,2,0,7,6,0,8,11,5,4] [12,10] [] t184428 = true := by
  decide +kernel
def t184427 : CertTree := (.conflictDup 4 6 7 9)
theorem t184427_ok : checkTreeNode 11 72 13 [1,2,0,7,6,11,8,12,5,4] [10] [] t184427 = true := by
  decide +kernel
def t184426 : CertTree := (.conflictDup 2 4 5 7)
theorem t184426_ok : checkTreeNode 11 72 13 [1,2,12,7,6,11,8,0,5,4] [10] [] t184426 = true := by
  decide +kernel
def t184425 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184425_ok : checkTreeNode 11 72 13 [1,2,0,7,6,11,8,0,5,4] [12,10] [] t184425 = true := by
  decide +kernel
def t184424 : CertTree := (.advance 3 5 t208032)
theorem t184424_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,12,10,5,4] [11] [] t184424 = true := by
  dsimp only [t184424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208032_ok]
  decide +kernel
def t184423 : CertTree := (.conflictDup 2 4 7 10)
theorem t184423_ok : checkTreeNode 11 72 13 [1,2,12,7,6,8,0,10,5,4] [11] [] t184423 = true := by
  decide +kernel
def t184422 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t184422_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,0,10,5,4] [12,11] [] t184422 = true := by
  decide +kernel
def t184421 : CertTree := (.conflictDup 3 6 7 10)
theorem t184421_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,10,12,5,4] [11] [] t184421 = true := by
  decide +kernel
def t184420 : CertTree := (.conflictDup 1 3 4 6)
theorem t184420_ok : checkTreeNode 11 72 13 [1,2,12,7,6,8,10,0,5,4] [11] [] t184420 = true := by
  decide +kernel
def t184419 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184419_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,10,0,5,4] [12,11] [] t184419 = true := by
  decide +kernel
def t184418 : CertTree := (.conflictDup 5 7 7 10)
theorem t184418_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,12,11,5,4] [10] [] t184418 = true := by
  decide +kernel
def t184417 : CertTree := (.conflictDup 1 3 4 6)
theorem t184417_ok : checkTreeNode 11 72 13 [1,2,12,7,6,8,0,11,5,4] [10] [] t184417 = true := by
  decide +kernel
def t184416 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t184416_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,0,11,5,4] [12,10] [] t184416 = true := by
  decide +kernel
def t184415 : CertTree := (.conflictDup 3 6 7 10)
theorem t184415_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,11,12,5,4] [10] [] t184415 = true := by
  decide +kernel
def t184414 : CertTree := (.conflictDup 2 4 5 7)
theorem t184414_ok : checkTreeNode 11 72 13 [1,2,12,7,6,8,11,0,5,4] [10] [] t184414 = true := by
  decide +kernel
def t184413 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184413_ok : checkTreeNode 11 72 13 [1,2,0,7,6,8,11,0,5,4] [12,10] [] t184413 = true := by
  decide +kernel
def t152472 : CertTree := (.conflictDup 3 5 5 8)
theorem t152472_ok : checkTreeNode 11 72 12 [1,2,0,10,11,6,8,7,5,4] [] [] t152472 = true := by
  decide +kernel
def t152471 : CertTree := (.conflictDup 0 4 6 10)
theorem t152471_ok : checkTreeNode 11 72 12 [1,2,11,10,0,6,8,7,5,4] [] [] t152471 = true := by
  decide +kernel
def t152470 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t152470_ok : checkTreeNode 11 72 12 [1,2,0,10,0,6,8,7,5,4] [11] [] t152470 = true := by
  decide +kernel
def t152469 : CertTree := (.conflictDup 3 5 6 8)
theorem t152469_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,11,7,5,4] [] [] t152469 = true := by
  decide +kernel
def t152468 : CertTree := (.conflictDup 0 3 4 6)
theorem t152468_ok : checkTreeNode 11 72 12 [1,2,11,10,8,6,0,7,5,4] [] [] t152468 = true := by
  decide +kernel
def t152467 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t152467_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,0,7,5,4] [11] [] t152467 = true := by
  decide +kernel
def t152466 : CertTree := (.conflictDup 3 5 7 10)
theorem t152466_ok : checkTreeNode 11 72 12 [1,2,0,11,8,6,7,10,5,4] [] [] t152466 = true := by
  decide +kernel
def t152465 : CertTree := (.conflictDup 1 3 5 7)
theorem t152465_ok : checkTreeNode 11 72 12 [1,2,11,0,8,6,7,10,5,4] [] [] t152465 = true := by
  decide +kernel
def t152464 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t152464_ok : checkTreeNode 11 72 12 [1,2,0,0,8,6,7,10,5,4] [11] [] t152464 = true := by
  decide +kernel
def t152463 : CertTree := (.conflictDup 3 5 6 8)
theorem t152463_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,7,11,5,4] [] [] t152463 = true := by
  decide +kernel
def t152462 : CertTree := (.conflictDup 1 3 5 7)
theorem t152462_ok : checkTreeNode 11 72 12 [1,2,11,10,8,6,7,0,5,4] [] [] t152462 = true := by
  decide +kernel
def t152461 : CertTree := (.branch false t184509 [(2,t184510),(7,t184511)])
theorem t152461_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,7,0,5,4] [11] [] t152461 = true := by
  dsimp only [t152461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184509_ok,t184510_ok,t184511_ok]
  decide +kernel
def t152460 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t152460_ok : checkTreeNode 11 72 12 [1,2,0,0,8,6,7,11,5,4] [10] [] t152460 = true := by
  decide +kernel
def t152459 : CertTree := (.branch false t184506 [(2,t184507),(7,t184508)])
theorem t152459_ok : checkTreeNode 11 72 12 [1,2,0,11,8,6,7,0,5,4] [10] [] t152459 = true := by
  dsimp only [t152459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184506_ok,t184507_ok,t184508_ok]
  decide +kernel
def t152458 : CertTree := (.conflictDup 1 3 5 7)
theorem t152458_ok : checkTreeNode 11 72 12 [1,2,11,0,8,6,7,0,5,4] [10] [] t152458 = true := by
  decide +kernel
def t152457 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t152457_ok : checkTreeNode 11 72 12 [1,2,0,0,8,6,7,0,5,4] [11,10] [] t152457 = true := by
  decide +kernel
def t152456 : CertTree := (.conflictDup 3 5 7 10)
theorem t152456_ok : checkTreeNode 11 72 12 [1,2,0,8,11,6,7,10,5,4] [] [] t152456 = true := by
  decide +kernel
def t152455 : CertTree := (.conflictDup 2 4 7 10)
theorem t152455_ok : checkTreeNode 11 72 12 [1,2,11,8,0,6,7,10,5,4] [] [] t152455 = true := by
  decide +kernel
def t152454 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t152454_ok : checkTreeNode 11 72 12 [1,2,0,8,0,6,7,10,5,4] [11] [] t152454 = true := by
  decide +kernel
def t152453 : CertTree := (.conflictDup 4 6 7 9)
theorem t152453_ok : checkTreeNode 11 72 12 [1,2,0,8,10,6,7,11,5,4] [] [] t152453 = true := by
  decide +kernel
def t152452 : CertTree := (.conflictDup 1 3 5 7)
theorem t152452_ok : checkTreeNode 11 72 12 [1,2,11,8,10,6,7,0,5,4] [] [] t152452 = true := by
  decide +kernel
def t152451 : CertTree := (.branch false t184503 [(2,t184504),(7,t184505)])
theorem t152451_ok : checkTreeNode 11 72 12 [1,2,0,8,10,6,7,0,5,4] [11] [] t152451 = true := by
  dsimp only [t152451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184503_ok,t184504_ok,t184505_ok]
  decide +kernel
def t152450 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t152450_ok : checkTreeNode 11 72 12 [1,2,0,8,0,6,7,11,5,4] [10] [] t152450 = true := by
  decide +kernel
def t152449 : CertTree := (.branch false t184500 [(2,t184501),(7,t184502)])
theorem t152449_ok : checkTreeNode 11 72 12 [1,2,0,8,11,6,7,0,5,4] [10] [] t152449 = true := by
  dsimp only [t152449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184500_ok,t184501_ok,t184502_ok]
  decide +kernel
def t152448 : CertTree := (.conflictDup 1 3 5 7)
theorem t152448_ok : checkTreeNode 11 72 12 [1,2,11,8,0,6,7,0,5,4] [10] [] t152448 = true := by
  decide +kernel
def t152447 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t152447_ok : checkTreeNode 11 72 12 [1,2,0,8,0,6,7,0,5,4] [11,10] [] t152447 = true := by
  decide +kernel
def t152446 : CertTree := (.conflictDup 3 5 6 8)
theorem t152446_ok : checkTreeNode 11 72 12 [1,2,0,11,7,6,8,10,5,4] [] [] t152446 = true := by
  decide +kernel
def t152445 : CertTree := (.conflictDup 0 3 5 7)
theorem t152445_ok : checkTreeNode 11 72 12 [1,2,11,0,7,6,8,10,5,4] [] [] t152445 = true := by
  decide +kernel
def t152444 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t152444_ok : checkTreeNode 11 72 12 [1,2,0,0,7,6,8,10,5,4] [11] [] t152444 = true := by
  decide +kernel
def t152443 : CertTree := (.branch false t184498 [(2,t184499)])
theorem t152443_ok : checkTreeNode 11 72 12 [1,2,0,10,7,6,8,11,5,4] [] [] t152443 = true := by
  dsimp only [t152443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184498_ok,t184499_ok]
  decide +kernel
def t152442 : CertTree := (.conflictDup 0 3 5 7)
theorem t152442_ok : checkTreeNode 11 72 12 [1,2,11,10,7,6,8,0,5,4] [] [] t152442 = true := by
  decide +kernel
def t152441 : CertTree := (.branch false t184495 [(2,t184496),(7,t184497)])
theorem t152441_ok : checkTreeNode 11 72 12 [1,2,0,10,7,6,8,0,5,4] [11] [] t152441 = true := by
  dsimp only [t152441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184495_ok,t184496_ok,t184497_ok]
  decide +kernel
def t152440 : CertTree := (.conflictDup 5 7 7 9)
theorem t152440_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,10,11,5,4] [] [] t152440 = true := by
  decide +kernel
def t152439 : CertTree := (.conflictDup 1 3 4 6)
theorem t152439_ok : checkTreeNode 11 72 12 [1,2,11,8,7,6,10,0,5,4] [] [] t152439 = true := by
  decide +kernel
def t152438 : CertTree := (.branch false t184492 [(2,t184493),(7,t184494)])
theorem t152438_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,10,0,5,4] [11] [] t152438 = true := by
  dsimp only [t152438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184492_ok,t184493_ok,t184494_ok]
  decide +kernel
def t152437 : CertTree := (.branch false t184489 [(2,t184490),(6,t184491)])
theorem t152437_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,0,11,5,4] [10] [] t152437 = true := by
  dsimp only [t152437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184489_ok,t184490_ok,t184491_ok]
  decide +kernel
def t152436 : CertTree := (.branch false t184486 [(2,t184487),(7,t184488)])
theorem t152436_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,11,0,5,4] [10] [] t152436 = true := by
  dsimp only [t152436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184486_ok,t184487_ok,t184488_ok]
  decide +kernel
def t152435 : CertTree := (.conflictDup 1 3 4 6)
theorem t152435_ok : checkTreeNode 11 72 12 [1,2,11,8,7,6,0,0,5,4] [10] [] t152435 = true := by
  decide +kernel
def t152434 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t152434_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,0,0,5,4] [11,10] [] t152434 = true := by
  decide +kernel
def t152433 : CertTree := (.conflictDup 4 6 7 10)
theorem t152433_ok : checkTreeNode 11 72 12 [1,2,0,7,11,6,10,8,5,4] [] [] t152433 = true := by
  decide +kernel
def t152432 : CertTree := (.conflictDup 1 3 7 9)
theorem t152432_ok : checkTreeNode 11 72 12 [1,2,11,7,0,6,10,8,5,4] [] [] t152432 = true := by
  decide +kernel
def t152431 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t152431_ok : checkTreeNode 11 72 12 [1,2,0,7,0,6,10,8,5,4] [11] [] t152431 = true := by
  decide +kernel
def t152430 : CertTree := (.conflictDup 3 5 6 8)
theorem t152430_ok : checkTreeNode 11 72 12 [1,2,0,7,11,6,8,10,5,4] [] [] t152430 = true := by
  decide +kernel
def t152429 : CertTree := (.conflictDup 2 4 6 8)
theorem t152429_ok : checkTreeNode 11 72 12 [1,2,11,7,0,6,8,10,5,4] [] [] t152429 = true := by
  decide +kernel
def t152428 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t152428_ok : checkTreeNode 11 72 12 [1,2,0,7,0,6,8,10,5,4] [11] [] t152428 = true := by
  decide +kernel
def t152427 : CertTree := (.conflictDup 4 6 7 9)
theorem t152427_ok : checkTreeNode 11 72 12 [1,2,0,7,10,6,8,11,5,4] [] [] t152427 = true := by
  decide +kernel
def t152426 : CertTree := (.conflictDup 0 3 5 7)
theorem t152426_ok : checkTreeNode 11 72 12 [1,2,11,7,10,6,8,0,5,4] [] [] t152426 = true := by
  decide +kernel
def t152425 : CertTree := (.branch false t184483 [(2,t184484),(7,t184485)])
theorem t152425_ok : checkTreeNode 11 72 12 [1,2,0,7,10,6,8,0,5,4] [11] [] t152425 = true := by
  dsimp only [t152425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184483_ok,t184484_ok,t184485_ok]
  decide +kernel
def t152424 : CertTree := (.conflictDup 0 4 7 10)
theorem t152424_ok : checkTreeNode 11 72 12 [1,2,10,7,0,6,8,11,5,4] [] [] t152424 = true := by
  decide +kernel
def t152423 : CertTree := (.conflictDup 2 4 4 6)
theorem t152423_ok : checkTreeNode 11 72 12 [1,2,10,7,11,6,8,0,5,4] [] [] t152423 = true := by
  decide +kernel
def t152422 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t152422_ok : checkTreeNode 11 72 12 [1,2,10,7,0,6,8,0,5,4] [11] [] t152422 = true := by
  decide +kernel
def t152421 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t152421_ok : checkTreeNode 11 72 12 [1,2,0,7,0,6,8,11,5,4] [10] [] t152421 = true := by
  decide +kernel
def t152420 : CertTree := (.branch false t184480 [(2,t184481),(7,t184482)])
theorem t152420_ok : checkTreeNode 11 72 12 [1,2,0,7,11,6,8,0,5,4] [10] [] t152420 = true := by
  dsimp only [t152420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184480_ok,t184481_ok,t184482_ok]
  decide +kernel
def t152419 : CertTree := (.conflictDup 0 3 5 7)
theorem t152419_ok : checkTreeNode 11 72 12 [1,2,11,7,0,6,8,0,5,4] [10] [] t152419 = true := by
  decide +kernel
def t152418 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t152418_ok : checkTreeNode 11 72 12 [1,2,0,7,0,6,8,0,5,4] [11,10] [] t152418 = true := by
  decide +kernel
def t152417 : CertTree := (.conflictDup 5 7 7 9)
theorem t152417_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,10,11,5,4] [] [] t152417 = true := by
  decide +kernel
def t152416 : CertTree := (.conflictDup 0 3 4 6)
theorem t152416_ok : checkTreeNode 11 72 12 [1,2,11,7,8,6,10,0,5,4] [] [] t152416 = true := by
  decide +kernel
def t152415 : CertTree := (.branch false t184477 [(2,t184478),(7,t184479)])
theorem t152415_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,10,0,5,4] [11] [] t152415 = true := by
  dsimp only [t152415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184477_ok,t184478_ok,t184479_ok]
  decide +kernel
def t152414 : CertTree := (.conflictDup 0 4 7 10)
theorem t152414_ok : checkTreeNode 11 72 12 [1,2,10,7,8,6,0,11,5,4] [] [] t152414 = true := by
  decide +kernel
def t152413 : CertTree := (.conflictDup 2 4 5 7)
theorem t152413_ok : checkTreeNode 11 72 12 [1,2,10,7,8,6,11,0,5,4] [] [] t152413 = true := by
  decide +kernel
def t152412 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t152412_ok : checkTreeNode 11 72 12 [1,2,10,7,8,6,0,0,5,4] [11] [] t152412 = true := by
  decide +kernel
def t152411 : CertTree := (.branch false t184474 [(2,t184475),(6,t184476)])
theorem t152411_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,0,11,5,4] [10] [] t152411 = true := by
  dsimp only [t152411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184474_ok,t184475_ok,t184476_ok]
  decide +kernel
def t152410 : CertTree := (.branch false t184471 [(2,t184472),(7,t184473)])
theorem t152410_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,11,0,5,4] [10] [] t152410 = true := by
  dsimp only [t152410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184471_ok,t184472_ok,t184473_ok]
  decide +kernel
def t152409 : CertTree := (.conflictDup 0 3 4 6)
theorem t152409_ok : checkTreeNode 11 72 12 [1,2,11,7,8,6,0,0,5,4] [10] [] t152409 = true := by
  decide +kernel
def t152408 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t152408_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,0,0,5,4] [11,10] [] t152408 = true := by
  decide +kernel
def t152407 : CertTree := (.conflictDup 3 5 6 8)
theorem t152407_ok : checkTreeNode 11 72 12 [1,2,0,11,6,8,10,7,5,4] [] [] t152407 = true := by
  decide +kernel
def t152406 : CertTree := (.conflictDup 0 3 4 6)
theorem t152406_ok : checkTreeNode 11 72 12 [1,2,11,0,6,8,10,7,5,4] [] [] t152406 = true := by
  decide +kernel
def t152405 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t152405_ok : checkTreeNode 11 72 12 [1,2,0,0,6,8,10,7,5,4] [11] [] t152405 = true := by
  decide +kernel
def t152404 : CertTree := (.conflictDup 4 6 6 8)
theorem t152404_ok : checkTreeNode 11 72 12 [1,2,0,8,6,11,10,7,5,4] [] [] t152404 = true := by
  decide +kernel
def t152403 : CertTree := (.conflictDup 0 4 6 9)
theorem t152403_ok : checkTreeNode 11 72 12 [1,2,11,8,6,0,10,7,5,4] [] [] t152403 = true := by
  decide +kernel
def t152402 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t152402_ok : checkTreeNode 11 72 12 [1,2,0,8,6,0,10,7,5,4] [11] [] t152402 = true := by
  decide +kernel
def t152401 : CertTree := (.conflictDup 4 6 7 10)
theorem t152401_ok : checkTreeNode 11 72 12 [1,2,0,10,6,11,7,8,5,4] [] [] t152401 = true := by
  decide +kernel
def t152400 : CertTree := (.conflictDup 1 3 7 9)
theorem t152400_ok : checkTreeNode 11 72 12 [1,2,11,10,6,0,7,8,5,4] [] [] t152400 = true := by
  decide +kernel
def t152399 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t152399_ok : checkTreeNode 11 72 12 [1,2,0,10,6,0,7,8,5,4] [11] [] t152399 = true := by
  decide +kernel
def t152398 : CertTree := (.conflictDup 3 5 7 9)
theorem t152398_ok : checkTreeNode 11 72 12 [1,2,0,10,6,8,7,11,5,4] [] [] t152398 = true := by
  decide +kernel
def t152397 : CertTree := (.conflictDup 2 4 4 7)
theorem t152397_ok : checkTreeNode 11 72 12 [1,2,11,10,6,8,7,0,5,4] [] [] t152397 = true := by
  decide +kernel
def t152396 : CertTree := (.branch false t184468 [(2,t184469),(7,t184470)])
theorem t152396_ok : checkTreeNode 11 72 12 [1,2,0,10,6,8,7,0,5,4] [11] [] t152396 = true := by
  dsimp only [t152396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184468_ok,t184469_ok,t184470_ok]
  decide +kernel
def t152395 : CertTree := (.advance 1 3 t184467)
theorem t152395_ok : checkTreeNode 11 72 12 [1,2,10,0,6,8,7,11,5,4] [] [] t152395 = true := by
  dsimp only [t152395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184467_ok]
  decide +kernel
def t152394 : CertTree := (.conflictDup 2 4 4 7)
theorem t152394_ok : checkTreeNode 11 72 12 [1,2,10,11,6,8,7,0,5,4] [] [] t152394 = true := by
  decide +kernel
def t152393 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t152393_ok : checkTreeNode 11 72 12 [1,2,10,0,6,8,7,0,5,4] [11] [] t152393 = true := by
  decide +kernel
def t152392 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t152392_ok : checkTreeNode 11 72 12 [1,2,0,0,6,8,7,11,5,4] [10] [] t152392 = true := by
  decide +kernel
def t152391 : CertTree := (.branch false t184464 [(2,t184465),(7,t184466)])
theorem t152391_ok : checkTreeNode 11 72 12 [1,2,0,11,6,8,7,0,5,4] [10] [] t152391 = true := by
  dsimp only [t152391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184464_ok,t184465_ok,t184466_ok]
  decide +kernel
def t152390 : CertTree := (.conflictDup 0 3 4 6)
theorem t152390_ok : checkTreeNode 11 72 12 [1,2,11,0,6,8,7,0,5,4] [10] [] t152390 = true := by
  decide +kernel
def t152389 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t152389_ok : checkTreeNode 11 72 12 [1,2,0,0,6,8,7,0,5,4] [11,10] [] t152389 = true := by
  decide +kernel
def t152388 : CertTree := (.conflictDup 4 6 6 8)
theorem t152388_ok : checkTreeNode 11 72 12 [1,2,0,8,6,11,7,10,5,4] [] [] t152388 = true := by
  decide +kernel
def t152387 : CertTree := (.conflictDup 2 4 7 10)
theorem t152387_ok : checkTreeNode 11 72 12 [1,2,11,8,6,0,7,10,5,4] [] [] t152387 = true := by
  decide +kernel
def t152386 : CertTree := (.branch false t184461 [(2,t184462),(5,t184463)])
theorem t152386_ok : checkTreeNode 11 72 12 [1,2,0,8,6,0,7,10,5,4] [11] [] t152386 = true := by
  dsimp only [t152386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184461_ok,t184462_ok,t184463_ok]
  decide +kernel
def t152385 : CertTree := (.conflictDup 4 6 7 9)
theorem t152385_ok : checkTreeNode 11 72 12 [1,2,0,8,6,10,7,11,5,4] [] [] t152385 = true := by
  decide +kernel
def t152384 : CertTree := (.conflictDup 0 3 3 5)
theorem t152384_ok : checkTreeNode 11 72 12 [1,2,11,8,6,10,7,0,5,4] [] [] t152384 = true := by
  decide +kernel
def t152383 : CertTree := (.branch false t184458 [(2,t184459),(7,t184460)])
theorem t152383_ok : checkTreeNode 11 72 12 [1,2,0,8,6,10,7,0,5,4] [11] [] t152383 = true := by
  dsimp only [t152383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184458_ok,t184459_ok,t184460_ok]
  decide +kernel
def t152382 : CertTree := (.conflictDup 1 4 7 10)
theorem t152382_ok : checkTreeNode 11 72 12 [1,2,10,8,6,0,7,11,5,4] [] [] t152382 = true := by
  decide +kernel
def t152381 : CertTree := (.conflictDup 2 4 5 7)
theorem t152381_ok : checkTreeNode 11 72 12 [1,2,10,8,6,11,7,0,5,4] [] [] t152381 = true := by
  decide +kernel
def t152380 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t152380_ok : checkTreeNode 11 72 12 [1,2,10,8,6,0,7,0,5,4] [11] [] t152380 = true := by
  decide +kernel
def t152379 : CertTree := (.branch false t184455 [(2,t184456),(5,t184457)])
theorem t152379_ok : checkTreeNode 11 72 12 [1,2,0,8,6,0,7,11,5,4] [10] [] t152379 = true := by
  dsimp only [t152379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184455_ok,t184456_ok,t184457_ok]
  decide +kernel
def t152378 : CertTree := (.branch false t184452 [(2,t184453),(7,t184454)])
theorem t152378_ok : checkTreeNode 11 72 12 [1,2,0,8,6,11,7,0,5,4] [10] [] t152378 = true := by
  dsimp only [t152378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184452_ok,t184453_ok,t184454_ok]
  decide +kernel
def t152377 : CertTree := (.conflictDup 0 3 3 5)
theorem t152377_ok : checkTreeNode 11 72 12 [1,2,11,8,6,0,7,0,5,4] [10] [] t152377 = true := by
  decide +kernel
def t152376 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t152376_ok : checkTreeNode 11 72 12 [1,2,0,8,6,0,7,0,5,4] [11,10] [] t152376 = true := by
  decide +kernel
def t152375 : CertTree := (.conflictDup 3 5 7 9)
theorem t152375_ok : checkTreeNode 11 72 12 [1,2,0,10,6,7,8,11,5,4] [] [] t152375 = true := by
  decide +kernel
def t152374 : CertTree := (.conflictDup 2 4 4 7)
theorem t152374_ok : checkTreeNode 11 72 12 [1,2,11,10,6,7,8,0,5,4] [] [] t152374 = true := by
  decide +kernel
def t152373 : CertTree := (.branch false t184449 [(2,t184450),(7,t184451)])
theorem t152373_ok : checkTreeNode 11 72 12 [1,2,0,10,6,7,8,0,5,4] [11] [] t152373 = true := by
  dsimp only [t152373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184449_ok,t184450_ok,t184451_ok]
  decide +kernel
def t152372 : CertTree := (.conflictDup 3 6 6 8)
theorem t152372_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,11,10,5,4] [] [] t152372 = true := by
  decide +kernel
def t152371 : CertTree := (.conflictDup 2 4 7 10)
theorem t152371_ok : checkTreeNode 11 72 12 [1,2,11,8,6,7,0,10,5,4] [] [] t152371 = true := by
  decide +kernel
def t152370 : CertTree := (.branch false t184446 [(2,t184447),(6,t184448)])
theorem t152370_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,0,10,5,4] [11] [] t152370 = true := by
  dsimp only [t152370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184446_ok,t184447_ok,t184448_ok]
  decide +kernel
def t152369 : CertTree := (.conflictDup 3 6 6 8)
theorem t152369_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,10,11,5,4] [] [] t152369 = true := by
  decide +kernel
def t152368 : CertTree := (.conflictDup 1 3 4 6)
theorem t152368_ok : checkTreeNode 11 72 12 [1,2,11,8,6,7,10,0,5,4] [] [] t152368 = true := by
  decide +kernel
def t152367 : CertTree := (.branch false t184443 [(2,t184444),(7,t184445)])
theorem t152367_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,10,0,5,4] [11] [] t152367 = true := by
  dsimp only [t152367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184443_ok,t184444_ok,t184445_ok]
  decide +kernel
def t152366 : CertTree := (.branch false t184440 [(2,t184441),(6,t184442)])
theorem t152366_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,0,11,5,4] [10] [] t152366 = true := by
  dsimp only [t152366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184440_ok,t184441_ok,t184442_ok]
  decide +kernel
def t152365 : CertTree := (.branch false t184437 [(2,t184438),(7,t184439)])
theorem t152365_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,11,0,5,4] [10] [] t152365 = true := by
  dsimp only [t152365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184437_ok,t184438_ok,t184439_ok]
  decide +kernel
def t152364 : CertTree := (.conflictDup 1 3 4 6)
theorem t152364_ok : checkTreeNode 11 72 12 [1,2,11,8,6,7,0,0,5,4] [10] [] t152364 = true := by
  decide +kernel
def t152363 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t152363_ok : checkTreeNode 11 72 12 [1,2,0,8,6,7,0,0,5,4] [11,10] [] t152363 = true := by
  decide +kernel
def t152362 : CertTree := (.conflictDup 5 7 7 10)
theorem t152362_ok : checkTreeNode 11 72 12 [1,2,0,7,6,11,8,10,5,4] [] [] t152362 = true := by
  decide +kernel
def t152361 : CertTree := (.conflictDup 0 5 6 10)
theorem t152361_ok : checkTreeNode 11 72 12 [1,2,11,7,6,0,8,10,5,4] [] [] t152361 = true := by
  decide +kernel
def t152360 : CertTree := (.branch false t184434 [(2,t184435),(5,t184436)])
theorem t152360_ok : checkTreeNode 11 72 12 [1,2,0,7,6,0,8,10,5,4] [11] [] t152360 = true := by
  dsimp only [t152360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184434_ok,t184435_ok,t184436_ok]
  decide +kernel
def t152359 : CertTree := (.conflictDup 4 6 7 9)
theorem t152359_ok : checkTreeNode 11 72 12 [1,2,0,7,6,10,8,11,5,4] [] [] t152359 = true := by
  decide +kernel
def t152358 : CertTree := (.conflictDup 2 4 5 7)
theorem t152358_ok : checkTreeNode 11 72 12 [1,2,11,7,6,10,8,0,5,4] [] [] t152358 = true := by
  decide +kernel
def t152357 : CertTree := (.branch false t184431 [(2,t184432),(7,t184433)])
theorem t152357_ok : checkTreeNode 11 72 12 [1,2,0,7,6,10,8,0,5,4] [11] [] t152357 = true := by
  dsimp only [t152357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184431_ok,t184432_ok,t184433_ok]
  decide +kernel
def t152356 : CertTree := (.branch false t184428 [(2,t184429),(5,t184430)])
theorem t152356_ok : checkTreeNode 11 72 12 [1,2,0,7,6,0,8,11,5,4] [10] [] t152356 = true := by
  dsimp only [t152356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184428_ok,t184429_ok,t184430_ok]
  decide +kernel
def t152355 : CertTree := (.branch false t184425 [(2,t184426),(7,t184427)])
theorem t152355_ok : checkTreeNode 11 72 12 [1,2,0,7,6,11,8,0,5,4] [10] [] t152355 = true := by
  dsimp only [t152355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184425_ok,t184426_ok,t184427_ok]
  decide +kernel
def t152354 : CertTree := (.conflictDup 1 3 3 5)
theorem t152354_ok : checkTreeNode 11 72 12 [1,2,11,7,6,0,8,0,5,4] [10] [] t152354 = true := by
  decide +kernel
def t152353 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t152353_ok : checkTreeNode 11 72 12 [1,2,0,7,6,0,8,0,5,4] [11,10] [] t152353 = true := by
  decide +kernel
def t152352 : CertTree := (.conflictDup 5 7 7 10)
theorem t152352_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,11,10,5,4] [] [] t152352 = true := by
  decide +kernel
def t152351 : CertTree := (.conflictDup 0 3 4 6)
theorem t152351_ok : checkTreeNode 11 72 12 [1,2,11,7,6,8,0,10,5,4] [] [] t152351 = true := by
  decide +kernel
def t152350 : CertTree := (.branch false t184422 [(2,t184423),(6,t184424)])
theorem t152350_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,0,10,5,4] [11] [] t152350 = true := by
  dsimp only [t152350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184422_ok,t184423_ok,t184424_ok]
  decide +kernel
def t152349 : CertTree := (.conflictDup 3 6 6 8)
theorem t152349_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,10,11,5,4] [] [] t152349 = true := by
  decide +kernel
def t152348 : CertTree := (.conflictDup 2 4 5 7)
theorem t152348_ok : checkTreeNode 11 72 12 [1,2,11,7,6,8,10,0,5,4] [] [] t152348 = true := by
  decide +kernel
def t152347 : CertTree := (.branch false t184419 [(2,t184420),(7,t184421)])
theorem t152347_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,10,0,5,4] [11] [] t152347 = true := by
  dsimp only [t152347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184419_ok,t184420_ok,t184421_ok]
  decide +kernel
def t152346 : CertTree := (.branch false t184416 [(2,t184417),(6,t184418)])
theorem t152346_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,0,11,5,4] [10] [] t152346 = true := by
  dsimp only [t152346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184416_ok,t184417_ok,t184418_ok]
  decide +kernel
def t152345 : CertTree := (.branch false t184413 [(2,t184414),(7,t184415)])
theorem t152345_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,11,0,5,4] [10] [] t152345 = true := by
  dsimp only [t152345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184413_ok,t184414_ok,t184415_ok]
  decide +kernel
def t152344 : CertTree := (.conflictDup 0 3 4 6)
theorem t152344_ok : checkTreeNode 11 72 12 [1,2,11,7,6,8,0,0,5,4] [10] [] t152344 = true := by
  decide +kernel
def t152343 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t152343_ok : checkTreeNode 11 72 12 [1,2,0,7,6,8,0,0,5,4] [11,10] [] t152343 = true := by
  decide +kernel
def t114381 : CertTree := (.conflictDup 4 6 7 10)
theorem t114381_ok : checkTreeNode 11 72 11 [1,2,0,0,10,6,8,7,5,4] [] [] t114381 = true := by
  decide +kernel
def t114380 : CertTree := (.branch false t152470 [(2,t152471),(4,t152472)])
theorem t114380_ok : checkTreeNode 11 72 11 [1,2,0,10,0,6,8,7,5,4] [] [] t114380 = true := by
  dsimp only [t114380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152470_ok,t152471_ok,t152472_ok]
  decide +kernel
def t114379 : CertTree := (.conflictDup 1 3 7 9)
theorem t114379_ok : checkTreeNode 11 72 11 [1,2,10,0,0,6,8,7,5,4] [] [] t114379 = true := by
  decide +kernel
def t114378 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t114378_ok : checkTreeNode 11 72 11 [1,2,0,0,0,6,8,7,5,4] [10] [] t114378 = true := by
  decide +kernel
def t114377 : CertTree := (.conflictDup 5 7 7 10)
theorem t114377_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,10,7,5,4] [] [] t114377 = true := by
  decide +kernel
def t114376 : CertTree := (.branch false t152467 [(2,t152468),(6,t152469)])
theorem t114376_ok : checkTreeNode 11 72 11 [1,2,0,10,8,6,0,7,5,4] [] [] t114376 = true := by
  dsimp only [t114376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152467_ok,t152468_ok,t152469_ok]
  decide +kernel
def t114375 : CertTree := (.conflictDup 1 3 7 9)
theorem t114375_ok : checkTreeNode 11 72 11 [1,2,10,0,8,6,0,7,5,4] [] [] t114375 = true := by
  decide +kernel
def t114374 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t114374_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,0,7,5,4] [10] [] t114374 = true := by
  decide +kernel
def t114373 : CertTree := (.conflictDup 5 7 7 10)
theorem t114373_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,10,7,5,4] [] [] t114373 = true := by
  decide +kernel
def t114372 : CertTree := (.conflictDup 4 6 7 10)
theorem t114372_ok : checkTreeNode 11 72 11 [1,2,0,8,10,6,0,7,5,4] [] [] t114372 = true := by
  decide +kernel
def t114371 : CertTree := (.conflictDup 1 3 7 9)
theorem t114371_ok : checkTreeNode 11 72 11 [1,2,10,8,0,6,0,7,5,4] [] [] t114371 = true := by
  decide +kernel
def t114370 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t114370_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,0,7,5,4] [10] [] t114370 = true := by
  decide +kernel
def t114369 : CertTree := (.branch false t152464 [(2,t152465),(3,t152466)])
theorem t114369_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,7,10,5,4] [] [] t114369 = true := by
  dsimp only [t114369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152464_ok,t152465_ok,t152466_ok]
  decide +kernel
def t114368 : CertTree := (.branch false t152461 [(2,t152462),(7,t152463)])
theorem t114368_ok : checkTreeNode 11 72 11 [1,2,0,10,8,6,7,0,5,4] [] [] t114368 = true := by
  dsimp only [t114368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152461_ok,t152462_ok,t152463_ok]
  decide +kernel
def t114367 : CertTree := (.conflictDup 0 3 5 7)
theorem t114367_ok : checkTreeNode 11 72 11 [1,2,10,0,8,6,7,0,5,4] [] [] t114367 = true := by
  decide +kernel
def t114366 : CertTree := (.branch false t152457 [(2,t152458),(3,t152459),(7,t152460)])
theorem t114366_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,7,0,5,4] [10] [] t114366 = true := by
  dsimp only [t114366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152457_ok,t152458_ok,t152459_ok,t152460_ok]
  decide +kernel
def t114365 : CertTree := (.branch false t152454 [(2,t152455),(4,t152456)])
theorem t114365_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,7,10,5,4] [] [] t114365 = true := by
  dsimp only [t114365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152454_ok,t152455_ok,t152456_ok]
  decide +kernel
def t114364 : CertTree := (.branch false t152451 [(2,t152452),(7,t152453)])
theorem t114364_ok : checkTreeNode 11 72 11 [1,2,0,8,10,6,7,0,5,4] [] [] t114364 = true := by
  dsimp only [t114364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152451_ok,t152452_ok,t152453_ok]
  decide +kernel
def t114363 : CertTree := (.conflictDup 0 3 5 7)
theorem t114363_ok : checkTreeNode 11 72 11 [1,2,10,8,0,6,7,0,5,4] [] [] t114363 = true := by
  decide +kernel
def t114362 : CertTree := (.branch false t152447 [(2,t152448),(4,t152449),(7,t152450)])
theorem t114362_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,7,0,5,4] [10] [] t114362 = true := by
  dsimp only [t114362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152447_ok,t152448_ok,t152449_ok,t152450_ok]
  decide +kernel
def t114361 : CertTree := (.branch false t152444 [(2,t152445),(3,t152446)])
theorem t114361_ok : checkTreeNode 11 72 11 [1,2,0,0,7,6,8,10,5,4] [] [] t114361 = true := by
  dsimp only [t114361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152444_ok,t152445_ok,t152446_ok]
  decide +kernel
def t114360 : CertTree := (.branch false t152441 [(2,t152442),(7,t152443)])
theorem t114360_ok : checkTreeNode 11 72 11 [1,2,0,10,7,6,8,0,5,4] [] [] t114360 = true := by
  dsimp only [t114360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152441_ok,t152442_ok,t152443_ok]
  decide +kernel
def t114359 : CertTree := (.conflictDup 0 3 4 6)
theorem t114359_ok : checkTreeNode 11 72 11 [1,2,10,0,7,6,8,0,5,4] [] [] t114359 = true := by
  decide +kernel
def t114358 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t114358_ok : checkTreeNode 11 72 11 [1,2,0,0,7,6,8,0,5,4] [10] [] t114358 = true := by
  decide +kernel
def t114357 : CertTree := (.conflictDup 3 5 7 9)
theorem t114357_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,0,10,5,4] [] [] t114357 = true := by
  decide +kernel
def t114356 : CertTree := (.branch false t152438 [(2,t152439),(7,t152440)])
theorem t114356_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,10,0,5,4] [] [] t114356 = true := by
  dsimp only [t114356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152438_ok,t152439_ok,t152440_ok]
  decide +kernel
def t114355 : CertTree := (.conflictDup 0 3 4 6)
theorem t114355_ok : checkTreeNode 11 72 11 [1,2,10,8,7,6,0,0,5,4] [] [] t114355 = true := by
  decide +kernel
def t114354 : CertTree := (.branch false t152434 [(2,t152435),(6,t152436),(7,t152437)])
theorem t114354_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,0,0,5,4] [10] [] t114354 = true := by
  dsimp only [t114354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152434_ok,t152435_ok,t152436_ok,t152437_ok]
  decide +kernel
def t114353 : CertTree := (.branch false t152431 [(2,t152432),(4,t152433)])
theorem t114353_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,10,8,5,4] [] [] t114353 = true := by
  dsimp only [t114353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152431_ok,t152432_ok,t152433_ok]
  decide +kernel
def t114352 : CertTree := (.conflictDup 3 5 7 10)
theorem t114352_ok : checkTreeNode 11 72 11 [1,2,0,7,10,6,0,8,5,4] [] [] t114352 = true := by
  decide +kernel
def t114351 : CertTree := (.conflictDup 2 4 7 10)
theorem t114351_ok : checkTreeNode 11 72 11 [1,2,10,7,0,6,0,8,5,4] [] [] t114351 = true := by
  decide +kernel
def t114350 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t114350_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,0,8,5,4] [10] [] t114350 = true := by
  decide +kernel
def t114349 : CertTree := (.branch false t152428 [(2,t152429),(4,t152430)])
theorem t114349_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,8,10,5,4] [] [] t114349 = true := by
  dsimp only [t114349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152428_ok,t152429_ok,t152430_ok]
  decide +kernel
def t114348 : CertTree := (.branch false t152425 [(2,t152426),(7,t152427)])
theorem t114348_ok : checkTreeNode 11 72 11 [1,2,0,7,10,6,8,0,5,4] [] [] t114348 = true := by
  dsimp only [t114348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152425_ok,t152426_ok,t152427_ok]
  decide +kernel
def t114347 : CertTree := (.branch false t152422 [(4,t152423),(7,t152424)])
theorem t114347_ok : checkTreeNode 11 72 11 [1,2,10,7,0,6,8,0,5,4] [] [] t114347 = true := by
  dsimp only [t114347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152422_ok,t152423_ok,t152424_ok]
  decide +kernel
def t114346 : CertTree := (.branch false t152418 [(2,t152419),(4,t152420),(7,t152421)])
theorem t114346_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,8,0,5,4] [10] [] t114346 = true := by
  dsimp only [t114346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152418_ok,t152419_ok,t152420_ok,t152421_ok]
  decide +kernel
def t114345 : CertTree := (.conflictDup 3 5 7 9)
theorem t114345_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,0,10,5,4] [] [] t114345 = true := by
  decide +kernel
def t114344 : CertTree := (.branch false t152415 [(2,t152416),(7,t152417)])
theorem t114344_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,10,0,5,4] [] [] t114344 = true := by
  dsimp only [t114344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152415_ok,t152416_ok,t152417_ok]
  decide +kernel
def t114343 : CertTree := (.branch false t152412 [(6,t152413),(7,t152414)])
theorem t114343_ok : checkTreeNode 11 72 11 [1,2,10,7,8,6,0,0,5,4] [] [] t114343 = true := by
  dsimp only [t114343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152412_ok,t152413_ok,t152414_ok]
  decide +kernel
def t114342 : CertTree := (.branch false t152408 [(2,t152409),(6,t152410),(7,t152411)])
theorem t114342_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,0,0,5,4] [10] [] t114342 = true := by
  dsimp only [t114342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152408_ok,t152409_ok,t152410_ok,t152411_ok]
  decide +kernel
def t114341 : CertTree := (.conflictDup 4 6 7 10)
theorem t114341_ok : checkTreeNode 11 72 11 [1,2,0,0,6,10,8,7,5,4] [] [] t114341 = true := by
  decide +kernel
def t114340 : CertTree := (.conflictDup 3 5 7 10)
theorem t114340_ok : checkTreeNode 11 72 11 [1,2,0,10,6,0,8,7,5,4] [] [] t114340 = true := by
  decide +kernel
def t114339 : CertTree := (.conflictDup 1 3 7 9)
theorem t114339_ok : checkTreeNode 11 72 11 [1,2,10,0,6,0,8,7,5,4] [] [] t114339 = true := by
  decide +kernel
def t114338 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t114338_ok : checkTreeNode 11 72 11 [1,2,0,0,6,0,8,7,5,4] [10] [] t114338 = true := by
  decide +kernel
def t114337 : CertTree := (.branch false t152405 [(2,t152406),(3,t152407)])
theorem t114337_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,10,7,5,4] [] [] t114337 = true := by
  dsimp only [t114337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152405_ok,t152406_ok,t152407_ok]
  decide +kernel
def t114336 : CertTree := (.conflictDup 3 5 7 10)
theorem t114336_ok : checkTreeNode 11 72 11 [1,2,0,10,6,8,0,7,5,4] [] [] t114336 = true := by
  decide +kernel
def t114335 : CertTree := (.conflictDup 1 3 7 9)
theorem t114335_ok : checkTreeNode 11 72 11 [1,2,10,0,6,8,0,7,5,4] [] [] t114335 = true := by
  decide +kernel
def t114334 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t114334_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,0,7,5,4] [10] [] t114334 = true := by
  decide +kernel
def t114333 : CertTree := (.branch false t152402 [(2,t152403),(5,t152404)])
theorem t114333_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,10,7,5,4] [] [] t114333 = true := by
  dsimp only [t114333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152402_ok,t152403_ok,t152404_ok]
  decide +kernel
def t114332 : CertTree := (.conflictDup 4 6 7 10)
theorem t114332_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,0,7,5,4] [] [] t114332 = true := by
  decide +kernel
def t114331 : CertTree := (.conflictDup 1 3 7 9)
theorem t114331_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,0,7,5,4] [] [] t114331 = true := by
  decide +kernel
def t114330 : CertTree := (.dual 10000 [(3333,p 0x1e318c1c318818c2),(6667,p 0x1e318c)] [])
theorem t114330_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,0,7,5,4] [10] [] t114330 = true := by
  decide +kernel
def t114329 : CertTree := (.conflictDup 5 7 7 10)
theorem t114329_ok : checkTreeNode 11 72 11 [1,2,0,0,6,10,7,8,5,4] [] [] t114329 = true := by
  decide +kernel
def t114328 : CertTree := (.branch false t152399 [(2,t152400),(5,t152401)])
theorem t114328_ok : checkTreeNode 11 72 11 [1,2,0,10,6,0,7,8,5,4] [] [] t114328 = true := by
  dsimp only [t114328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152399_ok,t152400_ok,t152401_ok]
  decide +kernel
def t114327 : CertTree := (.conflictDup 0 3 7 9)
theorem t114327_ok : checkTreeNode 11 72 11 [1,2,10,0,6,0,7,8,5,4] [] [] t114327 = true := by
  decide +kernel
def t114326 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t114326_ok : checkTreeNode 11 72 11 [1,2,0,0,6,0,7,8,5,4] [10] [] t114326 = true := by
  decide +kernel
def t114325 : CertTree := (.conflictDup 5 7 7 9)
theorem t114325_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,7,10,5,4] [] [] t114325 = true := by
  decide +kernel
def t114324 : CertTree := (.branch false t152396 [(2,t152397),(7,t152398)])
theorem t114324_ok : checkTreeNode 11 72 11 [1,2,0,10,6,8,7,0,5,4] [] [] t114324 = true := by
  dsimp only [t114324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152396_ok,t152397_ok,t152398_ok]
  decide +kernel
def t114323 : CertTree := (.branch false t152393 [(3,t152394),(7,t152395)])
theorem t114323_ok : checkTreeNode 11 72 11 [1,2,10,0,6,8,7,0,5,4] [] [] t114323 = true := by
  dsimp only [t114323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152393_ok,t152394_ok,t152395_ok]
  decide +kernel
def t114322 : CertTree := (.branch false t152389 [(2,t152390),(3,t152391),(7,t152392)])
theorem t114322_ok : checkTreeNode 11 72 11 [1,2,0,0,6,8,7,0,5,4] [10] [] t114322 = true := by
  dsimp only [t114322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152389_ok,t152390_ok,t152391_ok,t152392_ok]
  decide +kernel
def t114321 : CertTree := (.branch false t152386 [(2,t152387),(5,t152388)])
theorem t114321_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,7,10,5,4] [] [] t114321 = true := by
  dsimp only [t114321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152386_ok,t152387_ok,t152388_ok]
  decide +kernel
def t114320 : CertTree := (.branch false t152383 [(2,t152384),(7,t152385)])
theorem t114320_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,7,0,5,4] [] [] t114320 = true := by
  dsimp only [t114320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152383_ok,t152384_ok,t152385_ok]
  decide +kernel
def t114319 : CertTree := (.branch false t152380 [(5,t152381),(7,t152382)])
theorem t114319_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,7,0,5,4] [] [] t114319 = true := by
  dsimp only [t114319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152380_ok,t152381_ok,t152382_ok]
  decide +kernel
def t114318 : CertTree := (.branch false t152376 [(2,t152377),(5,t152378),(7,t152379)])
theorem t114318_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,7,0,5,4] [10] [] t114318 = true := by
  dsimp only [t114318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152376_ok,t152377_ok,t152378_ok,t152379_ok]
  decide +kernel
def t114317 : CertTree := (.conflictDup 5 7 7 9)
theorem t114317_ok : checkTreeNode 11 72 11 [1,2,0,0,6,7,8,10,5,4] [] [] t114317 = true := by
  decide +kernel
def t114316 : CertTree := (.branch false t152373 [(2,t152374),(7,t152375)])
theorem t114316_ok : checkTreeNode 11 72 11 [1,2,0,10,6,7,8,0,5,4] [] [] t114316 = true := by
  dsimp only [t114316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152373_ok,t152374_ok,t152375_ok]
  decide +kernel
def t114315 : CertTree := (.conflictDup 0 3 4 6)
theorem t114315_ok : checkTreeNode 11 72 11 [1,2,10,0,6,7,8,0,5,4] [] [] t114315 = true := by
  decide +kernel
def t114314 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t114314_ok : checkTreeNode 11 72 11 [1,2,0,0,6,7,8,0,5,4] [10] [] t114314 = true := by
  decide +kernel
def t114313 : CertTree := (.branch false t152370 [(2,t152371),(6,t152372)])
theorem t114313_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,0,10,5,4] [] [] t114313 = true := by
  dsimp only [t114313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152370_ok,t152371_ok,t152372_ok]
  decide +kernel
def t114312 : CertTree := (.branch false t152367 [(2,t152368),(7,t152369)])
theorem t114312_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,10,0,5,4] [] [] t114312 = true := by
  dsimp only [t114312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152367_ok,t152368_ok,t152369_ok]
  decide +kernel
def t114311 : CertTree := (.conflictDup 0 3 4 6)
theorem t114311_ok : checkTreeNode 11 72 11 [1,2,10,8,6,7,0,0,5,4] [] [] t114311 = true := by
  decide +kernel
def t114310 : CertTree := (.branch false t152363 [(2,t152364),(6,t152365),(7,t152366)])
theorem t114310_ok : checkTreeNode 11 72 11 [1,2,0,8,6,7,0,0,5,4] [10] [] t114310 = true := by
  dsimp only [t114310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152363_ok,t152364_ok,t152365_ok,t152366_ok]
  decide +kernel
def t114309 : CertTree := (.branch false t152360 [(2,t152361),(5,t152362)])
theorem t114309_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,8,10,5,4] [] [] t114309 = true := by
  dsimp only [t114309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152360_ok,t152361_ok,t152362_ok]
  decide +kernel
def t114308 : CertTree := (.branch false t152357 [(2,t152358),(7,t152359)])
theorem t114308_ok : checkTreeNode 11 72 11 [1,2,0,7,6,10,8,0,5,4] [] [] t114308 = true := by
  dsimp only [t114308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152357_ok,t152358_ok,t152359_ok]
  decide +kernel
def t114307 : CertTree := (.conflictDup 0 3 3 5)
theorem t114307_ok : checkTreeNode 11 72 11 [1,2,10,7,6,0,8,0,5,4] [] [] t114307 = true := by
  decide +kernel
def t114306 : CertTree := (.branch false t152353 [(2,t152354),(5,t152355),(7,t152356)])
theorem t114306_ok : checkTreeNode 11 72 11 [1,2,0,7,6,0,8,0,5,4] [10] [] t114306 = true := by
  dsimp only [t114306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152353_ok,t152354_ok,t152355_ok,t152356_ok]
  decide +kernel
def t114305 : CertTree := (.branch false t152350 [(2,t152351),(6,t152352)])
theorem t114305_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,0,10,5,4] [] [] t114305 = true := by
  dsimp only [t114305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152350_ok,t152351_ok,t152352_ok]
  decide +kernel
def t114304 : CertTree := (.branch false t152347 [(2,t152348),(7,t152349)])
theorem t114304_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,10,0,5,4] [] [] t114304 = true := by
  dsimp only [t114304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152347_ok,t152348_ok,t152349_ok]
  decide +kernel
def t114303 : CertTree := (.conflictDup 0 3 3 5)
theorem t114303_ok : checkTreeNode 11 72 11 [1,2,10,7,6,8,0,0,5,4] [] [] t114303 = true := by
  decide +kernel
def t114302 : CertTree := (.branch false t152343 [(2,t152344),(6,t152345),(7,t152346)])
theorem t114302_ok : checkTreeNode 11 72 11 [1,2,0,7,6,8,0,0,5,4] [10] [] t114302 = true := by
  dsimp only [t114302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152343_ok,t152344_ok,t152345_ok,t152346_ok]
  decide +kernel
def t75536 : CertTree := (.branch false t114378 [(2,t114379),(3,t114380),(4,t114381)])
theorem t75536_ok : checkTreeNode 11 72 10 [1,2,0,0,0,6,8,7,5,4] [] [] t75536 = true := by
  dsimp only [t75536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114378_ok,t114379_ok,t114380_ok,t114381_ok]
  decide +kernel
def t75535 : CertTree := (.branch false t114374 [(2,t114375),(3,t114376),(6,t114377)])
theorem t75535_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,0,7,5,4] [] [] t75535 = true := by
  dsimp only [t75535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114374_ok,t114375_ok,t114376_ok,t114377_ok]
  decide +kernel
def t75534 : CertTree := (.branch false t114370 [(2,t114371),(4,t114372),(6,t114373)])
theorem t75534_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,0,7,5,4] [] [] t75534 = true := by
  dsimp only [t75534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114370_ok,t114371_ok,t114372_ok,t114373_ok]
  decide +kernel
def t75533 : CertTree := (.branch false t114366 [(2,t114367),(3,t114368),(7,t114369)])
theorem t75533_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,7,0,5,4] [] [] t75533 = true := by
  dsimp only [t75533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114366_ok,t114367_ok,t114368_ok,t114369_ok]
  decide +kernel
def t75532 : CertTree := (.branch false t114362 [(2,t114363),(4,t114364),(7,t114365)])
theorem t75532_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,7,0,5,4] [] [] t75532 = true := by
  dsimp only [t75532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114362_ok,t114363_ok,t114364_ok,t114365_ok]
  decide +kernel
def t75531 : CertTree := (.branch false t114358 [(2,t114359),(3,t114360),(7,t114361)])
theorem t75531_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,8,0,5,4] [] [] t75531 = true := by
  dsimp only [t75531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114358_ok,t114359_ok,t114360_ok,t114361_ok]
  decide +kernel
def t75530 : CertTree := (.branch false t114354 [(2,t114355),(6,t114356),(7,t114357)])
theorem t75530_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,0,0,5,4] [] [] t75530 = true := by
  dsimp only [t75530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114354_ok,t114355_ok,t114356_ok,t114357_ok]
  decide +kernel
def t75529 : CertTree := (.branch false t114350 [(2,t114351),(4,t114352),(6,t114353)])
theorem t75529_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,0,8,5,4] [] [] t75529 = true := by
  dsimp only [t75529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114350_ok,t114351_ok,t114352_ok,t114353_ok]
  decide +kernel
def t75528 : CertTree := (.branch false t114346 [(2,t114347),(4,t114348),(7,t114349)])
theorem t75528_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,8,0,5,4] [] [] t75528 = true := by
  dsimp only [t75528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114346_ok,t114347_ok,t114348_ok,t114349_ok]
  decide +kernel
def t75527 : CertTree := (.branch false t114342 [(2,t114343),(6,t114344),(7,t114345)])
theorem t75527_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,0,0,5,4] [] [] t75527 = true := by
  dsimp only [t75527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114342_ok,t114343_ok,t114344_ok,t114345_ok]
  decide +kernel
def t75526 : CertTree := (.branch false t114338 [(2,t114339),(3,t114340),(5,t114341)])
theorem t75526_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,8,7,5,4] [] [] t75526 = true := by
  dsimp only [t75526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114338_ok,t114339_ok,t114340_ok,t114341_ok]
  decide +kernel
def t75525 : CertTree := (.branch false t114334 [(2,t114335),(3,t114336),(6,t114337)])
theorem t75525_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,0,7,5,4] [] [] t75525 = true := by
  dsimp only [t75525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114334_ok,t114335_ok,t114336_ok,t114337_ok]
  decide +kernel
def t75524 : CertTree := (.branch false t114330 [(2,t114331),(5,t114332),(6,t114333)])
theorem t75524_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,0,7,5,4] [] [] t75524 = true := by
  dsimp only [t75524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114330_ok,t114331_ok,t114332_ok,t114333_ok]
  decide +kernel
def t75523 : CertTree := (.branch false t114326 [(2,t114327),(3,t114328),(5,t114329)])
theorem t75523_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,7,8,5,4] [] [] t75523 = true := by
  dsimp only [t75523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114326_ok,t114327_ok,t114328_ok,t114329_ok]
  decide +kernel
def t75522 : CertTree := (.branch false t114322 [(2,t114323),(3,t114324),(7,t114325)])
theorem t75522_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,7,0,5,4] [] [] t75522 = true := by
  dsimp only [t75522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114322_ok,t114323_ok,t114324_ok,t114325_ok]
  decide +kernel
def t75521 : CertTree := (.branch false t114318 [(2,t114319),(5,t114320),(7,t114321)])
theorem t75521_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,7,0,5,4] [] [] t75521 = true := by
  dsimp only [t75521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114318_ok,t114319_ok,t114320_ok,t114321_ok]
  decide +kernel
def t75520 : CertTree := (.branch false t114314 [(2,t114315),(3,t114316),(7,t114317)])
theorem t75520_ok : checkTreeNode 11 72 10 [1,2,0,0,6,7,8,0,5,4] [] [] t75520 = true := by
  dsimp only [t75520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114314_ok,t114315_ok,t114316_ok,t114317_ok]
  decide +kernel
def t75519 : CertTree := (.branch false t114310 [(2,t114311),(6,t114312),(7,t114313)])
theorem t75519_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,0,0,5,4] [] [] t75519 = true := by
  dsimp only [t75519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114310_ok,t114311_ok,t114312_ok,t114313_ok]
  decide +kernel
def t75518 : CertTree := (.branch false t114306 [(2,t114307),(5,t114308),(7,t114309)])
theorem t75518_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,8,0,5,4] [] [] t75518 = true := by
  dsimp only [t75518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114306_ok,t114307_ok,t114308_ok,t114309_ok]
  decide +kernel
def t75517 : CertTree := (.branch false t114302 [(2,t114303),(6,t114304),(7,t114305)])
theorem t75517_ok : checkTreeNode 11 72 10 [1,2,0,7,6,8,0,0,5,4] [] [] t75517 = true := by
  dsimp only [t75517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114302_ok,t114303_ok,t114304_ok,t114305_ok]
  decide +kernel
def t42559 : CertTree := (.advance 8 10 t75536)
theorem t42559_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,8,7,5,4] [] [] t42559 = true := by
  dsimp only [t42559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75536_ok]
  decide +kernel
def t42558 : CertTree := (.advance 8 10 t75535)
theorem t42558_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,0,7,5,4] [] [] t42558 = true := by
  dsimp only [t42558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75535_ok]
  decide +kernel
def t42557 : CertTree := (.advance 8 10 t75534)
theorem t42557_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,0,7,5,4] [] [] t42557 = true := by
  dsimp only [t42557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75534_ok]
  decide +kernel
def t42556 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t42556_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,0,7,5,4] [] [] t42556 = true := by
  decide +kernel
def t42555 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t42555_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,0,7,5,4] [8] [] t42555 = true := by
  decide +kernel
def t42554 : CertTree := (.conflictDup 5 7 7 9)
theorem t42554_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,7,8,5,4] [] [] t42554 = true := by
  decide +kernel
def t42553 : CertTree := (.advance 8 10 t75533)
theorem t42553_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,7,0,5,4] [] [] t42553 = true := by
  dsimp only [t42553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75533_ok]
  decide +kernel
def t42552 : CertTree := (.advance 8 10 t75532)
theorem t42552_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,7,0,5,4] [] [] t42552 = true := by
  dsimp only [t42552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75532_ok]
  decide +kernel
def t42551 : CertTree := (.dual 4 [(1,p 0x1321071a2108),(1,p 0x2108162108),(1,p 0x162108),(1,p 0x2108)] [])
theorem t42551_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,7,0,5,4] [] [] t42551 = true := by
  decide +kernel
def t42550 : CertTree := (.dual 10002 [(667,p 0x54a41c4a0c3cd24418820c2),(2000,p 0x42103491c318818c2),(2666,p 0x2108162108)] [])
theorem t42550_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,7,0,5,4] [8] [] t42550 = true := by
  decide +kernel
def t42549 : CertTree := (.conflictDup 4 6 7 9)
theorem t42549_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,8,5,4] [] [] t42549 = true := by
  decide +kernel
def t42548 : CertTree := (.advance 8 10 t75531)
theorem t42548_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,8,0,5,4] [] [] t42548 = true := by
  dsimp only [t42548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75531_ok]
  decide +kernel
def t42547 : CertTree := (.advance 8 10 t75530)
theorem t42547_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,0,0,5,4] [] [] t42547 = true := by
  dsimp only [t42547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75530_ok]
  decide +kernel
def t42546 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t42546_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,0,0,5,4] [] [] t42546 = true := by
  decide +kernel
def t42545 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t42545_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,0,5,4] [8] [] t42545 = true := by
  decide +kernel
def t42544 : CertTree := (.advance 8 10 t75529)
theorem t42544_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,8,5,4] [] [] t42544 = true := by
  dsimp only [t42544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75529_ok]
  decide +kernel
def t42543 : CertTree := (.advance 8 10 t75528)
theorem t42543_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,8,0,5,4] [] [] t42543 = true := by
  dsimp only [t42543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75528_ok]
  decide +kernel
def t42542 : CertTree := (.advance 8 10 t75527)
theorem t42542_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,0,0,5,4] [] [] t42542 = true := by
  dsimp only [t42542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75527_ok]
  decide +kernel
def t42541 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t42541_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,0,0,5,4] [] [] t42541 = true := by
  decide +kernel
def t42540 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t42540_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,0,5,4] [8] [] t42540 = true := by
  decide +kernel
def t42539 : CertTree := (.advance 8 10 t75526)
theorem t42539_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,8,7,5,4] [] [] t42539 = true := by
  dsimp only [t42539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75526_ok]
  decide +kernel
def t42538 : CertTree := (.advance 8 10 t75525)
theorem t42538_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,0,7,5,4] [] [] t42538 = true := by
  dsimp only [t42538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75525_ok]
  decide +kernel
def t42537 : CertTree := (.advance 8 10 t75524)
theorem t42537_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,0,7,5,4] [] [] t42537 = true := by
  dsimp only [t42537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75524_ok]
  decide +kernel
def t42536 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t42536_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,0,7,5,4] [] [] t42536 = true := by
  decide +kernel
def t42535 : CertTree := (.dual 4 [(1,p 0x1334631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t42535_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,0,7,5,4] [8] [] t42535 = true := by
  decide +kernel
def t42534 : CertTree := (.advance 8 10 t75523)
theorem t42534_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,8,5,4] [] [] t42534 = true := by
  dsimp only [t42534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75523_ok]
  decide +kernel
def t42533 : CertTree := (.advance 8 10 t75522)
theorem t42533_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,7,0,5,4] [] [] t42533 = true := by
  dsimp only [t42533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75522_ok]
  decide +kernel
def t42532 : CertTree := (.advance 8 10 t75521)
theorem t42532_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,7,0,5,4] [] [] t42532 = true := by
  dsimp only [t42532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75521_ok]
  decide +kernel
def t42531 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t42531_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,7,0,5,4] [] [] t42531 = true := by
  decide +kernel
def t42530 : CertTree := (.dual 10003 [(556,p 0x54a41c88e628f2c518828c2),(1666,p 0x4c841c78c628b1c318818c2),(1111,p 0x1084063182108)] [])
theorem t42530_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,7,0,5,4] [8] [] t42530 = true := by
  decide +kernel
def t42529 : CertTree := (.conflictDup 4 6 7 9)
theorem t42529_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,8,5,4] [] [] t42529 = true := by
  decide +kernel
def t42528 : CertTree := (.advance 8 10 t75520)
theorem t42528_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,8,0,5,4] [] [] t42528 = true := by
  dsimp only [t42528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75520_ok]
  decide +kernel
def t42527 : CertTree := (.advance 8 10 t75519)
theorem t42527_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,0,0,5,4] [] [] t42527 = true := by
  dsimp only [t42527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75519_ok]
  decide +kernel
def t42526 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t42526_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,0,0,5,4] [] [] t42526 = true := by
  decide +kernel
def t42525 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t42525_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,0,0,5,4] [8] [] t42525 = true := by
  decide +kernel
def t42524 : CertTree := (.conflictDup 3 5 7 9)
theorem t42524_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,8,5,4] [] [] t42524 = true := by
  decide +kernel
def t42523 : CertTree := (.advance 8 10 t75518)
theorem t42523_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,8,0,5,4] [] [] t42523 = true := by
  dsimp only [t42523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75518_ok]
  decide +kernel
def t42522 : CertTree := (.advance 8 10 t75517)
theorem t42522_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,0,0,5,4] [] [] t42522 = true := by
  dsimp only [t42522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75517_ok]
  decide +kernel
def t42521 : CertTree := (.dual 10001 [(667,p 0x5554473143988),(666,p 0x5513c63143188),(2667,p 0x89e318c)] [])
theorem t42521_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,0,0,5,4] [] [] t42521 = true := by
  decide +kernel
def t42520 : CertTree := (.dual 10001 [(667,p 0x55544731439882c518828c2),(666,p 0x5513c6314318824418820c2),(2667,p 0x89e318c)] [])
theorem t42520_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,0,0,5,4] [8] [] t42520 = true := by
  decide +kernel
def t20237 : CertTree := (.branch false t42555 [(2,t42556),(3,t42557),(4,t42558),(6,t42559)])
theorem t20237_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,7,5,4] [] [] t20237 = true := by
  dsimp only [t20237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42555_ok,t42556_ok,t42557_ok,t42558_ok,t42559_ok]
  decide +kernel
def t20236 : CertTree := (.branch false t42550 [(2,t42551),(3,t42552),(4,t42553),(7,t42554)])
theorem t20236_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,7,0,5,4] [] [] t20236 = true := by
  dsimp only [t20236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42550_ok,t42551_ok,t42552_ok,t42553_ok,t42554_ok]
  decide +kernel
def t20235 : CertTree := (.branch false t42545 [(2,t42546),(3,t42547),(6,t42548),(7,t42549)])
theorem t20235_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,0,0,5,4] [] [] t20235 = true := by
  dsimp only [t20235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42545_ok,t42546_ok,t42547_ok,t42548_ok,t42549_ok]
  decide +kernel
def t20234 : CertTree := (.branch false t42540 [(2,t42541),(4,t42542),(6,t42543),(7,t42544)])
theorem t20234_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,0,0,5,4] [] [] t20234 = true := by
  dsimp only [t20234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42540_ok,t42541_ok,t42542_ok,t42543_ok,t42544_ok]
  decide +kernel
def t20233 : CertTree := (.conflictDup 1 3 8 10)
theorem t20233_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,0,0,5,4] [] [] t20233 = true := by
  decide +kernel
def t20232 : CertTree := (.dual 9 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t20232_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,0,5,4] [7] [] t20232 = true := by
  decide +kernel
def t20231 : CertTree := (.branch false t42535 [(2,t42536),(3,t42537),(5,t42538),(6,t42539)])
theorem t20231_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,7,5,4] [] [] t20231 = true := by
  dsimp only [t20231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42535_ok,t42536_ok,t42537_ok,t42538_ok,t42539_ok]
  decide +kernel
def t20230 : CertTree := (.branch false t42530 [(2,t42531),(3,t42532),(5,t42533),(7,t42534)])
theorem t20230_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,7,0,5,4] [] [] t20230 = true := by
  dsimp only [t20230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42530_ok,t42531_ok,t42532_ok,t42533_ok,t42534_ok]
  decide +kernel
def t20229 : CertTree := (.branch false t42525 [(2,t42526),(3,t42527),(6,t42528),(7,t42529)])
theorem t20229_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,0,0,5,4] [] [] t20229 = true := by
  dsimp only [t20229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42525_ok,t42526_ok,t42527_ok,t42528_ok,t42529_ok]
  decide +kernel
def t20228 : CertTree := (.branch false t42520 [(2,t42521),(5,t42522),(6,t42523),(7,t42524)])
theorem t20228_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,0,0,5,4] [] [] t20228 = true := by
  dsimp only [t20228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42520_ok,t42521_ok,t42522_ok,t42523_ok,t42524_ok]
  decide +kernel
def t20227 : CertTree := (.conflictDup 1 3 8 10)
theorem t20227_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,0,0,5,4] [] [] t20227 = true := by
  decide +kernel
def t20226 : CertTree := (.dual 10000 [(3333,p 0x99e68c628b1c318818c2),(3334,p 0x113c63182108)] [])
theorem t20226_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,0,0,5,4] [7] [] t20226 = true := by
  decide +kernel
def t7210 : CertTree := (.branch false t20232 [(2,t20233),(3,t20234),(4,t20235),(6,t20236),(7,t20237)])
theorem t7210_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,0,0,5,4] [] [] t7210 = true := by
  dsimp only [t7210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20232_ok,t20233_ok,t20234_ok,t20235_ok,t20236_ok,t20237_ok]
  decide +kernel
def t7209 : CertTree := (.branch false t20226 [(2,t20227),(3,t20228),(5,t20229),(6,t20230),(7,t20231)])
theorem t7209_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,0,0,5,4] [] [] t7209 = true := by
  dsimp only [t7209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20226_ok,t20227_ok,t20228_ok,t20229_ok,t20230_ok,t20231_ok]
  decide +kernel
end Pure11L72
