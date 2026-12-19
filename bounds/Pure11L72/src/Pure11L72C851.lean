import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224331 : CertTree := (.conflictDup 1 4 6 8)
theorem t224331_ok : checkTreeNode 11 72 15 [3,1,12,9,11,6,14,8,2,5] [] [] t224331 = true := by
  decide +kernel
def t224330 : CertTree := (.dual 1 [] [])
theorem t224330_ok : checkTreeNode 11 72 15 [3,1,12,9,11,6,0,8,2,5] [14] [] t224330 = true := by
  decide +kernel
def t216560 : CertTree := (.conflictDup 0 3 7 9)
theorem t216560_ok : checkTreeNode 11 72 14 [3,1,11,10,9,8,6,13,2,5] [] [] t216560 = true := by
  decide +kernel
def t216559 : CertTree := (.dual 10001 [(1429,p 0x2a4a0e),(1428,p 0x4a10)] [])
theorem t216559_ok : checkTreeNode 11 72 14 [3,1,11,10,9,8,6,0,2,5] [13] [] t216559 = true := by
  decide +kernel
def t216558 : CertTree := (.conflictDup 0 3 7 10)
theorem t216558_ok : checkTreeNode 11 72 14 [3,1,13,9,11,8,6,10,2,5] [] [] t216558 = true := by
  decide +kernel
def t216557 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216557_ok : checkTreeNode 11 72 14 [3,1,0,9,11,8,6,10,2,5] [13] [] t216557 = true := by
  decide +kernel
def t216556 : CertTree := (.conflictDup 0 3 7 10)
theorem t216556_ok : checkTreeNode 11 72 14 [3,1,13,8,11,9,6,10,2,5] [] [] t216556 = true := by
  decide +kernel
def t216555 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216555_ok : checkTreeNode 11 72 14 [3,1,0,8,11,9,6,10,2,5] [13] [] t216555 = true := by
  decide +kernel
def t216554 : CertTree := (.conflictDup 3 5 7 10)
theorem t216554_ok : checkTreeNode 11 72 14 [3,1,10,8,12,9,6,13,2,5] [] [] t216554 = true := by
  decide +kernel
def t216553 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t216553_ok : checkTreeNode 11 72 14 [3,1,10,8,12,9,6,0,2,5] [13] [] t216553 = true := by
  decide +kernel
def t216552 : CertTree := (.branch false t224330 [(6,t224331)])
theorem t216552_ok : checkTreeNode 11 72 14 [3,1,12,9,11,6,0,8,2,5] [] [] t216552 = true := by
  dsimp only [t216552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224330_ok,t224331_ok]
  decide +kernel
def t216551 : CertTree := (.conflictDup 1 4 6 10)
theorem t216551_ok : checkTreeNode 11 72 14 [3,1,13,10,12,6,8,9,2,5] [] [] t216551 = true := by
  decide +kernel
def t216550 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216550_ok : checkTreeNode 11 72 14 [3,1,0,10,12,6,8,9,2,5] [13] [] t216550 = true := by
  decide +kernel
def t200536 : CertTree := (.conflictDup 3 5 6 10)
theorem t200536_ok : checkTreeNode 11 72 13 [3,1,0,10,12,8,6,9,2,5] [] [] t200536 = true := by
  decide +kernel
def t200535 : CertTree := (.conflictDup 0 3 7 10)
theorem t200535_ok : checkTreeNode 11 72 13 [3,1,12,10,0,8,6,9,2,5] [] [] t200535 = true := by
  decide +kernel
def t200534 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200534_ok : checkTreeNode 11 72 13 [3,1,0,10,0,8,6,9,2,5] [12] [] t200534 = true := by
  decide +kernel
def t200533 : CertTree := (.branch false t216559 [(7,t216560)])
theorem t200533_ok : checkTreeNode 11 72 13 [3,1,11,10,9,8,6,0,2,5] [] [] t200533 = true := by
  dsimp only [t200533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216559_ok,t216560_ok]
  decide +kernel
def t200532 : CertTree := (.branch false t216557 [(2,t216558)])
theorem t200532_ok : checkTreeNode 11 72 13 [3,1,0,9,11,8,6,10,2,5] [] [] t200532 = true := by
  dsimp only [t200532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216557_ok,t216558_ok]
  decide +kernel
def t200531 : CertTree := (.conflictDup 3 5 5 7)
theorem t200531_ok : checkTreeNode 11 72 13 [3,1,0,10,8,12,6,9,2,5] [] [] t200531 = true := by
  decide +kernel
def t200530 : CertTree := (.conflictDup 0 3 7 10)
theorem t200530_ok : checkTreeNode 11 72 13 [3,1,12,10,8,0,6,9,2,5] [] [] t200530 = true := by
  decide +kernel
def t200529 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200529_ok : checkTreeNode 11 72 13 [3,1,0,10,8,0,6,9,2,5] [12] [] t200529 = true := by
  decide +kernel
def t200528 : CertTree := (.conflictDup 0 3 7 9)
theorem t200528_ok : checkTreeNode 11 72 13 [3,1,10,0,8,9,6,12,2,5] [] [] t200528 = true := by
  decide +kernel
def t200527 : CertTree := (.conflictDup 1 4 4 7)
theorem t200527_ok : checkTreeNode 11 72 13 [3,1,10,12,8,9,6,0,2,5] [] [] t200527 = true := by
  decide +kernel
def t200526 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t200526_ok : checkTreeNode 11 72 13 [3,1,10,0,8,9,6,0,2,5] [12] [] t200526 = true := by
  decide +kernel
def t200525 : CertTree := (.conflictDup 2 4 7 10)
theorem t200525_ok : checkTreeNode 11 72 13 [3,1,10,9,8,0,6,12,2,5] [] [] t200525 = true := by
  decide +kernel
def t200524 : CertTree := (.conflictDup 1 4 4 6)
theorem t200524_ok : checkTreeNode 11 72 13 [3,1,10,9,8,12,6,0,2,5] [] [] t200524 = true := by
  decide +kernel
def t200523 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200523_ok : checkTreeNode 11 72 13 [3,1,10,9,8,0,6,0,2,5] [12] [] t200523 = true := by
  decide +kernel
def t200522 : CertTree := (.conflictDup 4 6 7 10)
theorem t200522_ok : checkTreeNode 11 72 13 [3,1,9,0,8,11,6,12,2,5] [] [] t200522 = true := by
  decide +kernel
def t200521 : CertTree := (.conflictDup 0 4 4 7)
theorem t200521_ok : checkTreeNode 11 72 13 [3,1,9,12,8,11,6,0,2,5] [] [] t200521 = true := by
  decide +kernel
def t200520 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t200520_ok : checkTreeNode 11 72 13 [3,1,9,0,8,11,6,0,2,5] [12] [] t200520 = true := by
  decide +kernel
def t200519 : CertTree := (.conflictDup 3 5 7 10)
theorem t200519_ok : checkTreeNode 11 72 13 [3,1,9,11,8,0,6,12,2,5] [] [] t200519 = true := by
  decide +kernel
def t200518 : CertTree := (.conflictDup 2 4 4 6)
theorem t200518_ok : checkTreeNode 11 72 13 [3,1,9,11,8,12,6,0,2,5] [] [] t200518 = true := by
  decide +kernel
def t200517 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200517_ok : checkTreeNode 11 72 13 [3,1,9,11,8,0,6,0,2,5] [12] [] t200517 = true := by
  decide +kernel
def t200516 : CertTree := (.conflictDup 4 6 6 10)
theorem t200516_ok : checkTreeNode 11 72 13 [3,1,0,8,10,12,6,9,2,5] [] [] t200516 = true := by
  decide +kernel
def t200515 : CertTree := (.conflictDup 0 3 7 10)
theorem t200515_ok : checkTreeNode 11 72 13 [3,1,12,8,10,0,6,9,2,5] [] [] t200515 = true := by
  decide +kernel
def t200514 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200514_ok : checkTreeNode 11 72 13 [3,1,0,8,10,0,6,9,2,5] [12] [] t200514 = true := by
  decide +kernel
def t200513 : CertTree := (.branch false t216555 [(2,t216556)])
theorem t200513_ok : checkTreeNode 11 72 13 [3,1,0,8,11,9,6,10,2,5] [] [] t200513 = true := by
  dsimp only [t200513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216555_ok,t216556_ok]
  decide +kernel
def t200512 : CertTree := (.conflictDup 1 4 7 10)
theorem t200512_ok : checkTreeNode 11 72 13 [3,1,10,8,0,9,6,12,2,5] [] [] t200512 = true := by
  decide +kernel
def t200511 : CertTree := (.branch false t216553 [(7,t216554)])
theorem t200511_ok : checkTreeNode 11 72 13 [3,1,10,8,12,9,6,0,2,5] [] [] t200511 = true := by
  dsimp only [t200511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216553_ok,t216554_ok]
  decide +kernel
def t200510 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200510_ok : checkTreeNode 11 72 13 [3,1,10,8,0,9,6,0,2,5] [12] [] t200510 = true := by
  decide +kernel
def t200509 : CertTree := (.conflictDup 1 4 7 10)
theorem t200509_ok : checkTreeNode 11 72 13 [3,1,10,8,9,0,6,12,2,5] [] [] t200509 = true := by
  decide +kernel
def t200508 : CertTree := (.conflictDup 2 4 5 7)
theorem t200508_ok : checkTreeNode 11 72 13 [3,1,10,8,9,12,6,0,2,5] [] [] t200508 = true := by
  decide +kernel
def t200507 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200507_ok : checkTreeNode 11 72 13 [3,1,10,8,9,0,6,0,2,5] [12] [] t200507 = true := by
  decide +kernel
def t200506 : CertTree := (.conflictDup 3 5 7 10)
theorem t200506_ok : checkTreeNode 11 72 13 [3,1,9,8,11,0,6,12,2,5] [] [] t200506 = true := by
  decide +kernel
def t200505 : CertTree := (.conflictDup 1 4 5 7)
theorem t200505_ok : checkTreeNode 11 72 13 [3,1,9,8,11,12,6,0,2,5] [] [] t200505 = true := by
  decide +kernel
def t200504 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200504_ok : checkTreeNode 11 72 13 [3,1,9,8,11,0,6,0,2,5] [12] [] t200504 = true := by
  decide +kernel
def t200503 : CertTree := (.conflictDup 3 5 6 9)
theorem t200503_ok : checkTreeNode 11 72 13 [3,1,0,9,12,6,11,8,2,5] [] [] t200503 = true := by
  decide +kernel
def t200502 : CertTree := (.conflictDup 2 4 6 9)
theorem t200502_ok : checkTreeNode 11 72 13 [3,1,12,9,0,6,11,8,2,5] [] [] t200502 = true := by
  decide +kernel
def t200501 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200501_ok : checkTreeNode 11 72 13 [3,1,0,9,0,6,11,8,2,5] [12] [] t200501 = true := by
  decide +kernel
def t200500 : CertTree := (.conflictDup 3 5 6 8)
theorem t200500_ok : checkTreeNode 11 72 13 [3,1,0,9,11,6,12,8,2,5] [] [] t200500 = true := by
  decide +kernel
def t200499 : CertTree := (.advance 1 3 t216552)
theorem t200499_ok : checkTreeNode 11 72 13 [3,1,12,9,11,6,0,8,2,5] [] [] t200499 = true := by
  dsimp only [t200499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216552_ok]
  decide +kernel
def t200498 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t200498_ok : checkTreeNode 11 72 13 [3,1,0,9,11,6,0,8,2,5] [12] [] t200498 = true := by
  decide +kernel
def t200497 : CertTree := (.branch false t216550 [(2,t216551)])
theorem t200497_ok : checkTreeNode 11 72 13 [3,1,0,10,12,6,8,9,2,5] [] [] t200497 = true := by
  dsimp only [t200497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216550_ok,t216551_ok]
  decide +kernel
def t200496 : CertTree := (.conflictDup 0 3 7 10)
theorem t200496_ok : checkTreeNode 11 72 13 [3,1,12,10,0,6,8,9,2,5] [] [] t200496 = true := by
  decide +kernel
def t200495 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200495_ok : checkTreeNode 11 72 13 [3,1,0,10,0,6,8,9,2,5] [12] [] t200495 = true := by
  decide +kernel
def t200494 : CertTree := (.conflictDup 3 5 5 7)
theorem t200494_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,12,9,2,5] [] [] t200494 = true := by
  decide +kernel
def t200493 : CertTree := (.conflictDup 0 3 7 10)
theorem t200493_ok : checkTreeNode 11 72 13 [3,1,12,10,8,6,0,9,2,5] [] [] t200493 = true := by
  decide +kernel
def t200492 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t200492_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,0,9,2,5] [12] [] t200492 = true := by
  decide +kernel
def t200491 : CertTree := (.conflictDup 1 4 7 10)
theorem t200491_ok : checkTreeNode 11 72 13 [3,1,10,8,0,6,9,12,2,5] [] [] t200491 = true := by
  decide +kernel
def t200490 : CertTree := (.conflictDup 2 4 4 6)
theorem t200490_ok : checkTreeNode 11 72 13 [3,1,10,8,12,6,9,0,2,5] [] [] t200490 = true := by
  decide +kernel
def t200489 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200489_ok : checkTreeNode 11 72 13 [3,1,10,8,0,6,9,0,2,5] [12] [] t200489 = true := by
  decide +kernel
def t200488 : CertTree := (.conflictDup 1 4 7 10)
theorem t200488_ok : checkTreeNode 11 72 13 [3,1,10,8,9,6,0,12,2,5] [] [] t200488 = true := by
  decide +kernel
def t200487 : CertTree := (.conflictDup 2 4 5 7)
theorem t200487_ok : checkTreeNode 11 72 13 [3,1,10,8,9,6,12,0,2,5] [] [] t200487 = true := by
  decide +kernel
def t200486 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t200486_ok : checkTreeNode 11 72 13 [3,1,10,8,9,6,0,0,2,5] [12] [] t200486 = true := by
  decide +kernel
def t173692 : CertTree := (.branch false t200534 [(2,t200535),(4,t200536)])
theorem t173692_ok : checkTreeNode 11 72 12 [3,1,0,10,0,8,6,9,2,5] [] [] t173692 = true := by
  dsimp only [t173692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200534_ok,t200535_ok,t200536_ok]
  decide +kernel
def t173691 : CertTree := (.conflictDup 3 5 6 9)
theorem t173691_ok : checkTreeNode 11 72 12 [3,1,0,10,9,8,6,11,2,5] [] [] t173691 = true := by
  decide +kernel
def t173690 : CertTree := (.advance 1 3 t200533)
theorem t173690_ok : checkTreeNode 11 72 12 [3,1,11,10,9,8,6,0,2,5] [] [] t173690 = true := by
  dsimp only [t173690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200533_ok]
  decide +kernel
def t173689 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173689_ok : checkTreeNode 11 72 12 [3,1,0,10,9,8,6,0,2,5] [11] [] t173689 = true := by
  decide +kernel
def t173688 : CertTree := (.advance 7 9 t200532)
theorem t173688_ok : checkTreeNode 11 72 12 [3,1,0,9,11,8,6,10,2,5] [] [] t173688 = true := by
  dsimp only [t173688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200532_ok]
  decide +kernel
def t173687 : CertTree := (.conflictDup 1 3 7 9)
theorem t173687_ok : checkTreeNode 11 72 12 [3,1,11,9,0,8,6,10,2,5] [] [] t173687 = true := by
  decide +kernel
def t173686 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173686_ok : checkTreeNode 11 72 12 [3,1,0,9,0,8,6,10,2,5] [11] [] t173686 = true := by
  decide +kernel
def t173685 : CertTree := (.conflictDup 4 6 7 10)
theorem t173685_ok : checkTreeNode 11 72 12 [3,1,0,9,10,8,6,11,2,5] [] [] t173685 = true := by
  decide +kernel
def t173684 : CertTree := (.conflictDup 0 4 4 7)
theorem t173684_ok : checkTreeNode 11 72 12 [3,1,11,9,10,8,6,0,2,5] [] [] t173684 = true := by
  decide +kernel
def t173683 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173683_ok : checkTreeNode 11 72 12 [3,1,0,9,10,8,6,0,2,5] [11] [] t173683 = true := by
  decide +kernel
def t173682 : CertTree := (.branch false t200529 [(2,t200530),(5,t200531)])
theorem t173682_ok : checkTreeNode 11 72 12 [3,1,0,10,8,0,6,9,2,5] [] [] t173682 = true := by
  dsimp only [t173682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200529_ok,t200530_ok,t200531_ok]
  decide +kernel
def t173681 : CertTree := (.conflictDup 3 5 7 10)
theorem t173681_ok : checkTreeNode 11 72 12 [3,1,0,10,8,9,6,11,2,5] [] [] t173681 = true := by
  decide +kernel
def t173680 : CertTree := (.conflictDup 0 3 5 7)
theorem t173680_ok : checkTreeNode 11 72 12 [3,1,11,10,8,9,6,0,2,5] [] [] t173680 = true := by
  decide +kernel
def t173679 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173679_ok : checkTreeNode 11 72 12 [3,1,0,10,8,9,6,0,2,5] [11] [] t173679 = true := by
  decide +kernel
def t173678 : CertTree := (.branch false t200526 [(3,t200527),(7,t200528)])
theorem t173678_ok : checkTreeNode 11 72 12 [3,1,10,0,8,9,6,0,2,5] [] [] t173678 = true := by
  dsimp only [t173678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200526_ok,t200527_ok,t200528_ok]
  decide +kernel
def t173677 : CertTree := (.conflictDup 4 6 7 10)
theorem t173677_ok : checkTreeNode 11 72 12 [3,1,0,9,8,10,6,11,2,5] [] [] t173677 = true := by
  decide +kernel
def t173676 : CertTree := (.conflictDup 0 4 4 7)
theorem t173676_ok : checkTreeNode 11 72 12 [3,1,11,9,8,10,6,0,2,5] [] [] t173676 = true := by
  decide +kernel
def t173675 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173675_ok : checkTreeNode 11 72 12 [3,1,0,9,8,10,6,0,2,5] [11] [] t173675 = true := by
  decide +kernel
def t173674 : CertTree := (.branch false t200523 [(5,t200524),(7,t200525)])
theorem t173674_ok : checkTreeNode 11 72 12 [3,1,10,9,8,0,6,0,2,5] [] [] t173674 = true := by
  dsimp only [t173674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200523_ok,t200524_ok,t200525_ok]
  decide +kernel
def t173673 : CertTree := (.conflictDup 0 3 7 9)
theorem t173673_ok : checkTreeNode 11 72 12 [3,1,9,0,8,0,6,11,2,5] [] [] t173673 = true := by
  decide +kernel
def t173672 : CertTree := (.branch false t200520 [(3,t200521),(7,t200522)])
theorem t173672_ok : checkTreeNode 11 72 12 [3,1,9,0,8,11,6,0,2,5] [] [] t173672 = true := by
  dsimp only [t173672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200520_ok,t200521_ok,t200522_ok]
  decide +kernel
def t173671 : CertTree := (.branch false t200517 [(5,t200518),(7,t200519)])
theorem t173671_ok : checkTreeNode 11 72 12 [3,1,9,11,8,0,6,0,2,5] [] [] t173671 = true := by
  dsimp only [t173671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200517_ok,t200518_ok,t200519_ok]
  decide +kernel
def t173670 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t173670_ok : checkTreeNode 11 72 12 [3,1,9,0,8,0,6,0,2,5] [11] [] t173670 = true := by
  decide +kernel
def t173669 : CertTree := (.branch false t200514 [(2,t200515),(5,t200516)])
theorem t173669_ok : checkTreeNode 11 72 12 [3,1,0,8,10,0,6,9,2,5] [] [] t173669 = true := by
  dsimp only [t173669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200514_ok,t200515_ok,t200516_ok]
  decide +kernel
def t173668 : CertTree := (.advance 7 9 t200513)
theorem t173668_ok : checkTreeNode 11 72 12 [3,1,0,8,11,9,6,10,2,5] [] [] t173668 = true := by
  dsimp only [t173668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200513_ok]
  decide +kernel
def t173667 : CertTree := (.conflictDup 1 3 7 9)
theorem t173667_ok : checkTreeNode 11 72 12 [3,1,11,8,0,9,6,10,2,5] [] [] t173667 = true := by
  decide +kernel
def t173666 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173666_ok : checkTreeNode 11 72 12 [3,1,0,8,0,9,6,10,2,5] [11] [] t173666 = true := by
  decide +kernel
def t173665 : CertTree := (.conflictDup 3 5 7 10)
theorem t173665_ok : checkTreeNode 11 72 12 [3,1,0,8,10,9,6,11,2,5] [] [] t173665 = true := by
  decide +kernel
def t173664 : CertTree := (.conflictDup 0 3 5 7)
theorem t173664_ok : checkTreeNode 11 72 12 [3,1,11,8,10,9,6,0,2,5] [] [] t173664 = true := by
  decide +kernel
def t173663 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173663_ok : checkTreeNode 11 72 12 [3,1,0,8,10,9,6,0,2,5] [11] [] t173663 = true := by
  decide +kernel
def t173662 : CertTree := (.branch false t200510 [(4,t200511),(7,t200512)])
theorem t173662_ok : checkTreeNode 11 72 12 [3,1,10,8,0,9,6,0,2,5] [] [] t173662 = true := by
  dsimp only [t173662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200510_ok,t200511_ok,t200512_ok]
  decide +kernel
def t173661 : CertTree := (.conflictDup 4 6 6 9)
theorem t173661_ok : checkTreeNode 11 72 12 [3,1,0,8,9,10,6,11,2,5] [] [] t173661 = true := by
  decide +kernel
def t173660 : CertTree := (.conflictDup 2 4 4 6)
theorem t173660_ok : checkTreeNode 11 72 12 [3,1,11,8,9,10,6,0,2,5] [] [] t173660 = true := by
  decide +kernel
def t173659 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173659_ok : checkTreeNode 11 72 12 [3,1,0,8,9,10,6,0,2,5] [11] [] t173659 = true := by
  decide +kernel
def t173658 : CertTree := (.branch false t200507 [(5,t200508),(7,t200509)])
theorem t173658_ok : checkTreeNode 11 72 12 [3,1,10,8,9,0,6,0,2,5] [] [] t173658 = true := by
  dsimp only [t173658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200507_ok,t200508_ok,t200509_ok]
  decide +kernel
def t173657 : CertTree := (.conflictDup 1 4 7 10)
theorem t173657_ok : checkTreeNode 11 72 12 [3,1,9,8,0,0,6,11,2,5] [] [] t173657 = true := by
  decide +kernel
def t173656 : CertTree := (.conflictDup 2 4 5 7)
theorem t173656_ok : checkTreeNode 11 72 12 [3,1,9,8,0,11,6,0,2,5] [] [] t173656 = true := by
  decide +kernel
def t173655 : CertTree := (.branch false t200504 [(5,t200505),(7,t200506)])
theorem t173655_ok : checkTreeNode 11 72 12 [3,1,9,8,11,0,6,0,2,5] [] [] t173655 = true := by
  dsimp only [t173655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200504_ok,t200505_ok,t200506_ok]
  decide +kernel
def t173654 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t173654_ok : checkTreeNode 11 72 12 [3,1,9,8,0,0,6,0,2,5] [11] [] t173654 = true := by
  decide +kernel
def t173653 : CertTree := (.branch false t200501 [(2,t200502),(4,t200503)])
theorem t173653_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,11,8,2,5] [] [] t173653 = true := by
  dsimp only [t173653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200501_ok,t200502_ok,t200503_ok]
  decide +kernel
def t173652 : CertTree := (.branch false t200498 [(2,t200499),(6,t200500)])
theorem t173652_ok : checkTreeNode 11 72 12 [3,1,0,9,11,6,0,8,2,5] [] [] t173652 = true := by
  dsimp only [t173652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200498_ok,t200499_ok,t200500_ok]
  decide +kernel
def t173651 : CertTree := (.conflictDup 0 3 7 10)
theorem t173651_ok : checkTreeNode 11 72 12 [3,1,11,9,0,6,0,8,2,5] [] [] t173651 = true := by
  decide +kernel
def t173650 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173650_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,0,8,2,5] [11] [] t173650 = true := by
  decide +kernel
def t173649 : CertTree := (.branch false t200495 [(2,t200496),(4,t200497)])
theorem t173649_ok : checkTreeNode 11 72 12 [3,1,0,10,0,6,8,9,2,5] [] [] t173649 = true := by
  dsimp only [t173649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200495_ok,t200496_ok,t200497_ok]
  decide +kernel
def t173648 : CertTree := (.conflictDup 3 5 6 9)
theorem t173648_ok : checkTreeNode 11 72 12 [3,1,0,11,9,6,8,10,2,5] [] [] t173648 = true := by
  decide +kernel
def t173647 : CertTree := (.conflictDup 1 3 7 9)
theorem t173647_ok : checkTreeNode 11 72 12 [3,1,11,0,9,6,8,10,2,5] [] [] t173647 = true := by
  decide +kernel
def t173646 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t173646_ok : checkTreeNode 11 72 12 [3,1,0,0,9,6,8,10,2,5] [11] [] t173646 = true := by
  decide +kernel
def t173645 : CertTree := (.conflictDup 3 5 6 8)
theorem t173645_ok : checkTreeNode 11 72 12 [3,1,0,10,9,6,8,11,2,5] [] [] t173645 = true := by
  decide +kernel
def t173644 : CertTree := (.conflictDup 0 3 4 6)
theorem t173644_ok : checkTreeNode 11 72 12 [3,1,11,10,9,6,8,0,2,5] [] [] t173644 = true := by
  decide +kernel
def t173643 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173643_ok : checkTreeNode 11 72 12 [3,1,0,10,9,6,8,0,2,5] [11] [] t173643 = true := by
  decide +kernel
def t173642 : CertTree := (.conflictDup 4 6 7 10)
theorem t173642_ok : checkTreeNode 11 72 12 [3,1,0,9,11,6,8,10,2,5] [] [] t173642 = true := by
  decide +kernel
def t173641 : CertTree := (.conflictDup 1 3 7 9)
theorem t173641_ok : checkTreeNode 11 72 12 [3,1,11,9,0,6,8,10,2,5] [] [] t173641 = true := by
  decide +kernel
def t173640 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173640_ok : checkTreeNode 11 72 12 [3,1,0,9,0,6,8,10,2,5] [11] [] t173640 = true := by
  decide +kernel
def t173639 : CertTree := (.conflictDup 3 5 6 8)
theorem t173639_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,8,11,2,5] [] [] t173639 = true := by
  decide +kernel
def t173638 : CertTree := (.conflictDup 0 4 4 7)
theorem t173638_ok : checkTreeNode 11 72 12 [3,1,11,9,10,6,8,0,2,5] [] [] t173638 = true := by
  decide +kernel
def t173637 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173637_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,8,0,2,5] [11] [] t173637 = true := by
  decide +kernel
def t173636 : CertTree := (.branch false t200492 [(2,t200493),(6,t200494)])
theorem t173636_ok : checkTreeNode 11 72 12 [3,1,0,10,8,6,0,9,2,5] [] [] t173636 = true := by
  dsimp only [t173636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200492_ok,t200493_ok,t200494_ok]
  decide +kernel
def t173635 : CertTree := (.conflictDup 3 5 6 8)
theorem t173635_ok : checkTreeNode 11 72 12 [3,1,0,11,8,6,9,10,2,5] [] [] t173635 = true := by
  decide +kernel
def t173634 : CertTree := (.conflictDup 1 3 7 9)
theorem t173634_ok : checkTreeNode 11 72 12 [3,1,11,0,8,6,9,10,2,5] [] [] t173634 = true := by
  decide +kernel
def t173633 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t173633_ok : checkTreeNode 11 72 12 [3,1,0,0,8,6,9,10,2,5] [11] [] t173633 = true := by
  decide +kernel
def t173632 : CertTree := (.conflictDup 3 5 7 10)
theorem t173632_ok : checkTreeNode 11 72 12 [3,1,0,10,8,6,9,11,2,5] [] [] t173632 = true := by
  decide +kernel
def t173631 : CertTree := (.conflictDup 0 3 5 7)
theorem t173631_ok : checkTreeNode 11 72 12 [3,1,11,10,8,6,9,0,2,5] [] [] t173631 = true := by
  decide +kernel
def t173630 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173630_ok : checkTreeNode 11 72 12 [3,1,0,10,8,6,9,0,2,5] [11] [] t173630 = true := by
  decide +kernel
def t173629 : CertTree := (.conflictDup 3 6 6 9)
theorem t173629_ok : checkTreeNode 11 72 12 [3,1,0,9,8,6,10,11,2,5] [] [] t173629 = true := by
  decide +kernel
def t173628 : CertTree := (.conflictDup 0 4 4 7)
theorem t173628_ok : checkTreeNode 11 72 12 [3,1,11,9,8,6,10,0,2,5] [] [] t173628 = true := by
  decide +kernel
def t173627 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173627_ok : checkTreeNode 11 72 12 [3,1,0,9,8,6,10,0,2,5] [11] [] t173627 = true := by
  decide +kernel
def t173626 : CertTree := (.conflictDup 4 6 7 10)
theorem t173626_ok : checkTreeNode 11 72 12 [3,1,0,8,11,6,9,10,2,5] [] [] t173626 = true := by
  decide +kernel
def t173625 : CertTree := (.conflictDup 1 3 7 9)
theorem t173625_ok : checkTreeNode 11 72 12 [3,1,11,8,0,6,9,10,2,5] [] [] t173625 = true := by
  decide +kernel
def t173624 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173624_ok : checkTreeNode 11 72 12 [3,1,0,8,0,6,9,10,2,5] [11] [] t173624 = true := by
  decide +kernel
def t173623 : CertTree := (.conflictDup 3 5 7 10)
theorem t173623_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,9,11,2,5] [] [] t173623 = true := by
  decide +kernel
def t173622 : CertTree := (.conflictDup 0 3 5 7)
theorem t173622_ok : checkTreeNode 11 72 12 [3,1,11,8,10,6,9,0,2,5] [] [] t173622 = true := by
  decide +kernel
def t173621 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173621_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,9,0,2,5] [11] [] t173621 = true := by
  decide +kernel
def t173620 : CertTree := (.branch false t200489 [(4,t200490),(7,t200491)])
theorem t173620_ok : checkTreeNode 11 72 12 [3,1,10,8,0,6,9,0,2,5] [] [] t173620 = true := by
  dsimp only [t173620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200489_ok,t200490_ok,t200491_ok]
  decide +kernel
def t173619 : CertTree := (.conflictDup 3 6 6 9)
theorem t173619_ok : checkTreeNode 11 72 12 [3,1,0,8,9,6,10,11,2,5] [] [] t173619 = true := by
  decide +kernel
def t173618 : CertTree := (.conflictDup 0 3 4 6)
theorem t173618_ok : checkTreeNode 11 72 12 [3,1,11,8,9,6,10,0,2,5] [] [] t173618 = true := by
  decide +kernel
def t173617 : CertTree := (.dual 5 [(1,p 0x2a4a0e24418818c2)] [])
theorem t173617_ok : checkTreeNode 11 72 12 [3,1,0,8,9,6,10,0,2,5] [11] [] t173617 = true := by
  decide +kernel
def t173616 : CertTree := (.branch false t200486 [(6,t200487),(7,t200488)])
theorem t173616_ok : checkTreeNode 11 72 12 [3,1,10,8,9,6,0,0,2,5] [] [] t173616 = true := by
  dsimp only [t173616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200486_ok,t200487_ok,t200488_ok]
  decide +kernel
def t173615 : CertTree := (.conflictDup 1 4 7 10)
theorem t173615_ok : checkTreeNode 11 72 12 [3,1,9,8,0,6,0,11,2,5] [] [] t173615 = true := by
  decide +kernel
def t173614 : CertTree := (.conflictDup 2 4 5 7)
theorem t173614_ok : checkTreeNode 11 72 12 [3,1,9,8,0,6,11,0,2,5] [] [] t173614 = true := by
  decide +kernel
def t173613 : CertTree := (.conflictDup 2 4 4 6)
theorem t173613_ok : checkTreeNode 11 72 12 [3,1,9,8,11,6,0,0,2,5] [] [] t173613 = true := by
  decide +kernel
def t173612 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t173612_ok : checkTreeNode 11 72 12 [3,1,9,8,0,6,0,0,2,5] [11] [] t173612 = true := by
  decide +kernel
def t139004 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t139004_ok : checkTreeNode 11 72 11 [3,1,0,0,10,8,6,9,2,5] [] [] t139004 = true := by
  decide +kernel
def t139003 : CertTree := (.advance 7 9 t173692)
theorem t139003_ok : checkTreeNode 11 72 11 [3,1,0,10,0,8,6,9,2,5] [] [] t139003 = true := by
  dsimp only [t139003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173692_ok]
  decide +kernel
def t139002 : CertTree := (.conflictDup 1 3 7 9)
theorem t139002_ok : checkTreeNode 11 72 11 [3,1,10,0,0,8,6,9,2,5] [] [] t139002 = true := by
  decide +kernel
def t139001 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t139001_ok : checkTreeNode 11 72 11 [3,1,0,0,0,8,6,9,2,5] [10] [] t139001 = true := by
  decide +kernel
def t139000 : CertTree := (.conflictDup 4 6 7 10)
theorem t139000_ok : checkTreeNode 11 72 11 [3,1,0,0,9,8,6,10,2,5] [] [] t139000 = true := by
  decide +kernel
def t138999 : CertTree := (.branch false t173689 [(2,t173690),(7,t173691)])
theorem t138999_ok : checkTreeNode 11 72 11 [3,1,0,10,9,8,6,0,2,5] [] [] t138999 = true := by
  dsimp only [t138999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173689_ok,t173690_ok,t173691_ok]
  decide +kernel
def t138998 : CertTree := (.conflictDup 0 3 5 7)
theorem t138998_ok : checkTreeNode 11 72 11 [3,1,10,0,9,8,6,0,2,5] [] [] t138998 = true := by
  decide +kernel
def t138997 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138997_ok : checkTreeNode 11 72 11 [3,1,0,0,9,8,6,0,2,5] [10] [] t138997 = true := by
  decide +kernel
def t138996 : CertTree := (.branch false t173686 [(2,t173687),(4,t173688)])
theorem t138996_ok : checkTreeNode 11 72 11 [3,1,0,9,0,8,6,10,2,5] [] [] t138996 = true := by
  dsimp only [t138996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173686_ok,t173687_ok,t173688_ok]
  decide +kernel
def t138995 : CertTree := (.branch false t173683 [(2,t173684),(7,t173685)])
theorem t138995_ok : checkTreeNode 11 72 11 [3,1,0,9,10,8,6,0,2,5] [] [] t138995 = true := by
  dsimp only [t138995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173683_ok,t173684_ok,t173685_ok]
  decide +kernel
def t138994 : CertTree := (.conflictDup 0 3 5 7)
theorem t138994_ok : checkTreeNode 11 72 11 [3,1,10,9,0,8,6,0,2,5] [] [] t138994 = true := by
  decide +kernel
def t138993 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138993_ok : checkTreeNode 11 72 11 [3,1,0,9,0,8,6,0,2,5] [10] [] t138993 = true := by
  decide +kernel
def t138992 : CertTree := (.conflictDup 5 7 7 10)
theorem t138992_ok : checkTreeNode 11 72 11 [3,1,0,0,8,10,6,9,2,5] [] [] t138992 = true := by
  decide +kernel
def t138991 : CertTree := (.advance 7 9 t173682)
theorem t138991_ok : checkTreeNode 11 72 11 [3,1,0,10,8,0,6,9,2,5] [] [] t138991 = true := by
  dsimp only [t138991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173682_ok]
  decide +kernel
def t138990 : CertTree := (.conflictDup 1 3 7 9)
theorem t138990_ok : checkTreeNode 11 72 11 [3,1,10,0,8,0,6,9,2,5] [] [] t138990 = true := by
  decide +kernel
def t138989 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138989_ok : checkTreeNode 11 72 11 [3,1,0,0,8,0,6,9,2,5] [10] [] t138989 = true := by
  decide +kernel
def t138988 : CertTree := (.conflictDup 4 6 7 10)
theorem t138988_ok : checkTreeNode 11 72 11 [3,1,0,0,8,9,6,10,2,5] [] [] t138988 = true := by
  decide +kernel
def t138987 : CertTree := (.branch false t173679 [(2,t173680),(7,t173681)])
theorem t138987_ok : checkTreeNode 11 72 11 [3,1,0,10,8,9,6,0,2,5] [] [] t138987 = true := by
  dsimp only [t138987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173679_ok,t173680_ok,t173681_ok]
  decide +kernel
def t138986 : CertTree := (.advance 1 3 t173678)
theorem t138986_ok : checkTreeNode 11 72 11 [3,1,10,0,8,9,6,0,2,5] [] [] t138986 = true := by
  dsimp only [t138986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173678_ok]
  decide +kernel
def t138985 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138985_ok : checkTreeNode 11 72 11 [3,1,0,0,8,9,6,0,2,5] [10] [] t138985 = true := by
  decide +kernel
def t138984 : CertTree := (.conflictDup 3 5 7 10)
theorem t138984_ok : checkTreeNode 11 72 11 [3,1,0,9,8,0,6,10,2,5] [] [] t138984 = true := by
  decide +kernel
def t138983 : CertTree := (.branch false t173675 [(2,t173676),(7,t173677)])
theorem t138983_ok : checkTreeNode 11 72 11 [3,1,0,9,8,10,6,0,2,5] [] [] t138983 = true := by
  dsimp only [t138983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173675_ok,t173676_ok,t173677_ok]
  decide +kernel
def t138982 : CertTree := (.advance 1 3 t173674)
theorem t138982_ok : checkTreeNode 11 72 11 [3,1,10,9,8,0,6,0,2,5] [] [] t138982 = true := by
  dsimp only [t138982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173674_ok]
  decide +kernel
def t138981 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138981_ok : checkTreeNode 11 72 11 [3,1,0,9,8,0,6,0,2,5] [10] [] t138981 = true := by
  decide +kernel
def t138980 : CertTree := (.branch false t173670 [(3,t173671),(5,t173672),(7,t173673)])
theorem t138980_ok : checkTreeNode 11 72 11 [3,1,9,0,8,0,6,0,2,5] [] [] t138980 = true := by
  dsimp only [t138980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173670_ok,t173671_ok,t173672_ok,t173673_ok]
  decide +kernel
def t138979 : CertTree := (.conflictDup 5 7 7 10)
theorem t138979_ok : checkTreeNode 11 72 11 [3,1,0,8,0,10,6,9,2,5] [] [] t138979 = true := by
  decide +kernel
def t138978 : CertTree := (.advance 7 9 t173669)
theorem t138978_ok : checkTreeNode 11 72 11 [3,1,0,8,10,0,6,9,2,5] [] [] t138978 = true := by
  dsimp only [t138978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173669_ok]
  decide +kernel
def t138977 : CertTree := (.conflictDup 1 3 7 9)
theorem t138977_ok : checkTreeNode 11 72 11 [3,1,10,8,0,0,6,9,2,5] [] [] t138977 = true := by
  decide +kernel
def t138976 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t138976_ok : checkTreeNode 11 72 11 [3,1,0,8,0,0,6,9,2,5] [10] [] t138976 = true := by
  decide +kernel
def t138975 : CertTree := (.branch false t173666 [(2,t173667),(4,t173668)])
theorem t138975_ok : checkTreeNode 11 72 11 [3,1,0,8,0,9,6,10,2,5] [] [] t138975 = true := by
  dsimp only [t138975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173666_ok,t173667_ok,t173668_ok]
  decide +kernel
def t138974 : CertTree := (.branch false t173663 [(2,t173664),(7,t173665)])
theorem t138974_ok : checkTreeNode 11 72 11 [3,1,0,8,10,9,6,0,2,5] [] [] t138974 = true := by
  dsimp only [t138974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173663_ok,t173664_ok,t173665_ok]
  decide +kernel
def t138973 : CertTree := (.advance 1 3 t173662)
theorem t138973_ok : checkTreeNode 11 72 11 [3,1,10,8,0,9,6,0,2,5] [] [] t138973 = true := by
  dsimp only [t138973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173662_ok]
  decide +kernel
def t138972 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138972_ok : checkTreeNode 11 72 11 [3,1,0,8,0,9,6,0,2,5] [10] [] t138972 = true := by
  decide +kernel
def t138971 : CertTree := (.conflictDup 3 5 7 10)
theorem t138971_ok : checkTreeNode 11 72 11 [3,1,0,8,9,0,6,10,2,5] [] [] t138971 = true := by
  decide +kernel
def t138970 : CertTree := (.branch false t173659 [(2,t173660),(7,t173661)])
theorem t138970_ok : checkTreeNode 11 72 11 [3,1,0,8,9,10,6,0,2,5] [] [] t138970 = true := by
  dsimp only [t138970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173659_ok,t173660_ok,t173661_ok]
  decide +kernel
def t138969 : CertTree := (.advance 1 3 t173658)
theorem t138969_ok : checkTreeNode 11 72 11 [3,1,10,8,9,0,6,0,2,5] [] [] t138969 = true := by
  dsimp only [t138969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173658_ok]
  decide +kernel
def t138968 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138968_ok : checkTreeNode 11 72 11 [3,1,0,8,9,0,6,0,2,5] [10] [] t138968 = true := by
  decide +kernel
def t138967 : CertTree := (.branch false t173654 [(4,t173655),(5,t173656),(7,t173657)])
theorem t138967_ok : checkTreeNode 11 72 11 [3,1,9,8,0,0,6,0,2,5] [] [] t138967 = true := by
  dsimp only [t138967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173654_ok,t173655_ok,t173656_ok,t173657_ok]
  decide +kernel
def t138966 : CertTree := (.branch false t173650 [(2,t173651),(4,t173652),(6,t173653)])
theorem t138966_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,0,8,2,5] [] [] t138966 = true := by
  dsimp only [t138966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173650_ok,t173651_ok,t173652_ok,t173653_ok]
  decide +kernel
def t138965 : CertTree := (.conflictDup 4 6 7 10)
theorem t138965_ok : checkTreeNode 11 72 11 [3,1,0,0,10,6,8,9,2,5] [] [] t138965 = true := by
  decide +kernel
def t138964 : CertTree := (.advance 7 9 t173649)
theorem t138964_ok : checkTreeNode 11 72 11 [3,1,0,10,0,6,8,9,2,5] [] [] t138964 = true := by
  dsimp only [t138964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173649_ok]
  decide +kernel
def t138963 : CertTree := (.conflictDup 1 3 7 9)
theorem t138963_ok : checkTreeNode 11 72 11 [3,1,10,0,0,6,8,9,2,5] [] [] t138963 = true := by
  decide +kernel
def t138962 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t138962_ok : checkTreeNode 11 72 11 [3,1,0,0,0,6,8,9,2,5] [10] [] t138962 = true := by
  decide +kernel
def t138961 : CertTree := (.branch false t173646 [(2,t173647),(3,t173648)])
theorem t138961_ok : checkTreeNode 11 72 11 [3,1,0,0,9,6,8,10,2,5] [] [] t138961 = true := by
  dsimp only [t138961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173646_ok,t173647_ok,t173648_ok]
  decide +kernel
def t138960 : CertTree := (.branch false t173643 [(2,t173644),(7,t173645)])
theorem t138960_ok : checkTreeNode 11 72 11 [3,1,0,10,9,6,8,0,2,5] [] [] t138960 = true := by
  dsimp only [t138960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173643_ok,t173644_ok,t173645_ok]
  decide +kernel
def t138959 : CertTree := (.conflictDup 0 3 5 7)
theorem t138959_ok : checkTreeNode 11 72 11 [3,1,10,0,9,6,8,0,2,5] [] [] t138959 = true := by
  decide +kernel
def t138958 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138958_ok : checkTreeNode 11 72 11 [3,1,0,0,9,6,8,0,2,5] [10] [] t138958 = true := by
  decide +kernel
def t138957 : CertTree := (.branch false t173640 [(2,t173641),(4,t173642)])
theorem t138957_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,8,10,2,5] [] [] t138957 = true := by
  dsimp only [t138957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173640_ok,t173641_ok,t173642_ok]
  decide +kernel
def t138956 : CertTree := (.branch false t173637 [(2,t173638),(7,t173639)])
theorem t138956_ok : checkTreeNode 11 72 11 [3,1,0,9,10,6,8,0,2,5] [] [] t138956 = true := by
  dsimp only [t138956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173637_ok,t173638_ok,t173639_ok]
  decide +kernel
def t138955 : CertTree := (.conflictDup 0 3 5 7)
theorem t138955_ok : checkTreeNode 11 72 11 [3,1,10,9,0,6,8,0,2,5] [] [] t138955 = true := by
  decide +kernel
def t138954 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138954_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,8,0,2,5] [10] [] t138954 = true := by
  decide +kernel
def t138953 : CertTree := (.conflictDup 5 7 7 10)
theorem t138953_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,10,9,2,5] [] [] t138953 = true := by
  decide +kernel
def t138952 : CertTree := (.advance 7 9 t173636)
theorem t138952_ok : checkTreeNode 11 72 11 [3,1,0,10,8,6,0,9,2,5] [] [] t138952 = true := by
  dsimp only [t138952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173636_ok]
  decide +kernel
def t138951 : CertTree := (.conflictDup 1 3 7 9)
theorem t138951_ok : checkTreeNode 11 72 11 [3,1,10,0,8,6,0,9,2,5] [] [] t138951 = true := by
  decide +kernel
def t138950 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138950_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,0,9,2,5] [10] [] t138950 = true := by
  decide +kernel
def t138949 : CertTree := (.branch false t173633 [(2,t173634),(3,t173635)])
theorem t138949_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,9,10,2,5] [] [] t138949 = true := by
  dsimp only [t138949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173633_ok,t173634_ok,t173635_ok]
  decide +kernel
def t138948 : CertTree := (.branch false t173630 [(2,t173631),(7,t173632)])
theorem t138948_ok : checkTreeNode 11 72 11 [3,1,0,10,8,6,9,0,2,5] [] [] t138948 = true := by
  dsimp only [t138948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173630_ok,t173631_ok,t173632_ok]
  decide +kernel
def t138947 : CertTree := (.conflictDup 0 3 4 6)
theorem t138947_ok : checkTreeNode 11 72 11 [3,1,10,0,8,6,9,0,2,5] [] [] t138947 = true := by
  decide +kernel
def t138946 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138946_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,9,0,2,5] [10] [] t138946 = true := by
  decide +kernel
def t138945 : CertTree := (.conflictDup 3 5 7 10)
theorem t138945_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,0,10,2,5] [] [] t138945 = true := by
  decide +kernel
def t138944 : CertTree := (.branch false t173627 [(2,t173628),(7,t173629)])
theorem t138944_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,10,0,2,5] [] [] t138944 = true := by
  dsimp only [t138944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173627_ok,t173628_ok,t173629_ok]
  decide +kernel
def t138943 : CertTree := (.conflictDup 0 3 4 6)
theorem t138943_ok : checkTreeNode 11 72 11 [3,1,10,9,8,6,0,0,2,5] [] [] t138943 = true := by
  decide +kernel
def t138942 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138942_ok : checkTreeNode 11 72 11 [3,1,0,9,8,6,0,0,2,5] [10] [] t138942 = true := by
  decide +kernel
def t138941 : CertTree := (.conflictDup 5 7 7 10)
theorem t138941_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,10,9,2,5] [] [] t138941 = true := by
  decide +kernel
def t138940 : CertTree := (.conflictDup 4 6 7 10)
theorem t138940_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,0,9,2,5] [] [] t138940 = true := by
  decide +kernel
def t138939 : CertTree := (.conflictDup 1 3 7 9)
theorem t138939_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,0,9,2,5] [] [] t138939 = true := by
  decide +kernel
def t138938 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138938_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,0,9,2,5] [10] [] t138938 = true := by
  decide +kernel
def t138937 : CertTree := (.branch false t173624 [(2,t173625),(4,t173626)])
theorem t138937_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,9,10,2,5] [] [] t138937 = true := by
  dsimp only [t138937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173624_ok,t173625_ok,t173626_ok]
  decide +kernel
def t138936 : CertTree := (.branch false t173621 [(2,t173622),(7,t173623)])
theorem t138936_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,9,0,2,5] [] [] t138936 = true := by
  dsimp only [t138936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173621_ok,t173622_ok,t173623_ok]
  decide +kernel
def t138935 : CertTree := (.advance 1 3 t173620)
theorem t138935_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,9,0,2,5] [] [] t138935 = true := by
  dsimp only [t138935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173620_ok]
  decide +kernel
def t138934 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138934_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,9,0,2,5] [10] [] t138934 = true := by
  decide +kernel
def t138933 : CertTree := (.conflictDup 3 5 7 10)
theorem t138933_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,0,10,2,5] [] [] t138933 = true := by
  decide +kernel
def t138932 : CertTree := (.branch false t173617 [(2,t173618),(7,t173619)])
theorem t138932_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,10,0,2,5] [] [] t138932 = true := by
  dsimp only [t138932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173617_ok,t173618_ok,t173619_ok]
  decide +kernel
def t138931 : CertTree := (.advance 1 3 t173616)
theorem t138931_ok : checkTreeNode 11 72 11 [3,1,10,8,9,6,0,0,2,5] [] [] t138931 = true := by
  dsimp only [t138931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173616_ok]
  decide +kernel
def t138930 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t138930_ok : checkTreeNode 11 72 11 [3,1,0,8,9,6,0,0,2,5] [10] [] t138930 = true := by
  decide +kernel
def t138929 : CertTree := (.branch false t173612 [(4,t173613),(6,t173614),(7,t173615)])
theorem t138929_ok : checkTreeNode 11 72 11 [3,1,9,8,0,6,0,0,2,5] [] [] t138929 = true := by
  dsimp only [t138929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173612_ok,t173613_ok,t173614_ok,t173615_ok]
  decide +kernel
def t100104 : CertTree := (.branch false t139001 [(2,t139002),(3,t139003),(4,t139004)])
theorem t100104_ok : checkTreeNode 11 72 10 [3,1,0,0,0,8,6,9,2,5] [] [] t100104 = true := by
  dsimp only [t100104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139001_ok,t139002_ok,t139003_ok,t139004_ok]
  decide +kernel
def t100103 : CertTree := (.branch false t138997 [(2,t138998),(3,t138999),(7,t139000)])
theorem t100103_ok : checkTreeNode 11 72 10 [3,1,0,0,9,8,6,0,2,5] [] [] t100103 = true := by
  dsimp only [t100103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138997_ok,t138998_ok,t138999_ok,t139000_ok]
  decide +kernel
def t100102 : CertTree := (.branch false t138993 [(2,t138994),(4,t138995),(7,t138996)])
theorem t100102_ok : checkTreeNode 11 72 10 [3,1,0,9,0,8,6,0,2,5] [] [] t100102 = true := by
  dsimp only [t100102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138993_ok,t138994_ok,t138995_ok,t138996_ok]
  decide +kernel
def t100101 : CertTree := (.dual 2 [(1,p 0x2508162108),(1,p 0x162108)] [])
theorem t100101_ok : checkTreeNode 11 72 10 [3,1,9,0,0,8,6,0,2,5] [] [] t100101 = true := by
  decide +kernel
def t100100 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t100100_ok : checkTreeNode 11 72 10 [3,1,0,0,0,8,6,0,2,5] [9] [] t100100 = true := by
  decide +kernel
def t100099 : CertTree := (.branch false t138989 [(2,t138990),(3,t138991),(5,t138992)])
theorem t100099_ok : checkTreeNode 11 72 10 [3,1,0,0,8,0,6,9,2,5] [] [] t100099 = true := by
  dsimp only [t100099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138989_ok,t138990_ok,t138991_ok,t138992_ok]
  decide +kernel
def t100098 : CertTree := (.branch false t138985 [(2,t138986),(3,t138987),(7,t138988)])
theorem t100098_ok : checkTreeNode 11 72 10 [3,1,0,0,8,9,6,0,2,5] [] [] t100098 = true := by
  dsimp only [t100098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138985_ok,t138986_ok,t138987_ok,t138988_ok]
  decide +kernel
def t100097 : CertTree := (.branch false t138981 [(2,t138982),(5,t138983),(7,t138984)])
theorem t100097_ok : checkTreeNode 11 72 10 [3,1,0,9,8,0,6,0,2,5] [] [] t100097 = true := by
  dsimp only [t100097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138981_ok,t138982_ok,t138983_ok,t138984_ok]
  decide +kernel
def t100096 : CertTree := (.advance 1 3 t138980)
theorem t100096_ok : checkTreeNode 11 72 10 [3,1,9,0,8,0,6,0,2,5] [] [] t100096 = true := by
  dsimp only [t100096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138980_ok]
  decide +kernel
def t100095 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100095_ok : checkTreeNode 11 72 10 [3,1,0,0,8,0,6,0,2,5] [9] [] t100095 = true := by
  decide +kernel
def t100094 : CertTree := (.branch false t138976 [(2,t138977),(4,t138978),(5,t138979)])
theorem t100094_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,6,9,2,5] [] [] t100094 = true := by
  dsimp only [t100094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138976_ok,t138977_ok,t138978_ok,t138979_ok]
  decide +kernel
def t100093 : CertTree := (.branch false t138972 [(2,t138973),(4,t138974),(7,t138975)])
theorem t100093_ok : checkTreeNode 11 72 10 [3,1,0,8,0,9,6,0,2,5] [] [] t100093 = true := by
  dsimp only [t100093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138972_ok,t138973_ok,t138974_ok,t138975_ok]
  decide +kernel
def t100092 : CertTree := (.branch false t138968 [(2,t138969),(5,t138970),(7,t138971)])
theorem t100092_ok : checkTreeNode 11 72 10 [3,1,0,8,9,0,6,0,2,5] [] [] t100092 = true := by
  dsimp only [t100092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138968_ok,t138969_ok,t138970_ok,t138971_ok]
  decide +kernel
def t100091 : CertTree := (.advance 1 3 t138967)
theorem t100091_ok : checkTreeNode 11 72 10 [3,1,9,8,0,0,6,0,2,5] [] [] t100091 = true := by
  dsimp only [t100091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138967_ok]
  decide +kernel
def t100090 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100090_ok : checkTreeNode 11 72 10 [3,1,0,8,0,0,6,0,2,5] [9] [] t100090 = true := by
  decide +kernel
def t100089 : CertTree := (.conflictDup 5 7 7 10)
theorem t100089_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,9,8,2,5] [] [] t100089 = true := by
  decide +kernel
def t100088 : CertTree := (.conflictDup 4 6 7 10)
theorem t100088_ok : checkTreeNode 11 72 10 [3,1,0,0,9,6,0,8,2,5] [] [] t100088 = true := by
  decide +kernel
def t100087 : CertTree := (.advance 7 9 t138966)
theorem t100087_ok : checkTreeNode 11 72 10 [3,1,0,9,0,6,0,8,2,5] [] [] t100087 = true := by
  dsimp only [t100087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138966_ok]
  decide +kernel
def t100086 : CertTree := (.conflictDup 1 3 7 9)
theorem t100086_ok : checkTreeNode 11 72 10 [3,1,9,0,0,6,0,8,2,5] [] [] t100086 = true := by
  decide +kernel
def t100085 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t100085_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,0,8,2,5] [9] [] t100085 = true := by
  decide +kernel
def t100084 : CertTree := (.branch false t138962 [(2,t138963),(3,t138964),(4,t138965)])
theorem t100084_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,8,9,2,5] [] [] t100084 = true := by
  dsimp only [t100084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138962_ok,t138963_ok,t138964_ok,t138965_ok]
  decide +kernel
def t100083 : CertTree := (.branch false t138958 [(2,t138959),(3,t138960),(7,t138961)])
theorem t100083_ok : checkTreeNode 11 72 10 [3,1,0,0,9,6,8,0,2,5] [] [] t100083 = true := by
  dsimp only [t100083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138958_ok,t138959_ok,t138960_ok,t138961_ok]
  decide +kernel
def t100082 : CertTree := (.branch false t138954 [(2,t138955),(4,t138956),(7,t138957)])
theorem t100082_ok : checkTreeNode 11 72 10 [3,1,0,9,0,6,8,0,2,5] [] [] t100082 = true := by
  dsimp only [t100082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138954_ok,t138955_ok,t138956_ok,t138957_ok]
  decide +kernel
def t100081 : CertTree := (.dual 2 [(1,p 0x2508162108),(1,p 0x162108)] [])
theorem t100081_ok : checkTreeNode 11 72 10 [3,1,9,0,0,6,8,0,2,5] [] [] t100081 = true := by
  decide +kernel
def t100080 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t100080_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,8,0,2,5] [9] [] t100080 = true := by
  decide +kernel
def t100079 : CertTree := (.branch false t138950 [(2,t138951),(3,t138952),(6,t138953)])
theorem t100079_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,0,9,2,5] [] [] t100079 = true := by
  dsimp only [t100079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138950_ok,t138951_ok,t138952_ok,t138953_ok]
  decide +kernel
def t100078 : CertTree := (.branch false t138946 [(2,t138947),(3,t138948),(7,t138949)])
theorem t100078_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,9,0,2,5] [] [] t100078 = true := by
  dsimp only [t100078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138946_ok,t138947_ok,t138948_ok,t138949_ok]
  decide +kernel
def t100077 : CertTree := (.branch false t138942 [(2,t138943),(6,t138944),(7,t138945)])
theorem t100077_ok : checkTreeNode 11 72 10 [3,1,0,9,8,6,0,0,2,5] [] [] t100077 = true := by
  dsimp only [t100077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138942_ok,t138943_ok,t138944_ok,t138945_ok]
  decide +kernel
def t100076 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t100076_ok : checkTreeNode 11 72 10 [3,1,9,0,8,6,0,0,2,5] [] [] t100076 = true := by
  decide +kernel
def t100075 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100075_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,0,0,2,5] [9] [] t100075 = true := by
  decide +kernel
def t100074 : CertTree := (.branch false t138938 [(2,t138939),(4,t138940),(6,t138941)])
theorem t100074_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,0,9,2,5] [] [] t100074 = true := by
  dsimp only [t100074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138938_ok,t138939_ok,t138940_ok,t138941_ok]
  decide +kernel
def t100073 : CertTree := (.branch false t138934 [(2,t138935),(4,t138936),(7,t138937)])
theorem t100073_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,9,0,2,5] [] [] t100073 = true := by
  dsimp only [t100073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138934_ok,t138935_ok,t138936_ok,t138937_ok]
  decide +kernel
def t100072 : CertTree := (.branch false t138930 [(2,t138931),(6,t138932),(7,t138933)])
theorem t100072_ok : checkTreeNode 11 72 10 [3,1,0,8,9,6,0,0,2,5] [] [] t100072 = true := by
  dsimp only [t100072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138930_ok,t138931_ok,t138932_ok,t138933_ok]
  decide +kernel
def t100071 : CertTree := (.advance 1 3 t138929)
theorem t100071_ok : checkTreeNode 11 72 10 [3,1,9,8,0,6,0,0,2,5] [] [] t100071 = true := by
  dsimp only [t100071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138929_ok]
  decide +kernel
def t100070 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100070_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,0,0,2,5] [9] [] t100070 = true := by
  decide +kernel
def t61735 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t61735_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,6,8,2,5] [] [] t61735 = true := by
  decide +kernel
def t61734 : CertTree := (.branch false t100100 [(2,t100101),(3,t100102),(4,t100103),(7,t100104)])
theorem t61734_ok : checkTreeNode 11 72 9 [3,1,0,0,0,8,6,0,2,5] [] [] t61734 = true := by
  dsimp only [t61734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100100_ok,t100101_ok,t100102_ok,t100103_ok,t100104_ok]
  decide +kernel
def t61733 : CertTree := (.branch false t100095 [(2,t100096),(3,t100097),(5,t100098),(7,t100099)])
theorem t61733_ok : checkTreeNode 11 72 9 [3,1,0,0,8,0,6,0,2,5] [] [] t61733 = true := by
  dsimp only [t61733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100095_ok,t100096_ok,t100097_ok,t100098_ok,t100099_ok]
  decide +kernel
def t61732 : CertTree := (.branch false t100090 [(2,t100091),(4,t100092),(5,t100093),(7,t100094)])
theorem t61732_ok : checkTreeNode 11 72 9 [3,1,0,8,0,0,6,0,2,5] [] [] t61732 = true := by
  dsimp only [t61732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100090_ok,t100091_ok,t100092_ok,t100093_ok,t100094_ok]
  decide +kernel
def t61731 : CertTree := (.dual 2 [(1,p 0x94206962108),(1,p 0x6962108)] [])
theorem t61731_ok : checkTreeNode 11 72 9 [3,1,8,0,0,0,6,0,2,5] [] [] t61731 = true := by
  decide +kernel
def t61730 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t61730_ok : checkTreeNode 11 72 9 [3,1,0,0,0,0,6,0,2,5] [8] [] t61730 = true := by
  decide +kernel
def t61729 : CertTree := (.branch false t100085 [(2,t100086),(3,t100087),(4,t100088),(6,t100089)])
theorem t61729_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,8,2,5] [] [] t61729 = true := by
  dsimp only [t61729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100085_ok,t100086_ok,t100087_ok,t100088_ok,t100089_ok]
  decide +kernel
def t61728 : CertTree := (.branch false t100080 [(2,t100081),(3,t100082),(4,t100083),(7,t100084)])
theorem t61728_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,8,0,2,5] [] [] t61728 = true := by
  dsimp only [t61728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100080_ok,t100081_ok,t100082_ok,t100083_ok,t100084_ok]
  decide +kernel
def t61727 : CertTree := (.branch false t100075 [(2,t100076),(3,t100077),(6,t100078),(7,t100079)])
theorem t61727_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,0,0,2,5] [] [] t61727 = true := by
  dsimp only [t61727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100075_ok,t100076_ok,t100077_ok,t100078_ok,t100079_ok]
  decide +kernel
def t61726 : CertTree := (.branch false t100070 [(2,t100071),(4,t100072),(6,t100073),(7,t100074)])
theorem t61726_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,0,0,2,5] [] [] t61726 = true := by
  dsimp only [t61726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100070_ok,t100071_ok,t100072_ok,t100073_ok,t100074_ok]
  decide +kernel
def t61725 : CertTree := (.dual 2 [(1,p 0x131ce7162108),(1,p 0x1ce7162108)] [])
theorem t61725_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,0,0,2,5] [] [] t61725 = true := by
  decide +kernel
def t61724 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t61724_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,0,0,2,5] [8] [] t61724 = true := by
  decide +kernel
def t31470 : CertTree := (.branch false t61730 [(2,t61731),(3,t61732),(4,t61733),(5,t61734),(7,t61735)])
theorem t31470_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,6,0,2,5] [] [] t31470 = true := by
  dsimp only [t31470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61730_ok,t61731_ok,t61732_ok,t61733_ok,t61734_ok,t61735_ok]
  decide +kernel
def t31469 : CertTree := (.branch false t61724 [(2,t61725),(3,t61726),(4,t61727),(6,t61728),(7,t61729)])
theorem t31469_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,0,0,2,5] [] [] t31469 = true := by
  dsimp only [t31469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61724_ok,t61725_ok,t61726_ok,t61727_ok,t61728_ok,t61729_ok]
  decide +kernel
def t13288 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t13288_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,0,0,2,3] [6] [] t13288 = true := by
  decide +kernel
def t13220 : CertTree := (.dual 1 [(1,p 0x79a59218c6)] [])
theorem t13220_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,6,2,5] [] [] t13220 = true := by
  decide +kernel
def t13219 : CertTree := (.advance 8 10 t31470)
theorem t13219_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,6,0,2,5] [] [] t13219 = true := by
  dsimp only [t13219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31470_ok]
  decide +kernel
def t13218 : CertTree := (.advance 8 10 t31469)
theorem t13218_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,0,0,2,5] [] [] t13218 = true := by
  dsimp only [t13218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31469_ok]
  decide +kernel
end Pure11L72
