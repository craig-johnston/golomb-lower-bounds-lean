import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220493 : CertTree := (.conflictDup 0 4 6 9)
theorem t220493_ok : checkTreeNode 11 72 15 [1,2,14,7,10,8,13,6,5,4] [12] [] t220493 = true := by
  decide +kernel
def t220492 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220492_ok : checkTreeNode 11 72 15 [1,2,0,7,10,8,13,6,5,4] [14,12] [] t220492 = true := by
  decide +kernel
def t220491 : CertTree := (.conflictDup 1 3 7 9)
theorem t220491_ok : checkTreeNode 11 72 15 [1,2,14,10,8,7,6,11,5,4] [12] [] t220491 = true := by
  decide +kernel
def t220490 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220490_ok : checkTreeNode 11 72 15 [1,2,0,10,8,7,6,11,5,4] [14,12] [] t220490 = true := by
  decide +kernel
def t208051 : CertTree := (.conflictDup 1 3 7 10)
theorem t208051_ok : checkTreeNode 11 72 14 [1,2,13,8,12,7,10,6,5,4] [] [] t208051 = true := by
  decide +kernel
def t208050 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t208050_ok : checkTreeNode 11 72 14 [1,2,0,8,12,7,10,6,5,4] [13] [] t208050 = true := by
  decide +kernel
def t208049 : CertTree := (.conflictDup 1 3 7 10)
theorem t208049_ok : checkTreeNode 11 72 14 [1,2,13,7,10,12,8,6,5,4] [] [] t208049 = true := by
  decide +kernel
def t208048 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t208048_ok : checkTreeNode 11 72 14 [1,2,0,7,10,12,8,6,5,4] [13] [] t208048 = true := by
  decide +kernel
def t208047 : CertTree := (.conflictDup 1 3 7 10)
theorem t208047_ok : checkTreeNode 11 72 14 [1,2,13,7,12,8,10,6,5,4] [] [] t208047 = true := by
  decide +kernel
def t208046 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t208046_ok : checkTreeNode 11 72 14 [1,2,0,7,12,8,10,6,5,4] [13] [] t208046 = true := by
  decide +kernel
def t208045 : CertTree := (.branch false t220492 [(2,t220493)])
theorem t208045_ok : checkTreeNode 11 72 14 [1,2,0,7,10,8,13,6,5,4] [12] [] t208045 = true := by
  dsimp only [t208045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220492_ok,t220493_ok]
  decide +kernel
def t208044 : CertTree := (.conflictDup 1 3 7 10)
theorem t208044_ok : checkTreeNode 11 72 14 [1,2,13,7,10,8,0,6,5,4] [12] [] t208044 = true := by
  decide +kernel
def t208043 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t208043_ok : checkTreeNode 11 72 14 [1,2,0,7,10,8,0,6,5,4] [13,12] [] t208043 = true := by
  decide +kernel
def t208042 : CertTree := (.branch false t220490 [(2,t220491)])
theorem t208042_ok : checkTreeNode 11 72 14 [1,2,0,10,8,7,6,11,5,4] [12] [] t208042 = true := by
  dsimp only [t208042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220490_ok,t220491_ok]
  decide +kernel
def t208041 : CertTree := (.conflictDup 0 3 7 9)
theorem t208041_ok : checkTreeNode 11 72 14 [1,2,13,8,7,12,6,11,5,4] [10] [] t208041 = true := by
  decide +kernel
def t208040 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208040_ok : checkTreeNode 11 72 14 [1,2,0,8,7,12,6,11,5,4] [13,10] [] t208040 = true := by
  decide +kernel
def t184586 : CertTree := (.conflictDup 4 6 6 10)
theorem t184586_ok : checkTreeNode 11 72 13 [1,2,0,8,12,10,7,6,5,4] [] [] t184586 = true := by
  decide +kernel
def t184585 : CertTree := (.conflictDup 0 3 7 10)
theorem t184585_ok : checkTreeNode 11 72 13 [1,2,12,8,0,10,7,6,5,4] [] [] t184585 = true := by
  decide +kernel
def t184584 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t184584_ok : checkTreeNode 11 72 13 [1,2,0,8,0,10,7,6,5,4] [12] [] t184584 = true := by
  decide +kernel
def t184583 : CertTree := (.branch false t208050 [(2,t208051)])
theorem t184583_ok : checkTreeNode 11 72 13 [1,2,0,8,12,7,10,6,5,4] [] [] t184583 = true := by
  dsimp only [t184583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208050_ok,t208051_ok]
  decide +kernel
def t184582 : CertTree := (.conflictDup 0 3 7 10)
theorem t184582_ok : checkTreeNode 11 72 13 [1,2,12,8,0,7,10,6,5,4] [] [] t184582 = true := by
  decide +kernel
def t184581 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t184581_ok : checkTreeNode 11 72 13 [1,2,0,8,0,7,10,6,5,4] [12] [] t184581 = true := by
  decide +kernel
def t184580 : CertTree := (.conflictDup 3 5 6 8)
theorem t184580_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,12,6,5,4] [] [] t184580 = true := by
  decide +kernel
def t184579 : CertTree := (.conflictDup 0 3 7 10)
theorem t184579_ok : checkTreeNode 11 72 13 [1,2,12,8,10,7,0,6,5,4] [] [] t184579 = true := by
  decide +kernel
def t184578 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t184578_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,0,6,5,4] [12] [] t184578 = true := by
  decide +kernel
def t184577 : CertTree := (.conflictDup 3 5 6 9)
theorem t184577_ok : checkTreeNode 11 72 13 [1,2,0,12,7,10,8,6,5,4] [] [] t184577 = true := by
  decide +kernel
def t184576 : CertTree := (.conflictDup 0 3 7 10)
theorem t184576_ok : checkTreeNode 11 72 13 [1,2,12,0,7,10,8,6,5,4] [] [] t184576 = true := by
  decide +kernel
def t184575 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t184575_ok : checkTreeNode 11 72 13 [1,2,0,0,7,10,8,6,5,4] [12] [] t184575 = true := by
  decide +kernel
def t184574 : CertTree := (.conflictDup 4 6 6 9)
theorem t184574_ok : checkTreeNode 11 72 13 [1,2,0,10,7,12,8,6,5,4] [] [] t184574 = true := by
  decide +kernel
def t184573 : CertTree := (.conflictDup 0 3 7 10)
theorem t184573_ok : checkTreeNode 11 72 13 [1,2,12,10,7,0,8,6,5,4] [] [] t184573 = true := by
  decide +kernel
def t184572 : CertTree := (.dual 10000 [(455,p 0x4c6314318824418820c2),(227,p 0x446314318824418820c2),(454,p 0x446314318824418818c2),(1819,p 0xd18c50e18c4),(227,p 0x318c)] [])
theorem t184572_ok : checkTreeNode 11 72 13 [1,2,0,10,7,0,8,6,5,4] [12] [] t184572 = true := by
  decide +kernel
def t184571 : CertTree := (.conflictDup 3 5 6 9)
theorem t184571_ok : checkTreeNode 11 72 13 [1,2,0,7,12,10,8,6,5,4] [] [] t184571 = true := by
  decide +kernel
def t184570 : CertTree := (.conflictDup 0 3 7 10)
theorem t184570_ok : checkTreeNode 11 72 13 [1,2,12,7,0,10,8,6,5,4] [] [] t184570 = true := by
  decide +kernel
def t184569 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t184569_ok : checkTreeNode 11 72 13 [1,2,0,7,0,10,8,6,5,4] [12] [] t184569 = true := by
  decide +kernel
def t184568 : CertTree := (.branch false t208048 [(2,t208049)])
theorem t184568_ok : checkTreeNode 11 72 13 [1,2,0,7,10,12,8,6,5,4] [] [] t184568 = true := by
  dsimp only [t184568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208048_ok,t208049_ok]
  decide +kernel
def t184567 : CertTree := (.conflictDup 0 3 7 10)
theorem t184567_ok : checkTreeNode 11 72 13 [1,2,12,7,10,0,8,6,5,4] [] [] t184567 = true := by
  decide +kernel
def t184566 : CertTree := (.dual 10000 [(455,p 0x4c6314318824418820c2),(227,p 0x446314318824418820c2),(454,p 0x446314318824418818c2),(1819,p 0xd18c50e18c4),(227,p 0x318c)] [])
theorem t184566_ok : checkTreeNode 11 72 13 [1,2,0,7,10,0,8,6,5,4] [12] [] t184566 = true := by
  decide +kernel
def t184565 : CertTree := (.branch false t208046 [(2,t208047)])
theorem t184565_ok : checkTreeNode 11 72 13 [1,2,0,7,12,8,10,6,5,4] [] [] t184565 = true := by
  dsimp only [t184565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208046_ok,t208047_ok]
  decide +kernel
def t184564 : CertTree := (.conflictDup 0 3 7 10)
theorem t184564_ok : checkTreeNode 11 72 13 [1,2,12,7,0,8,10,6,5,4] [] [] t184564 = true := by
  decide +kernel
def t184563 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t184563_ok : checkTreeNode 11 72 13 [1,2,0,7,0,8,10,6,5,4] [12] [] t184563 = true := by
  decide +kernel
def t184562 : CertTree := (.conflictDup 4 6 6 8)
theorem t184562_ok : checkTreeNode 11 72 13 [1,2,0,7,10,8,12,6,5,4] [] [] t184562 = true := by
  decide +kernel
def t184561 : CertTree := (.conflictDup 0 3 7 10)
theorem t184561_ok : checkTreeNode 11 72 13 [1,2,12,7,10,8,0,6,5,4] [] [] t184561 = true := by
  decide +kernel
def t184560 : CertTree := (.branch false t208043 [(2,t208044),(6,t208045)])
theorem t184560_ok : checkTreeNode 11 72 13 [1,2,0,7,10,8,0,6,5,4] [12] [] t184560 = true := by
  dsimp only [t184560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208043_ok,t208044_ok,t208045_ok]
  decide +kernel
def t184559 : CertTree := (.conflictDup 2 4 6 9)
theorem t184559_ok : checkTreeNode 11 72 13 [1,2,12,10,8,7,6,11,5,4] [] [] t184559 = true := by
  decide +kernel
def t184558 : CertTree := (.advance 5 7 t208042)
theorem t184558_ok : checkTreeNode 11 72 13 [1,2,0,10,8,7,6,11,5,4] [12] [] t184558 = true := by
  dsimp only [t184558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208042_ok]
  decide +kernel
def t184557 : CertTree := (.conflictDup 4 7 7 10)
theorem t184557_ok : checkTreeNode 11 72 13 [1,2,0,10,8,7,6,12,5,4] [11] [] t184557 = true := by
  decide +kernel
def t184556 : CertTree := (.conflictDup 0 3 4 6)
theorem t184556_ok : checkTreeNode 11 72 13 [1,2,12,10,8,7,6,0,5,4] [11] [] t184556 = true := by
  decide +kernel
def t184555 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184555_ok : checkTreeNode 11 72 13 [1,2,0,10,8,7,6,0,5,4] [12,11] [] t184555 = true := by
  decide +kernel
def t184554 : CertTree := (.conflictDup 4 7 7 10)
theorem t184554_ok : checkTreeNode 11 72 13 [1,2,0,11,8,7,6,12,5,4] [10] [] t184554 = true := by
  decide +kernel
def t184553 : CertTree := (.conflictDup 0 3 4 6)
theorem t184553_ok : checkTreeNode 11 72 13 [1,2,12,11,8,7,6,0,5,4] [10] [] t184553 = true := by
  decide +kernel
def t184552 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184552_ok : checkTreeNode 11 72 13 [1,2,0,11,8,7,6,0,5,4] [12,10] [] t184552 = true := by
  decide +kernel
def t184551 : CertTree := (.conflictDup 4 6 7 9)
theorem t184551_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,6,12,5,4] [11] [] t184551 = true := by
  decide +kernel
def t184550 : CertTree := (.conflictDup 0 4 4 7)
theorem t184550_ok : checkTreeNode 11 72 13 [1,2,12,8,10,7,6,0,5,4] [11] [] t184550 = true := by
  decide +kernel
def t184549 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184549_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,6,0,5,4] [12,11] [] t184549 = true := by
  decide +kernel
def t184548 : CertTree := (.conflictDup 4 6 6 8)
theorem t184548_ok : checkTreeNode 11 72 13 [1,2,0,8,11,7,6,12,5,4] [10] [] t184548 = true := by
  decide +kernel
def t184547 : CertTree := (.dual 10000 [(1111,p 0x2a4a0e),(4445,p 0x4210)] [])
theorem t184547_ok : checkTreeNode 11 72 13 [1,2,12,8,11,7,6,0,5,4] [10] [] t184547 = true := by
  decide +kernel
def t184546 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184546_ok : checkTreeNode 11 72 13 [1,2,0,8,11,7,6,0,5,4] [12,10] [] t184546 = true := by
  decide +kernel
def t184545 : CertTree := (.conflictDup 4 7 7 10)
theorem t184545_ok : checkTreeNode 11 72 13 [1,2,0,10,7,8,6,12,5,4] [11] [] t184545 = true := by
  decide +kernel
def t184544 : CertTree := (.conflictDup 1 3 5 7)
theorem t184544_ok : checkTreeNode 11 72 13 [1,2,12,10,7,8,6,0,5,4] [11] [] t184544 = true := by
  decide +kernel
def t184543 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184543_ok : checkTreeNode 11 72 13 [1,2,0,10,7,8,6,0,5,4] [12,11] [] t184543 = true := by
  decide +kernel
def t184542 : CertTree := (.conflictDup 4 7 7 10)
theorem t184542_ok : checkTreeNode 11 72 13 [1,2,0,11,7,8,6,12,5,4] [10] [] t184542 = true := by
  decide +kernel
def t184541 : CertTree := (.conflictDup 1 3 5 7)
theorem t184541_ok : checkTreeNode 11 72 13 [1,2,12,11,7,8,6,0,5,4] [10] [] t184541 = true := by
  decide +kernel
def t184540 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184540_ok : checkTreeNode 11 72 13 [1,2,0,11,7,8,6,0,5,4] [12,10] [] t184540 = true := by
  decide +kernel
def t184539 : CertTree := (.conflictDup 1 4 7 10)
theorem t184539_ok : checkTreeNode 11 72 13 [1,2,11,8,7,10,6,12,5,4] [] [] t184539 = true := by
  decide +kernel
def t184538 : CertTree := (.dual 11 [(1,p 0x54a41c420c),(1,p 0x2a420e)] [])
theorem t184538_ok : checkTreeNode 11 72 13 [1,2,11,8,7,10,6,0,5,4] [12] [] t184538 = true := by
  decide +kernel
def t184537 : CertTree := (.conflictDup 4 6 7 9)
theorem t184537_ok : checkTreeNode 11 72 13 [1,2,0,8,7,10,6,12,5,4] [11] [] t184537 = true := by
  decide +kernel
def t184536 : CertTree := (.conflictDup 0 4 4 7)
theorem t184536_ok : checkTreeNode 11 72 13 [1,2,12,8,7,10,6,0,5,4] [11] [] t184536 = true := by
  decide +kernel
def t184535 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184535_ok : checkTreeNode 11 72 13 [1,2,0,8,7,10,6,0,5,4] [12,11] [] t184535 = true := by
  decide +kernel
def t184534 : CertTree := (.branch false t208040 [(2,t208041)])
theorem t184534_ok : checkTreeNode 11 72 13 [1,2,0,8,7,12,6,11,5,4] [10] [] t184534 = true := by
  dsimp only [t184534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208040_ok,t208041_ok]
  decide +kernel
def t184533 : CertTree := (.conflictDup 2 4 7 10)
theorem t184533_ok : checkTreeNode 11 72 13 [1,2,12,8,7,0,6,11,5,4] [10] [] t184533 = true := by
  decide +kernel
def t184532 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184532_ok : checkTreeNode 11 72 13 [1,2,0,8,7,0,6,11,5,4] [12,10] [] t184532 = true := by
  decide +kernel
def t184531 : CertTree := (.conflictDup 5 7 7 9)
theorem t184531_ok : checkTreeNode 11 72 13 [1,2,0,8,7,11,6,12,5,4] [10] [] t184531 = true := by
  decide +kernel
def t184530 : CertTree := (.conflictDup 0 3 3 5)
theorem t184530_ok : checkTreeNode 11 72 13 [1,2,12,8,7,11,6,0,5,4] [10] [] t184530 = true := by
  decide +kernel
def t184529 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184529_ok : checkTreeNode 11 72 13 [1,2,0,8,7,11,6,0,5,4] [12,10] [] t184529 = true := by
  decide +kernel
def t184528 : CertTree := (.conflictDup 2 4 6 9)
theorem t184528_ok : checkTreeNode 11 72 13 [1,2,12,7,11,10,6,8,5,4] [] [] t184528 = true := by
  decide +kernel
def t184527 : CertTree := (.dual 10001 [(833,p 0x2c418820c2),(834,p 0x24418818c2)] [])
theorem t184527_ok : checkTreeNode 11 72 13 [1,2,0,7,11,10,6,8,5,4] [12] [] t184527 = true := by
  decide +kernel
def t184526 : CertTree := (.conflictDup 3 5 7 9)
theorem t184526_ok : checkTreeNode 11 72 13 [1,2,0,7,10,8,6,12,5,4] [11] [] t184526 = true := by
  decide +kernel
def t184525 : CertTree := (.conflictDup 1 3 5 7)
theorem t184525_ok : checkTreeNode 11 72 13 [1,2,12,7,10,8,6,0,5,4] [11] [] t184525 = true := by
  decide +kernel
def t184524 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184524_ok : checkTreeNode 11 72 13 [1,2,0,7,10,8,6,0,5,4] [12,11] [] t184524 = true := by
  decide +kernel
def t184523 : CertTree := (.conflictDup 3 5 6 8)
theorem t184523_ok : checkTreeNode 11 72 13 [1,2,0,7,11,8,6,12,5,4] [10] [] t184523 = true := by
  decide +kernel
def t184522 : CertTree := (.conflictDup 1 3 5 7)
theorem t184522_ok : checkTreeNode 11 72 13 [1,2,12,7,11,8,6,0,5,4] [10] [] t184522 = true := by
  decide +kernel
def t184521 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184521_ok : checkTreeNode 11 72 13 [1,2,0,7,11,8,6,0,5,4] [12,10] [] t184521 = true := by
  decide +kernel
def t184520 : CertTree := (.conflictDup 4 6 6 8)
theorem t184520_ok : checkTreeNode 11 72 13 [1,2,0,7,8,10,6,12,5,4] [11] [] t184520 = true := by
  decide +kernel
def t184519 : CertTree := (.conflictDup 0 3 3 5)
theorem t184519_ok : checkTreeNode 11 72 13 [1,2,12,7,8,10,6,0,5,4] [11] [] t184519 = true := by
  decide +kernel
def t184518 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184518_ok : checkTreeNode 11 72 13 [1,2,0,7,8,10,6,0,5,4] [12,11] [] t184518 = true := by
  decide +kernel
def t184517 : CertTree := (.conflictDup 4 6 7 10)
theorem t184517_ok : checkTreeNode 11 72 13 [1,2,0,7,8,12,6,11,5,4] [10] [] t184517 = true := by
  decide +kernel
def t184516 : CertTree := (.conflictDup 0 4 6 9)
theorem t184516_ok : checkTreeNode 11 72 13 [1,2,12,7,8,0,6,11,5,4] [10] [] t184516 = true := by
  decide +kernel
def t184515 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184515_ok : checkTreeNode 11 72 13 [1,2,0,7,8,0,6,11,5,4] [12,10] [] t184515 = true := by
  decide +kernel
def t184514 : CertTree := (.conflictDup 5 7 7 9)
theorem t184514_ok : checkTreeNode 11 72 13 [1,2,0,7,8,11,6,12,5,4] [10] [] t184514 = true := by
  decide +kernel
def t184513 : CertTree := (.conflictDup 2 4 4 6)
theorem t184513_ok : checkTreeNode 11 72 13 [1,2,12,7,8,11,6,0,5,4] [10] [] t184513 = true := by
  decide +kernel
def t184512 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184512_ok : checkTreeNode 11 72 13 [1,2,0,7,8,11,6,0,5,4] [12,10] [] t184512 = true := by
  decide +kernel
def t152547 : CertTree := (.branch false t184584 [(2,t184585),(4,t184586)])
theorem t152547_ok : checkTreeNode 11 72 12 [1,2,0,8,0,10,7,6,5,4] [] [] t152547 = true := by
  dsimp only [t152547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184584_ok,t184585_ok,t184586_ok]
  decide +kernel
def t152546 : CertTree := (.branch false t184581 [(2,t184582),(4,t184583)])
theorem t152546_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,10,6,5,4] [] [] t152546 = true := by
  dsimp only [t152546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184581_ok,t184582_ok,t184583_ok]
  decide +kernel
def t152545 : CertTree := (.branch false t184578 [(2,t184579),(6,t184580)])
theorem t152545_ok : checkTreeNode 11 72 12 [1,2,0,8,10,7,0,6,5,4] [] [] t152545 = true := by
  dsimp only [t152545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184578_ok,t184579_ok,t184580_ok]
  decide +kernel
def t152544 : CertTree := (.branch false t184575 [(2,t184576),(3,t184577)])
theorem t152544_ok : checkTreeNode 11 72 12 [1,2,0,0,7,10,8,6,5,4] [] [] t152544 = true := by
  dsimp only [t152544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184575_ok,t184576_ok,t184577_ok]
  decide +kernel
def t152543 : CertTree := (.branch false t184572 [(2,t184573),(5,t184574)])
theorem t152543_ok : checkTreeNode 11 72 12 [1,2,0,10,7,0,8,6,5,4] [] [] t152543 = true := by
  dsimp only [t152543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184572_ok,t184573_ok,t184574_ok]
  decide +kernel
def t152542 : CertTree := (.branch false t184569 [(2,t184570),(4,t184571)])
theorem t152542_ok : checkTreeNode 11 72 12 [1,2,0,7,0,10,8,6,5,4] [] [] t152542 = true := by
  dsimp only [t152542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184569_ok,t184570_ok,t184571_ok]
  decide +kernel
def t152541 : CertTree := (.branch false t184566 [(2,t184567),(5,t184568)])
theorem t152541_ok : checkTreeNode 11 72 12 [1,2,0,7,10,0,8,6,5,4] [] [] t152541 = true := by
  dsimp only [t152541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184566_ok,t184567_ok,t184568_ok]
  decide +kernel
def t152540 : CertTree := (.branch false t184563 [(2,t184564),(4,t184565)])
theorem t152540_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,10,6,5,4] [] [] t152540 = true := by
  dsimp only [t152540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184563_ok,t184564_ok,t184565_ok]
  decide +kernel
def t152539 : CertTree := (.branch false t184560 [(2,t184561),(6,t184562)])
theorem t152539_ok : checkTreeNode 11 72 12 [1,2,0,7,10,8,0,6,5,4] [] [] t152539 = true := by
  dsimp only [t152539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184560_ok,t184561_ok,t184562_ok]
  decide +kernel
def t152538 : CertTree := (.conflictDup 3 5 5 8)
theorem t152538_ok : checkTreeNode 11 72 12 [1,2,0,10,11,8,6,7,5,4] [] [] t152538 = true := by
  decide +kernel
def t152537 : CertTree := (.conflictDup 1 3 6 8)
theorem t152537_ok : checkTreeNode 11 72 12 [1,2,11,10,0,8,6,7,5,4] [] [] t152537 = true := by
  decide +kernel
def t152536 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t152536_ok : checkTreeNode 11 72 12 [1,2,0,10,0,8,6,7,5,4] [11] [] t152536 = true := by
  decide +kernel
def t152535 : CertTree := (.branch false t184558 [(2,t184559)])
theorem t152535_ok : checkTreeNode 11 72 12 [1,2,0,10,8,7,6,11,5,4] [] [] t152535 = true := by
  dsimp only [t152535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184558_ok,t184559_ok]
  decide +kernel
def t152534 : CertTree := (.conflictDup 1 3 5 7)
theorem t152534_ok : checkTreeNode 11 72 12 [1,2,11,10,8,7,6,0,5,4] [] [] t152534 = true := by
  decide +kernel
def t152533 : CertTree := (.branch false t184555 [(2,t184556),(7,t184557)])
theorem t152533_ok : checkTreeNode 11 72 12 [1,2,0,10,8,7,6,0,5,4] [11] [] t152533 = true := by
  dsimp only [t152533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184555_ok,t184556_ok,t184557_ok]
  decide +kernel
def t152532 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t152532_ok : checkTreeNode 11 72 12 [1,2,0,0,8,7,6,11,5,4] [10] [] t152532 = true := by
  decide +kernel
def t152531 : CertTree := (.branch false t184552 [(2,t184553),(7,t184554)])
theorem t152531_ok : checkTreeNode 11 72 12 [1,2,0,11,8,7,6,0,5,4] [10] [] t152531 = true := by
  dsimp only [t152531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184552_ok,t184553_ok,t184554_ok]
  decide +kernel
def t152530 : CertTree := (.conflictDup 1 3 5 7)
theorem t152530_ok : checkTreeNode 11 72 12 [1,2,11,0,8,7,6,0,5,4] [10] [] t152530 = true := by
  decide +kernel
def t152529 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t152529_ok : checkTreeNode 11 72 12 [1,2,0,0,8,7,6,0,5,4] [11,10] [] t152529 = true := by
  decide +kernel
def t152528 : CertTree := (.conflictDup 3 5 7 10)
theorem t152528_ok : checkTreeNode 11 72 12 [1,2,0,8,11,7,6,10,5,4] [] [] t152528 = true := by
  decide +kernel
def t152527 : CertTree := (.conflictDup 2 4 7 10)
theorem t152527_ok : checkTreeNode 11 72 12 [1,2,11,8,0,7,6,10,5,4] [] [] t152527 = true := by
  decide +kernel
def t152526 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t152526_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,6,10,5,4] [11] [] t152526 = true := by
  decide +kernel
def t152525 : CertTree := (.conflictDup 4 6 6 8)
theorem t152525_ok : checkTreeNode 11 72 12 [1,2,0,8,10,7,6,11,5,4] [] [] t152525 = true := by
  decide +kernel
def t152524 : CertTree := (.conflictDup 1 3 5 7)
theorem t152524_ok : checkTreeNode 11 72 12 [1,2,11,8,10,7,6,0,5,4] [] [] t152524 = true := by
  decide +kernel
def t152523 : CertTree := (.branch false t184549 [(2,t184550),(7,t184551)])
theorem t152523_ok : checkTreeNode 11 72 12 [1,2,0,8,10,7,6,0,5,4] [11] [] t152523 = true := by
  dsimp only [t152523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184549_ok,t184550_ok,t184551_ok]
  decide +kernel
def t152522 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t152522_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,6,11,5,4] [10] [] t152522 = true := by
  decide +kernel
def t152521 : CertTree := (.branch false t184546 [(2,t184547),(7,t184548)])
theorem t152521_ok : checkTreeNode 11 72 12 [1,2,0,8,11,7,6,0,5,4] [10] [] t152521 = true := by
  dsimp only [t152521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184546_ok,t184547_ok,t184548_ok]
  decide +kernel
def t152520 : CertTree := (.conflictDup 1 3 5 7)
theorem t152520_ok : checkTreeNode 11 72 12 [1,2,11,8,0,7,6,0,5,4] [10] [] t152520 = true := by
  decide +kernel
def t152519 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t152519_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,6,0,5,4] [11,10] [] t152519 = true := by
  decide +kernel
def t152518 : CertTree := (.conflictDup 3 5 6 8)
theorem t152518_ok : checkTreeNode 11 72 12 [1,2,0,10,7,8,6,11,5,4] [] [] t152518 = true := by
  decide +kernel
def t152517 : CertTree := (.conflictDup 0 3 5 7)
theorem t152517_ok : checkTreeNode 11 72 12 [1,2,11,10,7,8,6,0,5,4] [] [] t152517 = true := by
  decide +kernel
def t152516 : CertTree := (.branch false t184543 [(2,t184544),(7,t184545)])
theorem t152516_ok : checkTreeNode 11 72 12 [1,2,0,10,7,8,6,0,5,4] [11] [] t152516 = true := by
  dsimp only [t152516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184543_ok,t184544_ok,t184545_ok]
  decide +kernel
def t152515 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t152515_ok : checkTreeNode 11 72 12 [1,2,10,0,7,8,6,11,5,4] [] [] t152515 = true := by
  decide +kernel
def t152514 : CertTree := (.conflictDup 2 4 4 7)
theorem t152514_ok : checkTreeNode 11 72 12 [1,2,10,11,7,8,6,0,5,4] [] [] t152514 = true := by
  decide +kernel
def t152513 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t152513_ok : checkTreeNode 11 72 12 [1,2,10,0,7,8,6,0,5,4] [11] [] t152513 = true := by
  decide +kernel
def t152512 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t152512_ok : checkTreeNode 11 72 12 [1,2,0,0,7,8,6,11,5,4] [10] [] t152512 = true := by
  decide +kernel
def t152511 : CertTree := (.branch false t184540 [(2,t184541),(7,t184542)])
theorem t152511_ok : checkTreeNode 11 72 12 [1,2,0,11,7,8,6,0,5,4] [10] [] t152511 = true := by
  dsimp only [t152511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184540_ok,t184541_ok,t184542_ok]
  decide +kernel
def t152510 : CertTree := (.conflictDup 0 3 5 7)
theorem t152510_ok : checkTreeNode 11 72 12 [1,2,11,0,7,8,6,0,5,4] [10] [] t152510 = true := by
  decide +kernel
def t152509 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t152509_ok : checkTreeNode 11 72 12 [1,2,0,0,7,8,6,0,5,4] [11,10] [] t152509 = true := by
  decide +kernel
def t152508 : CertTree := (.conflictDup 5 7 7 9)
theorem t152508_ok : checkTreeNode 11 72 12 [1,2,0,8,7,10,6,11,5,4] [] [] t152508 = true := by
  decide +kernel
def t152507 : CertTree := (.branch false t184538 [(7,t184539)])
theorem t152507_ok : checkTreeNode 11 72 12 [1,2,11,8,7,10,6,0,5,4] [] [] t152507 = true := by
  dsimp only [t152507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184538_ok,t184539_ok]
  decide +kernel
def t152506 : CertTree := (.branch false t184535 [(2,t184536),(7,t184537)])
theorem t152506_ok : checkTreeNode 11 72 12 [1,2,0,8,7,10,6,0,5,4] [11] [] t152506 = true := by
  dsimp only [t152506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184535_ok,t184536_ok,t184537_ok]
  decide +kernel
def t152505 : CertTree := (.conflictDup 1 4 7 10)
theorem t152505_ok : checkTreeNode 11 72 12 [1,2,10,8,7,0,6,11,5,4] [] [] t152505 = true := by
  decide +kernel
def t152504 : CertTree := (.conflictDup 2 4 4 6)
theorem t152504_ok : checkTreeNode 11 72 12 [1,2,10,8,7,11,6,0,5,4] [] [] t152504 = true := by
  decide +kernel
def t152503 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t152503_ok : checkTreeNode 11 72 12 [1,2,10,8,7,0,6,0,5,4] [11] [] t152503 = true := by
  decide +kernel
def t152502 : CertTree := (.branch false t184532 [(2,t184533),(5,t184534)])
theorem t152502_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,6,11,5,4] [10] [] t152502 = true := by
  dsimp only [t152502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184532_ok,t184533_ok,t184534_ok]
  decide +kernel
def t152501 : CertTree := (.branch false t184529 [(2,t184530),(7,t184531)])
theorem t152501_ok : checkTreeNode 11 72 12 [1,2,0,8,7,11,6,0,5,4] [10] [] t152501 = true := by
  dsimp only [t152501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184529_ok,t184530_ok,t184531_ok]
  decide +kernel
def t152500 : CertTree := (.dual 5 [(1,p 0x1525071e398a),(1,p 0x318c)] [])
theorem t152500_ok : checkTreeNode 11 72 12 [1,2,11,8,7,0,6,0,5,4] [10] [] t152500 = true := by
  decide +kernel
def t152499 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t152499_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,6,0,5,4] [11,10] [] t152499 = true := by
  decide +kernel
def t152498 : CertTree := (.branch false t184527 [(2,t184528)])
theorem t152498_ok : checkTreeNode 11 72 12 [1,2,0,7,11,10,6,8,5,4] [] [] t152498 = true := by
  dsimp only [t152498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184527_ok,t184528_ok]
  decide +kernel
def t152497 : CertTree := (.conflictDup 1 3 7 9)
theorem t152497_ok : checkTreeNode 11 72 12 [1,2,11,7,0,10,6,8,5,4] [] [] t152497 = true := by
  decide +kernel
def t152496 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t152496_ok : checkTreeNode 11 72 12 [1,2,0,7,0,10,6,8,5,4] [11] [] t152496 = true := by
  decide +kernel
def t152495 : CertTree := (.conflictDup 4 6 7 10)
theorem t152495_ok : checkTreeNode 11 72 12 [1,2,0,7,11,8,6,10,5,4] [] [] t152495 = true := by
  decide +kernel
def t152494 : CertTree := (.conflictDup 0 4 6 9)
theorem t152494_ok : checkTreeNode 11 72 12 [1,2,11,7,0,8,6,10,5,4] [] [] t152494 = true := by
  decide +kernel
def t152493 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t152493_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,6,10,5,4] [11] [] t152493 = true := by
  decide +kernel
def t152492 : CertTree := (.conflictDup 3 5 6 8)
theorem t152492_ok : checkTreeNode 11 72 12 [1,2,0,7,10,8,6,11,5,4] [] [] t152492 = true := by
  decide +kernel
def t152491 : CertTree := (.conflictDup 0 3 5 7)
theorem t152491_ok : checkTreeNode 11 72 12 [1,2,11,7,10,8,6,0,5,4] [] [] t152491 = true := by
  decide +kernel
def t152490 : CertTree := (.branch false t184524 [(2,t184525),(7,t184526)])
theorem t152490_ok : checkTreeNode 11 72 12 [1,2,0,7,10,8,6,0,5,4] [11] [] t152490 = true := by
  dsimp only [t152490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184524_ok,t184525_ok,t184526_ok]
  decide +kernel
def t152489 : CertTree := (.conflictDup 0 4 7 10)
theorem t152489_ok : checkTreeNode 11 72 12 [1,2,10,7,0,8,6,11,5,4] [] [] t152489 = true := by
  decide +kernel
def t152488 : CertTree := (.conflictDup 1 4 4 6)
theorem t152488_ok : checkTreeNode 11 72 12 [1,2,10,7,11,8,6,0,5,4] [] [] t152488 = true := by
  decide +kernel
def t152487 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t152487_ok : checkTreeNode 11 72 12 [1,2,10,7,0,8,6,0,5,4] [11] [] t152487 = true := by
  decide +kernel
def t152486 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t152486_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,6,11,5,4] [10] [] t152486 = true := by
  decide +kernel
def t152485 : CertTree := (.branch false t184521 [(2,t184522),(7,t184523)])
theorem t152485_ok : checkTreeNode 11 72 12 [1,2,0,7,11,8,6,0,5,4] [10] [] t152485 = true := by
  dsimp only [t152485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184521_ok,t184522_ok,t184523_ok]
  decide +kernel
def t152484 : CertTree := (.conflictDup 0 3 5 7)
theorem t152484_ok : checkTreeNode 11 72 12 [1,2,11,7,0,8,6,0,5,4] [10] [] t152484 = true := by
  decide +kernel
def t152483 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t152483_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,6,0,5,4] [11,10] [] t152483 = true := by
  decide +kernel
def t152482 : CertTree := (.conflictDup 5 7 7 9)
theorem t152482_ok : checkTreeNode 11 72 12 [1,2,0,7,8,10,6,11,5,4] [] [] t152482 = true := by
  decide +kernel
def t152481 : CertTree := (.conflictDup 2 4 4 6)
theorem t152481_ok : checkTreeNode 11 72 12 [1,2,11,7,8,10,6,0,5,4] [] [] t152481 = true := by
  decide +kernel
def t152480 : CertTree := (.branch false t184518 [(2,t184519),(7,t184520)])
theorem t152480_ok : checkTreeNode 11 72 12 [1,2,0,7,8,10,6,0,5,4] [11] [] t152480 = true := by
  dsimp only [t152480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184518_ok,t184519_ok,t184520_ok]
  decide +kernel
def t152479 : CertTree := (.conflictDup 0 4 7 10)
theorem t152479_ok : checkTreeNode 11 72 12 [1,2,10,7,8,0,6,11,5,4] [] [] t152479 = true := by
  decide +kernel
def t152478 : CertTree := (.conflictDup 2 4 5 7)
theorem t152478_ok : checkTreeNode 11 72 12 [1,2,10,7,8,11,6,0,5,4] [] [] t152478 = true := by
  decide +kernel
def t152477 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t152477_ok : checkTreeNode 11 72 12 [1,2,10,7,8,0,6,0,5,4] [11] [] t152477 = true := by
  decide +kernel
def t152476 : CertTree := (.branch false t184515 [(2,t184516),(5,t184517)])
theorem t152476_ok : checkTreeNode 11 72 12 [1,2,0,7,8,0,6,11,5,4] [10] [] t152476 = true := by
  dsimp only [t152476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184515_ok,t184516_ok,t184517_ok]
  decide +kernel
def t152475 : CertTree := (.branch false t184512 [(2,t184513),(7,t184514)])
theorem t152475_ok : checkTreeNode 11 72 12 [1,2,0,7,8,11,6,0,5,4] [10] [] t152475 = true := by
  dsimp only [t152475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184512_ok,t184513_ok,t184514_ok]
  decide +kernel
def t152474 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t152474_ok : checkTreeNode 11 72 12 [1,2,11,7,8,0,6,0,5,4] [10] [] t152474 = true := by
  decide +kernel
def t152473 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t152473_ok : checkTreeNode 11 72 12 [1,2,0,7,8,0,6,0,5,4] [11,10] [] t152473 = true := by
  decide +kernel
def t114449 : CertTree := (.conflictDup 4 6 6 9)
theorem t114449_ok : checkTreeNode 11 72 11 [1,2,0,0,8,10,7,6,5,4] [] [] t114449 = true := by
  decide +kernel
def t114448 : CertTree := (.conflictDup 3 5 6 9)
theorem t114448_ok : checkTreeNode 11 72 11 [1,2,0,10,8,0,7,6,5,4] [] [] t114448 = true := by
  decide +kernel
def t114447 : CertTree := (.conflictDup 0 3 6 8)
theorem t114447_ok : checkTreeNode 11 72 11 [1,2,10,0,8,0,7,6,5,4] [] [] t114447 = true := by
  decide +kernel
def t114446 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114446_ok : checkTreeNode 11 72 11 [1,2,0,0,8,0,7,6,5,4] [10] [] t114446 = true := by
  decide +kernel
def t114445 : CertTree := (.advance 7 9 t152547)
theorem t114445_ok : checkTreeNode 11 72 11 [1,2,0,8,0,10,7,6,5,4] [] [] t114445 = true := by
  dsimp only [t114445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152547_ok]
  decide +kernel
def t114444 : CertTree := (.conflictDup 3 5 6 9)
theorem t114444_ok : checkTreeNode 11 72 11 [1,2,0,8,10,0,7,6,5,4] [] [] t114444 = true := by
  decide +kernel
def t114443 : CertTree := (.conflictDup 2 4 6 9)
theorem t114443_ok : checkTreeNode 11 72 11 [1,2,10,8,0,0,7,6,5,4] [] [] t114443 = true := by
  decide +kernel
def t114442 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114442_ok : checkTreeNode 11 72 11 [1,2,0,8,0,0,7,6,5,4] [10] [] t114442 = true := by
  decide +kernel
def t114441 : CertTree := (.advance 7 9 t152546)
theorem t114441_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,10,6,5,4] [] [] t114441 = true := by
  dsimp only [t114441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152546_ok]
  decide +kernel
def t114440 : CertTree := (.advance 7 9 t152545)
theorem t114440_ok : checkTreeNode 11 72 11 [1,2,0,8,10,7,0,6,5,4] [] [] t114440 = true := by
  dsimp only [t114440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152545_ok]
  decide +kernel
def t114439 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t114439_ok : checkTreeNode 11 72 11 [1,2,10,8,0,7,0,6,5,4] [] [] t114439 = true := by
  decide +kernel
def t114438 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t114438_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,0,6,5,4] [10] [] t114438 = true := by
  decide +kernel
def t114437 : CertTree := (.advance 7 9 t152544)
theorem t114437_ok : checkTreeNode 11 72 11 [1,2,0,0,7,10,8,6,5,4] [] [] t114437 = true := by
  dsimp only [t114437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152544_ok]
  decide +kernel
def t114436 : CertTree := (.advance 7 9 t152543)
theorem t114436_ok : checkTreeNode 11 72 11 [1,2,0,10,7,0,8,6,5,4] [] [] t114436 = true := by
  dsimp only [t114436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152543_ok]
  decide +kernel
def t114435 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t114435_ok : checkTreeNode 11 72 11 [1,2,10,0,7,0,8,6,5,4] [] [] t114435 = true := by
  decide +kernel
def t114434 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114434_ok : checkTreeNode 11 72 11 [1,2,0,0,7,0,8,6,5,4] [10] [] t114434 = true := by
  decide +kernel
def t114433 : CertTree := (.advance 7 9 t152542)
theorem t114433_ok : checkTreeNode 11 72 11 [1,2,0,7,0,10,8,6,5,4] [] [] t114433 = true := by
  dsimp only [t114433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152542_ok]
  decide +kernel
def t114432 : CertTree := (.advance 7 9 t152541)
theorem t114432_ok : checkTreeNode 11 72 11 [1,2,0,7,10,0,8,6,5,4] [] [] t114432 = true := by
  dsimp only [t114432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152541_ok]
  decide +kernel
def t114431 : CertTree := (.conflictDup 1 4 6 9)
theorem t114431_ok : checkTreeNode 11 72 11 [1,2,10,7,0,0,8,6,5,4] [] [] t114431 = true := by
  decide +kernel
def t114430 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114430_ok : checkTreeNode 11 72 11 [1,2,0,7,0,0,8,6,5,4] [10] [] t114430 = true := by
  decide +kernel
def t114429 : CertTree := (.advance 7 9 t152540)
theorem t114429_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,10,6,5,4] [] [] t114429 = true := by
  dsimp only [t114429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152540_ok]
  decide +kernel
def t114428 : CertTree := (.advance 7 9 t152539)
theorem t114428_ok : checkTreeNode 11 72 11 [1,2,0,7,10,8,0,6,5,4] [] [] t114428 = true := by
  dsimp only [t114428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152539_ok]
  decide +kernel
def t114427 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t114427_ok : checkTreeNode 11 72 11 [1,2,10,7,0,8,0,6,5,4] [] [] t114427 = true := by
  decide +kernel
def t114426 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t114426_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,0,6,5,4] [10] [] t114426 = true := by
  decide +kernel
def t114425 : CertTree := (.conflictDup 4 6 6 9)
theorem t114425_ok : checkTreeNode 11 72 11 [1,2,0,0,10,8,6,7,5,4] [] [] t114425 = true := by
  decide +kernel
def t114424 : CertTree := (.branch false t152536 [(2,t152537),(4,t152538)])
theorem t114424_ok : checkTreeNode 11 72 11 [1,2,0,10,0,8,6,7,5,4] [] [] t114424 = true := by
  dsimp only [t114424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152536_ok,t152537_ok,t152538_ok]
  decide +kernel
def t114423 : CertTree := (.conflictDup 1 3 7 9)
theorem t114423_ok : checkTreeNode 11 72 11 [1,2,10,0,0,8,6,7,5,4] [] [] t114423 = true := by
  decide +kernel
def t114422 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t114422_ok : checkTreeNode 11 72 11 [1,2,0,0,0,8,6,7,5,4] [10] [] t114422 = true := by
  decide +kernel
def t114421 : CertTree := (.conflictDup 5 7 7 10)
theorem t114421_ok : checkTreeNode 11 72 11 [1,2,0,0,8,10,6,7,5,4] [] [] t114421 = true := by
  decide +kernel
def t114420 : CertTree := (.conflictDup 3 5 6 9)
theorem t114420_ok : checkTreeNode 11 72 11 [1,2,0,10,8,0,6,7,5,4] [] [] t114420 = true := by
  decide +kernel
def t114419 : CertTree := (.conflictDup 1 3 7 9)
theorem t114419_ok : checkTreeNode 11 72 11 [1,2,10,0,8,0,6,7,5,4] [] [] t114419 = true := by
  decide +kernel
def t114418 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114418_ok : checkTreeNode 11 72 11 [1,2,0,0,8,0,6,7,5,4] [10] [] t114418 = true := by
  decide +kernel
def t114417 : CertTree := (.conflictDup 5 7 7 10)
theorem t114417_ok : checkTreeNode 11 72 11 [1,2,0,8,0,10,6,7,5,4] [] [] t114417 = true := by
  decide +kernel
def t114416 : CertTree := (.conflictDup 3 5 6 9)
theorem t114416_ok : checkTreeNode 11 72 11 [1,2,0,8,10,0,6,7,5,4] [] [] t114416 = true := by
  decide +kernel
def t114415 : CertTree := (.conflictDup 1 3 7 9)
theorem t114415_ok : checkTreeNode 11 72 11 [1,2,10,8,0,0,6,7,5,4] [] [] t114415 = true := by
  decide +kernel
def t114414 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114414_ok : checkTreeNode 11 72 11 [1,2,0,8,0,0,6,7,5,4] [10] [] t114414 = true := by
  decide +kernel
def t114413 : CertTree := (.conflictDup 4 6 7 9)
theorem t114413_ok : checkTreeNode 11 72 11 [1,2,0,0,8,7,6,10,5,4] [] [] t114413 = true := by
  decide +kernel
def t114412 : CertTree := (.branch false t152533 [(2,t152534),(7,t152535)])
theorem t114412_ok : checkTreeNode 11 72 11 [1,2,0,10,8,7,6,0,5,4] [] [] t114412 = true := by
  dsimp only [t114412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152533_ok,t152534_ok,t152535_ok]
  decide +kernel
def t114411 : CertTree := (.conflictDup 0 3 5 7)
theorem t114411_ok : checkTreeNode 11 72 11 [1,2,10,0,8,7,6,0,5,4] [] [] t114411 = true := by
  decide +kernel
def t114410 : CertTree := (.branch false t152529 [(2,t152530),(3,t152531),(7,t152532)])
theorem t114410_ok : checkTreeNode 11 72 11 [1,2,0,0,8,7,6,0,5,4] [10] [] t114410 = true := by
  dsimp only [t114410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152529_ok,t152530_ok,t152531_ok,t152532_ok]
  decide +kernel
def t114409 : CertTree := (.branch false t152526 [(2,t152527),(4,t152528)])
theorem t114409_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,6,10,5,4] [] [] t114409 = true := by
  dsimp only [t114409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152526_ok,t152527_ok,t152528_ok]
  decide +kernel
def t114408 : CertTree := (.branch false t152523 [(2,t152524),(7,t152525)])
theorem t114408_ok : checkTreeNode 11 72 11 [1,2,0,8,10,7,6,0,5,4] [] [] t114408 = true := by
  dsimp only [t114408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152523_ok,t152524_ok,t152525_ok]
  decide +kernel
def t114407 : CertTree := (.conflictDup 0 3 5 7)
theorem t114407_ok : checkTreeNode 11 72 11 [1,2,10,8,0,7,6,0,5,4] [] [] t114407 = true := by
  decide +kernel
def t114406 : CertTree := (.branch false t152519 [(2,t152520),(4,t152521),(7,t152522)])
theorem t114406_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,6,0,5,4] [10] [] t114406 = true := by
  dsimp only [t114406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152519_ok,t152520_ok,t152521_ok,t152522_ok]
  decide +kernel
def t114405 : CertTree := (.conflictDup 4 6 7 10)
theorem t114405_ok : checkTreeNode 11 72 11 [1,2,0,0,7,10,6,8,5,4] [] [] t114405 = true := by
  decide +kernel
def t114404 : CertTree := (.conflictDup 3 5 7 10)
theorem t114404_ok : checkTreeNode 11 72 11 [1,2,0,10,7,0,6,8,5,4] [] [] t114404 = true := by
  decide +kernel
def t114403 : CertTree := (.conflictDup 0 3 7 9)
theorem t114403_ok : checkTreeNode 11 72 11 [1,2,10,0,7,0,6,8,5,4] [] [] t114403 = true := by
  decide +kernel
def t114402 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t114402_ok : checkTreeNode 11 72 11 [1,2,0,0,7,0,6,8,5,4] [10] [] t114402 = true := by
  decide +kernel
def t114401 : CertTree := (.conflictDup 4 6 7 9)
theorem t114401_ok : checkTreeNode 11 72 11 [1,2,0,0,7,8,6,10,5,4] [] [] t114401 = true := by
  decide +kernel
def t114400 : CertTree := (.branch false t152516 [(2,t152517),(7,t152518)])
theorem t114400_ok : checkTreeNode 11 72 11 [1,2,0,10,7,8,6,0,5,4] [] [] t114400 = true := by
  dsimp only [t114400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152516_ok,t152517_ok,t152518_ok]
  decide +kernel
def t114399 : CertTree := (.branch false t152513 [(3,t152514),(7,t152515)])
theorem t114399_ok : checkTreeNode 11 72 11 [1,2,10,0,7,8,6,0,5,4] [] [] t114399 = true := by
  dsimp only [t114399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152513_ok,t152514_ok,t152515_ok]
  decide +kernel
def t114398 : CertTree := (.branch false t152509 [(2,t152510),(3,t152511),(7,t152512)])
theorem t114398_ok : checkTreeNode 11 72 11 [1,2,0,0,7,8,6,0,5,4] [10] [] t114398 = true := by
  dsimp only [t114398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152509_ok,t152510_ok,t152511_ok,t152512_ok]
  decide +kernel
def t114397 : CertTree := (.conflictDup 3 5 7 9)
theorem t114397_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,6,10,5,4] [] [] t114397 = true := by
  decide +kernel
def t114396 : CertTree := (.branch false t152506 [(2,t152507),(7,t152508)])
theorem t114396_ok : checkTreeNode 11 72 11 [1,2,0,8,7,10,6,0,5,4] [] [] t114396 = true := by
  dsimp only [t114396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152506_ok,t152507_ok,t152508_ok]
  decide +kernel
def t114395 : CertTree := (.branch false t152503 [(5,t152504),(7,t152505)])
theorem t114395_ok : checkTreeNode 11 72 11 [1,2,10,8,7,0,6,0,5,4] [] [] t114395 = true := by
  dsimp only [t114395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152503_ok,t152504_ok,t152505_ok]
  decide +kernel
def t114394 : CertTree := (.branch false t152499 [(2,t152500),(5,t152501),(7,t152502)])
theorem t114394_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,6,0,5,4] [10] [] t114394 = true := by
  dsimp only [t114394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152499_ok,t152500_ok,t152501_ok,t152502_ok]
  decide +kernel
def t114393 : CertTree := (.branch false t152496 [(2,t152497),(4,t152498)])
theorem t114393_ok : checkTreeNode 11 72 11 [1,2,0,7,0,10,6,8,5,4] [] [] t114393 = true := by
  dsimp only [t114393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152496_ok,t152497_ok,t152498_ok]
  decide +kernel
def t114392 : CertTree := (.conflictDup 3 5 7 10)
theorem t114392_ok : checkTreeNode 11 72 11 [1,2,0,7,10,0,6,8,5,4] [] [] t114392 = true := by
  decide +kernel
def t114391 : CertTree := (.conflictDup 2 4 7 10)
theorem t114391_ok : checkTreeNode 11 72 11 [1,2,10,7,0,0,6,8,5,4] [] [] t114391 = true := by
  decide +kernel
def t114390 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t114390_ok : checkTreeNode 11 72 11 [1,2,0,7,0,0,6,8,5,4] [10] [] t114390 = true := by
  decide +kernel
def t114389 : CertTree := (.branch false t152493 [(2,t152494),(4,t152495)])
theorem t114389_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,6,10,5,4] [] [] t114389 = true := by
  dsimp only [t114389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152493_ok,t152494_ok,t152495_ok]
  decide +kernel
def t114388 : CertTree := (.branch false t152490 [(2,t152491),(7,t152492)])
theorem t114388_ok : checkTreeNode 11 72 11 [1,2,0,7,10,8,6,0,5,4] [] [] t114388 = true := by
  dsimp only [t114388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152490_ok,t152491_ok,t152492_ok]
  decide +kernel
def t114387 : CertTree := (.branch false t152487 [(4,t152488),(7,t152489)])
theorem t114387_ok : checkTreeNode 11 72 11 [1,2,10,7,0,8,6,0,5,4] [] [] t114387 = true := by
  dsimp only [t114387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152487_ok,t152488_ok,t152489_ok]
  decide +kernel
def t114386 : CertTree := (.branch false t152483 [(2,t152484),(4,t152485),(7,t152486)])
theorem t114386_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,6,0,5,4] [10] [] t114386 = true := by
  dsimp only [t114386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152483_ok,t152484_ok,t152485_ok,t152486_ok]
  decide +kernel
def t114385 : CertTree := (.conflictDup 3 5 7 9)
theorem t114385_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,6,10,5,4] [] [] t114385 = true := by
  decide +kernel
def t114384 : CertTree := (.branch false t152480 [(2,t152481),(7,t152482)])
theorem t114384_ok : checkTreeNode 11 72 11 [1,2,0,7,8,10,6,0,5,4] [] [] t114384 = true := by
  dsimp only [t114384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152480_ok,t152481_ok,t152482_ok]
  decide +kernel
def t114383 : CertTree := (.branch false t152477 [(5,t152478),(7,t152479)])
theorem t114383_ok : checkTreeNode 11 72 11 [1,2,10,7,8,0,6,0,5,4] [] [] t114383 = true := by
  dsimp only [t114383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152477_ok,t152478_ok,t152479_ok]
  decide +kernel
def t114382 : CertTree := (.branch false t152473 [(2,t152474),(5,t152475),(7,t152476)])
theorem t114382_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,6,0,5,4] [10] [] t114382 = true := by
  dsimp only [t114382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152473_ok,t152474_ok,t152475_ok,t152476_ok]
  decide +kernel
def t75553 : CertTree := (.branch false t114446 [(2,t114447),(3,t114448),(5,t114449)])
theorem t75553_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,7,6,5,4] [] [] t75553 = true := by
  dsimp only [t75553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114446_ok,t114447_ok,t114448_ok,t114449_ok]
  decide +kernel
def t75552 : CertTree := (.branch false t114442 [(2,t114443),(4,t114444),(5,t114445)])
theorem t75552_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,7,6,5,4] [] [] t75552 = true := by
  dsimp only [t75552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114442_ok,t114443_ok,t114444_ok,t114445_ok]
  decide +kernel
def t75551 : CertTree := (.branch false t114438 [(2,t114439),(4,t114440),(6,t114441)])
theorem t75551_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,0,6,5,4] [] [] t75551 = true := by
  dsimp only [t75551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114438_ok,t114439_ok,t114440_ok,t114441_ok]
  decide +kernel
def t75550 : CertTree := (.branch false t114434 [(2,t114435),(3,t114436),(5,t114437)])
theorem t75550_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,8,6,5,4] [] [] t75550 = true := by
  dsimp only [t75550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114434_ok,t114435_ok,t114436_ok,t114437_ok]
  decide +kernel
def t75549 : CertTree := (.branch false t114430 [(2,t114431),(4,t114432),(5,t114433)])
theorem t75549_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,8,6,5,4] [] [] t75549 = true := by
  dsimp only [t75549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114430_ok,t114431_ok,t114432_ok,t114433_ok]
  decide +kernel
def t75548 : CertTree := (.branch false t114426 [(2,t114427),(4,t114428),(6,t114429)])
theorem t75548_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,0,6,5,4] [] [] t75548 = true := by
  dsimp only [t75548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114426_ok,t114427_ok,t114428_ok,t114429_ok]
  decide +kernel
def t75547 : CertTree := (.branch false t114422 [(2,t114423),(3,t114424),(4,t114425)])
theorem t75547_ok : checkTreeNode 11 72 10 [1,2,0,0,0,8,6,7,5,4] [] [] t75547 = true := by
  dsimp only [t75547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114422_ok,t114423_ok,t114424_ok,t114425_ok]
  decide +kernel
def t75546 : CertTree := (.branch false t114418 [(2,t114419),(3,t114420),(5,t114421)])
theorem t75546_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,6,7,5,4] [] [] t75546 = true := by
  dsimp only [t75546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114418_ok,t114419_ok,t114420_ok,t114421_ok]
  decide +kernel
def t75545 : CertTree := (.branch false t114414 [(2,t114415),(4,t114416),(5,t114417)])
theorem t75545_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,6,7,5,4] [] [] t75545 = true := by
  dsimp only [t75545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114414_ok,t114415_ok,t114416_ok,t114417_ok]
  decide +kernel
def t75544 : CertTree := (.branch false t114410 [(2,t114411),(3,t114412),(7,t114413)])
theorem t75544_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,6,0,5,4] [] [] t75544 = true := by
  dsimp only [t75544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114410_ok,t114411_ok,t114412_ok,t114413_ok]
  decide +kernel
def t75543 : CertTree := (.branch false t114406 [(2,t114407),(4,t114408),(7,t114409)])
theorem t75543_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,6,0,5,4] [] [] t75543 = true := by
  dsimp only [t75543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114406_ok,t114407_ok,t114408_ok,t114409_ok]
  decide +kernel
def t75542 : CertTree := (.branch false t114402 [(2,t114403),(3,t114404),(5,t114405)])
theorem t75542_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,6,8,5,4] [] [] t75542 = true := by
  dsimp only [t75542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114402_ok,t114403_ok,t114404_ok,t114405_ok]
  decide +kernel
def t75541 : CertTree := (.branch false t114398 [(2,t114399),(3,t114400),(7,t114401)])
theorem t75541_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,6,0,5,4] [] [] t75541 = true := by
  dsimp only [t75541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114398_ok,t114399_ok,t114400_ok,t114401_ok]
  decide +kernel
def t75540 : CertTree := (.branch false t114394 [(2,t114395),(5,t114396),(7,t114397)])
theorem t75540_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,6,0,5,4] [] [] t75540 = true := by
  dsimp only [t75540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114394_ok,t114395_ok,t114396_ok,t114397_ok]
  decide +kernel
def t75539 : CertTree := (.branch false t114390 [(2,t114391),(4,t114392),(5,t114393)])
theorem t75539_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,6,8,5,4] [] [] t75539 = true := by
  dsimp only [t75539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114390_ok,t114391_ok,t114392_ok,t114393_ok]
  decide +kernel
def t75538 : CertTree := (.branch false t114386 [(2,t114387),(4,t114388),(7,t114389)])
theorem t75538_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,6,0,5,4] [] [] t75538 = true := by
  dsimp only [t75538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114386_ok,t114387_ok,t114388_ok,t114389_ok]
  decide +kernel
def t75537 : CertTree := (.branch false t114382 [(2,t114383),(5,t114384),(7,t114385)])
theorem t75537_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,6,0,5,4] [] [] t75537 = true := by
  dsimp only [t75537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114382_ok,t114383_ok,t114384_ok,t114385_ok]
  decide +kernel
def t42599 : CertTree := (.conflictDup 5 7 7 10)
theorem t42599_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,7,6,5,4] [] [] t42599 = true := by
  decide +kernel
def t42598 : CertTree := (.advance 8 10 t75553)
theorem t42598_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,7,6,5,4] [] [] t42598 = true := by
  dsimp only [t42598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75553_ok]
  decide +kernel
def t42597 : CertTree := (.advance 8 10 t75552)
theorem t42597_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,7,6,5,4] [] [] t42597 = true := by
  dsimp only [t42597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75552_ok]
  decide +kernel
def t42596 : CertTree := (.conflictDup 0 3 7 9)
theorem t42596_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,7,6,5,4] [] [] t42596 = true := by
  decide +kernel
def t42595 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t42595_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,7,6,5,4] [8] [] t42595 = true := by
  decide +kernel
def t42594 : CertTree := (.conflictDup 5 7 7 10)
theorem t42594_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,8,6,5,4] [] [] t42594 = true := by
  decide +kernel
def t42593 : CertTree := (.conflictDup 4 6 7 10)
theorem t42593_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,0,6,5,4] [] [] t42593 = true := by
  decide +kernel
def t42592 : CertTree := (.advance 8 10 t75551)
theorem t42592_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,0,6,5,4] [] [] t42592 = true := by
  dsimp only [t42592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75551_ok]
  decide +kernel
def t42591 : CertTree := (.conflictDup 0 3 7 9)
theorem t42591_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,0,6,5,4] [] [] t42591 = true := by
  decide +kernel
def t42590 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t42590_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,0,6,5,4] [8] [] t42590 = true := by
  decide +kernel
def t42589 : CertTree := (.advance 8 10 t75550)
theorem t42589_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,8,6,5,4] [] [] t42589 = true := by
  dsimp only [t42589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75550_ok]
  decide +kernel
def t42588 : CertTree := (.conflictDup 4 6 7 10)
theorem t42588_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,0,6,5,4] [] [] t42588 = true := by
  decide +kernel
def t42587 : CertTree := (.conflictDup 3 5 7 10)
theorem t42587_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,0,6,5,4] [] [] t42587 = true := by
  decide +kernel
def t42586 : CertTree := (.conflictDup 0 3 7 9)
theorem t42586_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,0,6,5,4] [] [] t42586 = true := by
  decide +kernel
def t42585 : CertTree := (.dual 4 [(1,p 0x1334631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t42585_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,0,6,5,4] [8] [] t42585 = true := by
  decide +kernel
def t42584 : CertTree := (.advance 8 10 t75549)
theorem t42584_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,8,6,5,4] [] [] t42584 = true := by
  dsimp only [t42584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75549_ok]
  decide +kernel
def t42583 : CertTree := (.advance 8 10 t75548)
theorem t42583_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,0,6,5,4] [] [] t42583 = true := by
  dsimp only [t42583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75548_ok]
  decide +kernel
def t42582 : CertTree := (.conflictDup 3 5 7 10)
theorem t42582_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,0,6,5,4] [] [] t42582 = true := by
  decide +kernel
def t42581 : CertTree := (.conflictDup 2 4 7 10)
theorem t42581_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,0,6,5,4] [] [] t42581 = true := by
  decide +kernel
def t42580 : CertTree := (.dual 10000 [(455,p 0x2a99a314824418820c2),(227,p 0x2689a314824418820c2),(454,p 0x2689a314824418818c2),(1591,p 0x1134d14a40e18c4),(228,p 0x3cd18a50e18c4),(227,p 0x1a294a)] [])
theorem t42580_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,0,6,5,4] [8] [] t42580 = true := by
  decide +kernel
def t42579 : CertTree := (.advance 8 10 t75547)
theorem t42579_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,6,7,5,4] [] [] t42579 = true := by
  dsimp only [t42579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75547_ok]
  decide +kernel
def t42578 : CertTree := (.advance 8 10 t75546)
theorem t42578_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,6,7,5,4] [] [] t42578 = true := by
  dsimp only [t42578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75546_ok]
  decide +kernel
def t42577 : CertTree := (.advance 8 10 t75545)
theorem t42577_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,6,7,5,4] [] [] t42577 = true := by
  dsimp only [t42577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75545_ok]
  decide +kernel
def t42576 : CertTree := (.dual 8 [(1,p 0x79a58a41842082102),(1,p 0x1e6922106),(2,p 0x1a294a)] [])
theorem t42576_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,6,7,5,4] [] [] t42576 = true := by
  decide +kernel
def t42575 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t42575_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,6,7,5,4] [8] [] t42575 = true := by
  decide +kernel
def t42574 : CertTree := (.conflictDup 5 7 7 9)
theorem t42574_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,6,8,5,4] [] [] t42574 = true := by
  decide +kernel
def t42573 : CertTree := (.advance 8 10 t75544)
theorem t42573_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,6,0,5,4] [] [] t42573 = true := by
  dsimp only [t42573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75544_ok]
  decide +kernel
def t42572 : CertTree := (.advance 8 10 t75543)
theorem t42572_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,6,0,5,4] [] [] t42572 = true := by
  dsimp only [t42572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75543_ok]
  decide +kernel
def t42571 : CertTree := (.dual 4 [(1,p 0x1321071a2108),(1,p 0x2108162108),(1,p 0x162108),(1,p 0x2108)] [])
theorem t42571_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,6,0,5,4] [] [] t42571 = true := by
  decide +kernel
def t42570 : CertTree := (.dual 10002 [(667,p 0x54a41c4a0c3cd24418820c2),(2000,p 0x42103491c318818c2),(2666,p 0x2108162108)] [])
theorem t42570_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,6,0,5,4] [8] [] t42570 = true := by
  decide +kernel
def t42569 : CertTree := (.advance 8 10 t75542)
theorem t42569_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,8,5,4] [] [] t42569 = true := by
  dsimp only [t42569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75542_ok]
  decide +kernel
def t42568 : CertTree := (.advance 8 10 t75541)
theorem t42568_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,6,0,5,4] [] [] t42568 = true := by
  dsimp only [t42568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75541_ok]
  decide +kernel
def t42567 : CertTree := (.advance 8 10 t75540)
theorem t42567_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,6,0,5,4] [] [] t42567 = true := by
  dsimp only [t42567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75540_ok]
  decide +kernel
def t42566 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t42566_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,6,0,5,4] [] [] t42566 = true := by
  decide +kernel
def t42565 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d2c418820c2),(1,p 0x4c841c78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t42565_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,0,5,4] [8] [] t42565 = true := by
  decide +kernel
def t42564 : CertTree := (.advance 8 10 t75539)
theorem t42564_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,8,5,4] [] [] t42564 = true := by
  dsimp only [t42564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75539_ok]
  decide +kernel
def t42563 : CertTree := (.advance 8 10 t75538)
theorem t42563_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,6,0,5,4] [] [] t42563 = true := by
  dsimp only [t42563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75538_ok]
  decide +kernel
def t42562 : CertTree := (.advance 8 10 t75537)
theorem t42562_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,6,0,5,4] [] [] t42562 = true := by
  dsimp only [t42562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75537_ok]
  decide +kernel
def t42561 : CertTree := (.dual 5 [(1,p 0x54941c7962948),(3,p 0x1a294a)] [])
theorem t42561_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,6,0,5,4] [] [] t42561 = true := by
  decide +kernel
def t42560 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t42560_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,0,5,4] [8] [] t42560 = true := by
  decide +kernel
def t20249 : CertTree := (.branch false t42595 [(2,t42596),(3,t42597),(4,t42598),(5,t42599)])
theorem t20249_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,7,6,5,4] [] [] t20249 = true := by
  dsimp only [t20249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42595_ok,t42596_ok,t42597_ok,t42598_ok,t42599_ok]
  decide +kernel
def t20248 : CertTree := (.branch false t42590 [(2,t42591),(3,t42592),(4,t42593),(6,t42594)])
theorem t20248_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,0,6,5,4] [] [] t20248 = true := by
  dsimp only [t20248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42590_ok,t42591_ok,t42592_ok,t42593_ok,t42594_ok]
  decide +kernel
def t20247 : CertTree := (.branch false t42585 [(2,t42586),(3,t42587),(5,t42588),(6,t42589)])
theorem t20247_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,0,6,5,4] [] [] t20247 = true := by
  dsimp only [t20247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42585_ok,t42586_ok,t42587_ok,t42588_ok,t42589_ok]
  decide +kernel
def t20246 : CertTree := (.branch false t42580 [(2,t42581),(4,t42582),(5,t42583),(6,t42584)])
theorem t20246_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,0,6,5,4] [] [] t20246 = true := by
  dsimp only [t20246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42580_ok,t42581_ok,t42582_ok,t42583_ok,t42584_ok]
  decide +kernel
def t20245 : CertTree := (.conflictDup 1 3 8 10)
theorem t20245_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,0,6,5,4] [] [] t20245 = true := by
  decide +kernel
def t20244 : CertTree := (.dual 10000 [(455,p 0x55334d24418820c2),(227,p 0x4d134d24418820c2),(454,p 0x4d134d24418818c2),(1591,p 0x2269a58e18c4),(228,p 0x1e69a48e18c4),(227,p 0x6962108)] [])
theorem t20244_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,0,6,5,4] [7] [] t20244 = true := by
  decide +kernel
def t20243 : CertTree := (.branch false t42575 [(2,t42576),(3,t42577),(4,t42578),(5,t42579)])
theorem t20243_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,7,5,4] [] [] t20243 = true := by
  dsimp only [t20243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42575_ok,t42576_ok,t42577_ok,t42578_ok,t42579_ok]
  decide +kernel
def t20242 : CertTree := (.branch false t42570 [(2,t42571),(3,t42572),(4,t42573),(7,t42574)])
theorem t20242_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,6,0,5,4] [] [] t20242 = true := by
  dsimp only [t20242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42570_ok,t42571_ok,t42572_ok,t42573_ok,t42574_ok]
  decide +kernel
def t20241 : CertTree := (.branch false t42565 [(2,t42566),(3,t42567),(5,t42568),(7,t42569)])
theorem t20241_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,6,0,5,4] [] [] t20241 = true := by
  dsimp only [t20241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42565_ok,t42566_ok,t42567_ok,t42568_ok,t42569_ok]
  decide +kernel
def t20240 : CertTree := (.branch false t42560 [(2,t42561),(4,t42562),(5,t42563),(7,t42564)])
theorem t20240_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,6,0,5,4] [] [] t20240 = true := by
  dsimp only [t20240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42560_ok,t42561_ok,t42562_ok,t42563_ok,t42564_ok]
  decide +kernel
def t20239 : CertTree := (.conflictDup 1 3 8 10)
theorem t20239_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,6,0,5,4] [] [] t20239 = true := by
  decide +kernel
def t20238 : CertTree := (.dual 10 [(1,p 0xa9483913cd2c418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x6962108)] [])
theorem t20238_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,0,5,4] [7] [] t20238 = true := by
  decide +kernel
def t7865 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t7865_ok : checkTreeNode 11 72 7 [1,3,6,2,0,0,0,0,5,0] [] [] t7865 = true := by
  decide +kernel
def t7864 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t7864_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,0,0,5,0] [6] [] t7864 = true := by
  decide +kernel
def t7212 : CertTree := (.branch false t20244 [(2,t20245),(3,t20246),(4,t20247),(5,t20248),(6,t20249)])
theorem t7212_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,6,5,4] [] [] t7212 = true := by
  dsimp only [t7212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20244_ok,t20245_ok,t20246_ok,t20247_ok,t20248_ok,t20249_ok]
  decide +kernel
def t7211 : CertTree := (.branch false t20238 [(2,t20239),(3,t20240),(4,t20241),(5,t20242),(7,t20243)])
theorem t7211_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,6,0,5,4] [] [] t7211 = true := by
  dsimp only [t7211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20238_ok,t20239_ok,t20240_ok,t20241_ok,t20242_ok,t20243_ok]
  decide +kernel
end Pure11L72
