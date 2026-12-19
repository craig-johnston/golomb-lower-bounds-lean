import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218614 : CertTree := (.conflictDup 1 4 7 9)
theorem t218614_ok : checkTreeNode 11 72 14 [3,2,13,1,7,11,9,12,4,6] [] [] t218614 = true := by
  decide +kernel
def t218613 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218613_ok : checkTreeNode 11 72 14 [3,2,0,1,7,11,9,12,4,6] [13] [] t218613 = true := by
  decide +kernel
def t218612 : CertTree := (.conflictDup 5 7 7 10)
theorem t218612_ok : checkTreeNode 11 72 14 [3,2,0,1,9,13,6,8,4,7] [] [] t218612 = true := by
  decide +kernel
def t218611 : CertTree := (.conflictDup 0 4 7 10)
theorem t218611_ok : checkTreeNode 11 72 14 [3,2,13,1,9,0,6,8,4,7] [] [] t218611 = true := by
  decide +kernel
def t218610 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218610_ok : checkTreeNode 11 72 14 [3,2,0,1,9,0,6,8,4,7] [13] [] t218610 = true := by
  decide +kernel
def t218609 : CertTree := (.conflictDup 5 7 7 10)
theorem t218609_ok : checkTreeNode 11 72 14 [3,2,0,1,9,6,13,8,4,7] [] [] t218609 = true := by
  decide +kernel
def t218608 : CertTree := (.conflictDup 0 4 7 10)
theorem t218608_ok : checkTreeNode 11 72 14 [3,2,13,1,9,6,0,8,4,7] [] [] t218608 = true := by
  decide +kernel
def t218607 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t218607_ok : checkTreeNode 11 72 14 [3,2,0,1,9,6,0,8,4,7] [13] [] t218607 = true := by
  decide +kernel
def t218606 : CertTree := (.conflictDup 5 7 7 10)
theorem t218606_ok : checkTreeNode 11 72 14 [3,2,0,1,9,6,13,7,4,8] [] [] t218606 = true := by
  decide +kernel
def t218605 : CertTree := (.conflictDup 0 4 7 10)
theorem t218605_ok : checkTreeNode 11 72 14 [3,2,13,1,9,6,0,7,4,8] [] [] t218605 = true := by
  decide +kernel
def t218604 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t218604_ok : checkTreeNode 11 72 14 [3,2,0,1,9,6,0,7,4,8] [13] [] t218604 = true := by
  decide +kernel
def t204549 : CertTree := (.conflictDup 3 6 7 10)
theorem t204549_ok : checkTreeNode 11 72 13 [3,2,0,1,8,12,7,11,4,6] [] [] t204549 = true := by
  decide +kernel
def t204548 : CertTree := (.conflictDup 2 5 7 10)
theorem t204548_ok : checkTreeNode 11 72 13 [3,2,12,1,8,0,7,11,4,6] [] [] t204548 = true := by
  decide +kernel
def t204547 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204547_ok : checkTreeNode 11 72 13 [3,2,0,1,8,0,7,11,4,6] [12] [] t204547 = true := by
  decide +kernel
def t204546 : CertTree := (.conflictDup 4 6 6 8)
theorem t204546_ok : checkTreeNode 11 72 13 [3,2,0,1,8,11,7,12,4,6] [] [] t204546 = true := by
  decide +kernel
def t204545 : CertTree := (.conflictDup 0 4 5 7)
theorem t204545_ok : checkTreeNode 11 72 13 [3,2,12,1,8,11,7,0,4,6] [] [] t204545 = true := by
  decide +kernel
def t204544 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204544_ok : checkTreeNode 11 72 13 [3,2,0,1,8,11,7,0,4,6] [12] [] t204544 = true := by
  decide +kernel
def t204543 : CertTree := (.conflictDup 3 6 7 9)
theorem t204543_ok : checkTreeNode 11 72 13 [3,2,0,1,8,7,11,12,4,6] [] [] t204543 = true := by
  decide +kernel
def t204542 : CertTree := (.conflictDup 0 4 5 7)
theorem t204542_ok : checkTreeNode 11 72 13 [3,2,12,1,8,7,11,0,4,6] [] [] t204542 = true := by
  decide +kernel
def t204541 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204541_ok : checkTreeNode 11 72 13 [3,2,0,1,8,7,11,0,4,6] [12] [] t204541 = true := by
  decide +kernel
def t204540 : CertTree := (.conflictDup 4 6 7 10)
theorem t204540_ok : checkTreeNode 11 72 13 [3,2,0,1,7,12,11,9,4,6] [] [] t204540 = true := by
  decide +kernel
def t204539 : CertTree := (.conflictDup 2 4 7 9)
theorem t204539_ok : checkTreeNode 11 72 13 [3,2,12,1,7,0,11,9,4,6] [] [] t204539 = true := by
  decide +kernel
def t204538 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204538_ok : checkTreeNode 11 72 13 [3,2,0,1,7,0,11,9,4,6] [12] [] t204538 = true := by
  decide +kernel
def t204537 : CertTree := (.conflictDup 5 7 7 10)
theorem t204537_ok : checkTreeNode 11 72 13 [3,2,0,1,7,12,9,11,4,6] [] [] t204537 = true := by
  decide +kernel
def t204536 : CertTree := (.conflictDup 1 4 7 9)
theorem t204536_ok : checkTreeNode 11 72 13 [3,2,12,1,7,0,9,11,4,6] [] [] t204536 = true := by
  decide +kernel
def t204535 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204535_ok : checkTreeNode 11 72 13 [3,2,0,1,7,0,9,11,4,6] [12] [] t204535 = true := by
  decide +kernel
def t204534 : CertTree := (.branch false t218613 [(2,t218614)])
theorem t204534_ok : checkTreeNode 11 72 13 [3,2,0,1,7,11,9,12,4,6] [] [] t204534 = true := by
  dsimp only [t204534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218613_ok,t218614_ok]
  decide +kernel
def t204533 : CertTree := (.conflictDup 2 5 5 7)
theorem t204533_ok : checkTreeNode 11 72 13 [3,2,12,1,7,11,9,0,4,6] [] [] t204533 = true := by
  decide +kernel
def t204532 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204532_ok : checkTreeNode 11 72 13 [3,2,0,1,7,11,9,0,4,6] [12] [] t204532 = true := by
  decide +kernel
def t204531 : CertTree := (.conflictDup 5 7 7 10)
theorem t204531_ok : checkTreeNode 11 72 13 [3,2,0,1,7,9,12,11,4,6] [] [] t204531 = true := by
  decide +kernel
def t204530 : CertTree := (.conflictDup 1 4 7 9)
theorem t204530_ok : checkTreeNode 11 72 13 [3,2,12,1,7,9,0,11,4,6] [] [] t204530 = true := by
  decide +kernel
def t204529 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t204529_ok : checkTreeNode 11 72 13 [3,2,0,1,7,9,0,11,4,6] [12] [] t204529 = true := by
  decide +kernel
def t204528 : CertTree := (.conflictDup 4 6 7 9)
theorem t204528_ok : checkTreeNode 11 72 13 [3,2,0,1,7,9,11,12,4,6] [] [] t204528 = true := by
  decide +kernel
def t204527 : CertTree := (.conflictDup 2 5 5 7)
theorem t204527_ok : checkTreeNode 11 72 13 [3,2,12,1,7,9,11,0,4,6] [] [] t204527 = true := by
  decide +kernel
def t204526 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204526_ok : checkTreeNode 11 72 13 [3,2,0,1,7,9,11,0,4,6] [12] [] t204526 = true := by
  decide +kernel
def t204525 : CertTree := (.branch false t218610 [(2,t218611),(5,t218612)])
theorem t204525_ok : checkTreeNode 11 72 13 [3,2,0,1,9,0,6,8,4,7] [] [] t204525 = true := by
  dsimp only [t204525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218610_ok,t218611_ok,t218612_ok]
  decide +kernel
def t204524 : CertTree := (.conflictDup 4 7 7 10)
theorem t204524_ok : checkTreeNode 11 72 13 [3,2,0,1,9,8,6,12,4,7] [] [] t204524 = true := by
  decide +kernel
def t204523 : CertTree := (.conflictDup 1 3 5 7)
theorem t204523_ok : checkTreeNode 11 72 13 [3,2,12,1,9,8,6,0,4,7] [] [] t204523 = true := by
  decide +kernel
def t204522 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204522_ok : checkTreeNode 11 72 13 [3,2,0,1,9,8,6,0,4,7] [12] [] t204522 = true := by
  decide +kernel
def t204521 : CertTree := (.conflictDup 3 6 7 10)
theorem t204521_ok : checkTreeNode 11 72 13 [3,2,0,1,8,12,6,10,4,7] [] [] t204521 = true := by
  decide +kernel
def t204520 : CertTree := (.conflictDup 2 5 7 10)
theorem t204520_ok : checkTreeNode 11 72 13 [3,2,12,1,8,0,6,10,4,7] [] [] t204520 = true := by
  decide +kernel
def t204519 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204519_ok : checkTreeNode 11 72 13 [3,2,0,1,8,0,6,10,4,7] [12] [] t204519 = true := by
  decide +kernel
def t204518 : CertTree := (.conflictDup 5 7 7 9)
theorem t204518_ok : checkTreeNode 11 72 13 [3,2,0,1,8,10,6,12,4,7] [] [] t204518 = true := by
  decide +kernel
def t204517 : CertTree := (.conflictDup 0 4 4 6)
theorem t204517_ok : checkTreeNode 11 72 13 [3,2,12,1,8,10,6,0,4,7] [] [] t204517 = true := by
  decide +kernel
def t204516 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204516_ok : checkTreeNode 11 72 13 [3,2,0,1,8,10,6,0,4,7] [12] [] t204516 = true := by
  decide +kernel
def t204515 : CertTree := (.branch false t218607 [(2,t218608),(6,t218609)])
theorem t204515_ok : checkTreeNode 11 72 13 [3,2,0,1,9,6,0,8,4,7] [] [] t204515 = true := by
  dsimp only [t204515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218607_ok,t218608_ok,t218609_ok]
  decide +kernel
def t204514 : CertTree := (.conflictDup 4 7 7 10)
theorem t204514_ok : checkTreeNode 11 72 13 [3,2,0,1,9,6,8,12,4,7] [] [] t204514 = true := by
  decide +kernel
def t204513 : CertTree := (.conflictDup 1 3 5 7)
theorem t204513_ok : checkTreeNode 11 72 13 [3,2,12,1,9,6,8,0,4,7] [] [] t204513 = true := by
  decide +kernel
def t204512 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204512_ok : checkTreeNode 11 72 13 [3,2,0,1,9,6,8,0,4,7] [12] [] t204512 = true := by
  decide +kernel
def t204511 : CertTree := (.conflictDup 5 7 7 9)
theorem t204511_ok : checkTreeNode 11 72 13 [3,2,0,1,8,6,10,12,4,7] [] [] t204511 = true := by
  decide +kernel
def t204510 : CertTree := (.conflictDup 1 3 4 6)
theorem t204510_ok : checkTreeNode 11 72 13 [3,2,12,1,8,6,10,0,4,7] [] [] t204510 = true := by
  decide +kernel
def t204509 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204509_ok : checkTreeNode 11 72 13 [3,2,0,1,8,6,10,0,4,7] [12] [] t204509 = true := by
  decide +kernel
def t204508 : CertTree := (.branch false t218604 [(2,t218605),(6,t218606)])
theorem t204508_ok : checkTreeNode 11 72 13 [3,2,0,1,9,6,0,7,4,8] [] [] t204508 = true := by
  dsimp only [t204508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218604_ok,t218605_ok,t218606_ok]
  decide +kernel
def t179156 : CertTree := (.conflictDup 3 5 7 9)
theorem t179156_ok : checkTreeNode 11 72 12 [3,2,0,1,11,9,7,8,4,6] [] [] t179156 = true := by
  decide +kernel
def t179155 : CertTree := (.conflictDup 2 4 7 9)
theorem t179155_ok : checkTreeNode 11 72 12 [3,2,11,1,0,9,7,8,4,6] [] [] t179155 = true := by
  decide +kernel
def t179154 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179154_ok : checkTreeNode 11 72 12 [3,2,0,1,0,9,7,8,4,6] [11] [] t179154 = true := by
  decide +kernel
def t179153 : CertTree := (.conflictDup 4 6 7 10)
theorem t179153_ok : checkTreeNode 11 72 12 [3,2,0,1,11,8,7,9,4,6] [] [] t179153 = true := by
  decide +kernel
def t179152 : CertTree := (.conflictDup 1 3 7 9)
theorem t179152_ok : checkTreeNode 11 72 12 [3,2,11,1,0,8,7,9,4,6] [] [] t179152 = true := by
  decide +kernel
def t179151 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179151_ok : checkTreeNode 11 72 12 [3,2,0,1,0,8,7,9,4,6] [11] [] t179151 = true := by
  decide +kernel
def t179150 : CertTree := (.branch false t204547 [(2,t204548),(5,t204549)])
theorem t179150_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,7,11,4,6] [] [] t179150 = true := by
  dsimp only [t179150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204547_ok,t204548_ok,t204549_ok]
  decide +kernel
def t179149 : CertTree := (.branch false t204544 [(2,t204545),(7,t204546)])
theorem t179149_ok : checkTreeNode 11 72 12 [3,2,0,1,8,11,7,0,4,6] [] [] t179149 = true := by
  dsimp only [t179149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204544_ok,t204545_ok,t204546_ok]
  decide +kernel
def t179148 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t179148_ok : checkTreeNode 11 72 12 [3,2,11,1,8,0,7,0,4,6] [] [] t179148 = true := by
  decide +kernel
def t179147 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179147_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,7,0,4,6] [11] [] t179147 = true := by
  decide +kernel
def t179146 : CertTree := (.conflictDup 4 6 7 10)
theorem t179146_ok : checkTreeNode 11 72 12 [3,2,0,1,11,7,9,8,4,6] [] [] t179146 = true := by
  decide +kernel
def t179145 : CertTree := (.conflictDup 2 4 7 9)
theorem t179145_ok : checkTreeNode 11 72 12 [3,2,11,1,0,7,9,8,4,6] [] [] t179145 = true := by
  decide +kernel
def t179144 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179144_ok : checkTreeNode 11 72 12 [3,2,0,1,0,7,9,8,4,6] [11] [] t179144 = true := by
  decide +kernel
def t179143 : CertTree := (.conflictDup 3 6 7 10)
theorem t179143_ok : checkTreeNode 11 72 12 [3,2,0,1,11,7,8,9,4,6] [] [] t179143 = true := by
  decide +kernel
def t179142 : CertTree := (.conflictDup 1 3 7 9)
theorem t179142_ok : checkTreeNode 11 72 12 [3,2,11,1,0,7,8,9,4,6] [] [] t179142 = true := by
  decide +kernel
def t179141 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179141_ok : checkTreeNode 11 72 12 [3,2,0,1,0,7,8,9,4,6] [11] [] t179141 = true := by
  decide +kernel
def t179140 : CertTree := (.conflictDup 4 6 7 9)
theorem t179140_ok : checkTreeNode 11 72 12 [3,2,0,1,8,7,0,11,4,6] [] [] t179140 = true := by
  decide +kernel
def t179139 : CertTree := (.branch false t204541 [(2,t204542),(7,t204543)])
theorem t179139_ok : checkTreeNode 11 72 12 [3,2,0,1,8,7,11,0,4,6] [] [] t179139 = true := by
  dsimp only [t179139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204541_ok,t204542_ok,t204543_ok]
  decide +kernel
def t179138 : CertTree := (.conflictDup 0 3 3 6)
theorem t179138_ok : checkTreeNode 11 72 12 [3,2,11,1,8,7,0,0,4,6] [] [] t179138 = true := by
  decide +kernel
def t179137 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179137_ok : checkTreeNode 11 72 12 [3,2,0,1,8,7,0,0,4,6] [11] [] t179137 = true := by
  decide +kernel
def t179136 : CertTree := (.branch false t204538 [(2,t204539),(5,t204540)])
theorem t179136_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,11,9,4,6] [] [] t179136 = true := by
  dsimp only [t179136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204538_ok,t204539_ok,t204540_ok]
  decide +kernel
def t179135 : CertTree := (.conflictDup 3 6 7 10)
theorem t179135_ok : checkTreeNode 11 72 12 [3,2,0,1,7,11,0,9,4,6] [] [] t179135 = true := by
  decide +kernel
def t179134 : CertTree := (.conflictDup 2 5 7 10)
theorem t179134_ok : checkTreeNode 11 72 12 [3,2,11,1,7,0,0,9,4,6] [] [] t179134 = true := by
  decide +kernel
def t179133 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t179133_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,0,9,4,6] [11] [] t179133 = true := by
  decide +kernel
def t179132 : CertTree := (.branch false t204535 [(2,t204536),(5,t204537)])
theorem t179132_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,9,11,4,6] [] [] t179132 = true := by
  dsimp only [t179132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204535_ok,t204536_ok,t204537_ok]
  decide +kernel
def t179131 : CertTree := (.branch false t204532 [(2,t204533),(7,t204534)])
theorem t179131_ok : checkTreeNode 11 72 12 [3,2,0,1,7,11,9,0,4,6] [] [] t179131 = true := by
  dsimp only [t179131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204532_ok,t204533_ok,t204534_ok]
  decide +kernel
def t179130 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t179130_ok : checkTreeNode 11 72 12 [3,2,11,1,7,0,9,0,4,6] [] [] t179130 = true := by
  decide +kernel
def t179129 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t179129_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,9,0,4,6] [11] [] t179129 = true := by
  decide +kernel
def t179128 : CertTree := (.branch false t204529 [(2,t204530),(6,t204531)])
theorem t179128_ok : checkTreeNode 11 72 12 [3,2,0,1,7,9,0,11,4,6] [] [] t179128 = true := by
  dsimp only [t179128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204529_ok,t204530_ok,t204531_ok]
  decide +kernel
def t179127 : CertTree := (.branch false t204526 [(2,t204527),(7,t204528)])
theorem t179127_ok : checkTreeNode 11 72 12 [3,2,0,1,7,9,11,0,4,6] [] [] t179127 = true := by
  dsimp only [t179127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204526_ok,t204527_ok,t204528_ok]
  decide +kernel
def t179126 : CertTree := (.conflictDup 0 3 4 6)
theorem t179126_ok : checkTreeNode 11 72 12 [3,2,11,1,7,9,0,0,4,6] [] [] t179126 = true := by
  decide +kernel
def t179125 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179125_ok : checkTreeNode 11 72 12 [3,2,0,1,7,9,0,0,4,6] [11] [] t179125 = true := by
  decide +kernel
def t179124 : CertTree := (.advance 7 9 t204525)
theorem t179124_ok : checkTreeNode 11 72 12 [3,2,0,1,9,0,6,8,4,7] [] [] t179124 = true := by
  dsimp only [t179124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204525_ok]
  decide +kernel
def t179123 : CertTree := (.branch false t204522 [(2,t204523),(7,t204524)])
theorem t179123_ok : checkTreeNode 11 72 12 [3,2,0,1,9,8,6,0,4,7] [] [] t179123 = true := by
  dsimp only [t179123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204522_ok,t204523_ok,t204524_ok]
  decide +kernel
def t179122 : CertTree := (.branch false t204519 [(2,t204520),(5,t204521)])
theorem t179122_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,6,10,4,7] [] [] t179122 = true := by
  dsimp only [t179122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204519_ok,t204520_ok,t204521_ok]
  decide +kernel
def t179121 : CertTree := (.branch false t204516 [(2,t204517),(7,t204518)])
theorem t179121_ok : checkTreeNode 11 72 12 [3,2,0,1,8,10,6,0,4,7] [] [] t179121 = true := by
  dsimp only [t179121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204516_ok,t204517_ok,t204518_ok]
  decide +kernel
def t179120 : CertTree := (.advance 7 9 t204515)
theorem t179120_ok : checkTreeNode 11 72 12 [3,2,0,1,9,6,0,8,4,7] [] [] t179120 = true := by
  dsimp only [t179120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204515_ok]
  decide +kernel
def t179119 : CertTree := (.branch false t204512 [(2,t204513),(7,t204514)])
theorem t179119_ok : checkTreeNode 11 72 12 [3,2,0,1,9,6,8,0,4,7] [] [] t179119 = true := by
  dsimp only [t179119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204512_ok,t204513_ok,t204514_ok]
  decide +kernel
def t179118 : CertTree := (.branch false t204509 [(2,t204510),(7,t204511)])
theorem t179118_ok : checkTreeNode 11 72 12 [3,2,0,1,8,6,10,0,4,7] [] [] t179118 = true := by
  dsimp only [t179118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204509_ok,t204510_ok,t204511_ok]
  decide +kernel
def t179117 : CertTree := (.advance 8 10 t204508)
theorem t179117_ok : checkTreeNode 11 72 12 [3,2,0,1,9,6,0,7,4,8] [] [] t179117 = true := by
  dsimp only [t179117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204508_ok]
  decide +kernel
def t145331 : CertTree := (.branch false t179154 [(2,t179155),(4,t179156)])
theorem t145331_ok : checkTreeNode 11 72 11 [3,2,0,1,0,9,7,8,4,6] [] [] t145331 = true := by
  dsimp only [t145331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179154_ok,t179155_ok,t179156_ok]
  decide +kernel
def t145330 : CertTree := (.branch false t179151 [(2,t179152),(4,t179153)])
theorem t145330_ok : checkTreeNode 11 72 11 [3,2,0,1,0,8,7,9,4,6] [] [] t145330 = true := by
  dsimp only [t145330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179151_ok,t179152_ok,t179153_ok]
  decide +kernel
def t145329 : CertTree := (.branch false t179147 [(2,t179148),(5,t179149),(7,t179150)])
theorem t145329_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,7,0,4,6] [] [] t145329 = true := by
  dsimp only [t145329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179147_ok,t179148_ok,t179149_ok,t179150_ok]
  decide +kernel
def t145328 : CertTree := (.branch false t179144 [(2,t179145),(4,t179146)])
theorem t145328_ok : checkTreeNode 11 72 11 [3,2,0,1,0,7,9,8,4,6] [] [] t145328 = true := by
  dsimp only [t145328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179144_ok,t179145_ok,t179146_ok]
  decide +kernel
def t145327 : CertTree := (.branch false t179141 [(2,t179142),(4,t179143)])
theorem t145327_ok : checkTreeNode 11 72 11 [3,2,0,1,0,7,8,9,4,6] [] [] t145327 = true := by
  dsimp only [t145327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179141_ok,t179142_ok,t179143_ok]
  decide +kernel
def t145326 : CertTree := (.branch false t179137 [(2,t179138),(6,t179139),(7,t179140)])
theorem t145326_ok : checkTreeNode 11 72 11 [3,2,0,1,8,7,0,0,4,6] [] [] t145326 = true := by
  dsimp only [t145326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179137_ok,t179138_ok,t179139_ok,t179140_ok]
  decide +kernel
def t145325 : CertTree := (.branch false t179133 [(2,t179134),(5,t179135),(6,t179136)])
theorem t145325_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,0,9,4,6] [] [] t145325 = true := by
  dsimp only [t145325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179133_ok,t179134_ok,t179135_ok,t179136_ok]
  decide +kernel
def t145324 : CertTree := (.branch false t179129 [(2,t179130),(5,t179131),(7,t179132)])
theorem t145324_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,9,0,4,6] [] [] t145324 = true := by
  dsimp only [t145324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179129_ok,t179130_ok,t179131_ok,t179132_ok]
  decide +kernel
def t145323 : CertTree := (.branch false t179125 [(2,t179126),(6,t179127),(7,t179128)])
theorem t145323_ok : checkTreeNode 11 72 11 [3,2,0,1,7,9,0,0,4,6] [] [] t145323 = true := by
  dsimp only [t145323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179125_ok,t179126_ok,t179127_ok,t179128_ok]
  decide +kernel
def t145322 : CertTree := (.advance 8 10 t179124)
theorem t145322_ok : checkTreeNode 11 72 11 [3,2,0,1,9,0,6,8,4,7] [] [] t145322 = true := by
  dsimp only [t145322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179124_ok]
  decide +kernel
def t145321 : CertTree := (.advance 8 10 t179123)
theorem t145321_ok : checkTreeNode 11 72 11 [3,2,0,1,9,8,6,0,4,7] [] [] t145321 = true := by
  dsimp only [t145321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179123_ok]
  decide +kernel
def t145320 : CertTree := (.advance 8 10 t179122)
theorem t145320_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,6,10,4,7] [] [] t145320 = true := by
  dsimp only [t145320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179122_ok]
  decide +kernel
def t145319 : CertTree := (.advance 8 10 t179121)
theorem t145319_ok : checkTreeNode 11 72 11 [3,2,0,1,8,10,6,0,4,7] [] [] t145319 = true := by
  dsimp only [t145319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179121_ok]
  decide +kernel
def t145318 : CertTree := (.conflictDup 2 4 8 10)
theorem t145318_ok : checkTreeNode 11 72 11 [3,2,10,1,8,0,6,0,4,7] [] [] t145318 = true := by
  decide +kernel
def t145317 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t145317_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,6,0,4,7] [10] [] t145317 = true := by
  decide +kernel
def t145316 : CertTree := (.conflictDup 3 5 8 10)
theorem t145316_ok : checkTreeNode 11 72 11 [3,2,0,1,10,6,9,8,4,7] [] [] t145316 = true := by
  decide +kernel
def t145315 : CertTree := (.conflictDup 2 4 8 10)
theorem t145315_ok : checkTreeNode 11 72 11 [3,2,10,1,0,6,9,8,4,7] [] [] t145315 = true := by
  decide +kernel
def t145314 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145314_ok : checkTreeNode 11 72 11 [3,2,0,1,0,6,9,8,4,7] [10] [] t145314 = true := by
  decide +kernel
def t145313 : CertTree := (.advance 8 10 t179120)
theorem t145313_ok : checkTreeNode 11 72 11 [3,2,0,1,9,6,0,8,4,7] [] [] t145313 = true := by
  dsimp only [t145313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179120_ok]
  decide +kernel
def t145312 : CertTree := (.conflictDup 3 5 8 10)
theorem t145312_ok : checkTreeNode 11 72 11 [3,2,0,1,10,6,8,9,4,7] [] [] t145312 = true := by
  decide +kernel
def t145311 : CertTree := (.conflictDup 2 4 8 10)
theorem t145311_ok : checkTreeNode 11 72 11 [3,2,10,1,0,6,8,9,4,7] [] [] t145311 = true := by
  decide +kernel
def t145310 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145310_ok : checkTreeNode 11 72 11 [3,2,0,1,0,6,8,9,4,7] [10] [] t145310 = true := by
  decide +kernel
def t145309 : CertTree := (.advance 8 10 t179119)
theorem t145309_ok : checkTreeNode 11 72 11 [3,2,0,1,9,6,8,0,4,7] [] [] t145309 = true := by
  dsimp only [t145309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179119_ok]
  decide +kernel
def t145308 : CertTree := (.conflictDup 4 6 7 9)
theorem t145308_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,0,10,4,7] [] [] t145308 = true := by
  decide +kernel
def t145307 : CertTree := (.advance 8 10 t179118)
theorem t145307_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,10,0,4,7] [] [] t145307 = true := by
  dsimp only [t145307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179118_ok]
  decide +kernel
def t145306 : CertTree := (.conflictDup 2 4 8 10)
theorem t145306_ok : checkTreeNode 11 72 11 [3,2,10,1,8,6,0,0,4,7] [] [] t145306 = true := by
  decide +kernel
def t145305 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t145305_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,0,0,4,7] [10] [] t145305 = true := by
  decide +kernel
def t145304 : CertTree := (.advance 7 9 t179117)
theorem t145304_ok : checkTreeNode 11 72 11 [3,2,0,1,9,6,0,7,4,8] [] [] t145304 = true := by
  dsimp only [t145304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179117_ok]
  decide +kernel
def t106119 : CertTree := (.conflictDup 5 7 7 10)
theorem t106119_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,8,7,4,6] [] [] t106119 = true := by
  decide +kernel
def t106118 : CertTree := (.conflictDup 3 5 8 10)
theorem t106118_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,8,7,4,6] [] [] t106118 = true := by
  decide +kernel
def t106117 : CertTree := (.conflictDup 2 4 8 10)
theorem t106117_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,8,7,4,6] [] [] t106117 = true := by
  decide +kernel
def t106116 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106116_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,8,7,4,6] [9] [] t106116 = true := by
  decide +kernel
def t106115 : CertTree := (.conflictDup 5 7 7 10)
theorem t106115_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,9,7,4,6] [] [] t106115 = true := by
  decide +kernel
def t106114 : CertTree := (.conflictDup 3 5 8 10)
theorem t106114_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,0,7,4,6] [] [] t106114 = true := by
  decide +kernel
def t106113 : CertTree := (.conflictDup 2 4 8 10)
theorem t106113_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,0,7,4,6] [] [] t106113 = true := by
  decide +kernel
def t106112 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106112_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,0,7,4,6] [9] [] t106112 = true := by
  decide +kernel
def t106111 : CertTree := (.advance 8 10 t145331)
theorem t106111_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,7,8,4,6] [] [] t106111 = true := by
  dsimp only [t106111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145331_ok]
  decide +kernel
def t106110 : CertTree := (.conflictDup 3 5 8 10)
theorem t106110_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,7,8,4,6] [] [] t106110 = true := by
  decide +kernel
def t106109 : CertTree := (.conflictDup 2 4 8 10)
theorem t106109_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,7,8,4,6] [] [] t106109 = true := by
  decide +kernel
def t106108 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106108_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,7,8,4,6] [9] [] t106108 = true := by
  decide +kernel
def t106107 : CertTree := (.advance 8 10 t145330)
theorem t106107_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,7,9,4,6] [] [] t106107 = true := by
  dsimp only [t106107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145330_ok]
  decide +kernel
def t106106 : CertTree := (.conflictDup 3 5 8 10)
theorem t106106_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,7,0,4,6] [] [] t106106 = true := by
  decide +kernel
def t106105 : CertTree := (.conflictDup 2 4 8 10)
theorem t106105_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,7,0,4,6] [] [] t106105 = true := by
  decide +kernel
def t106104 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106104_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,7,0,4,6] [9] [] t106104 = true := by
  decide +kernel
def t106103 : CertTree := (.advance 8 10 t145329)
theorem t106103_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,7,0,4,6] [] [] t106103 = true := by
  dsimp only [t106103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145329_ok]
  decide +kernel
def t106102 : CertTree := (.advance 8 10 t145328)
theorem t106102_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,9,8,4,6] [] [] t106102 = true := by
  dsimp only [t106102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145328_ok]
  decide +kernel
def t106101 : CertTree := (.conflictDup 3 5 8 10)
theorem t106101_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,0,8,4,6] [] [] t106101 = true := by
  decide +kernel
def t106100 : CertTree := (.conflictDup 2 4 8 10)
theorem t106100_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,0,8,4,6] [] [] t106100 = true := by
  decide +kernel
def t106099 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106099_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,0,8,4,6] [9] [] t106099 = true := by
  decide +kernel
def t106098 : CertTree := (.advance 8 10 t145327)
theorem t106098_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,8,9,4,6] [] [] t106098 = true := by
  dsimp only [t106098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145327_ok]
  decide +kernel
def t106097 : CertTree := (.conflictDup 3 5 8 10)
theorem t106097_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,8,0,4,6] [] [] t106097 = true := by
  decide +kernel
def t106096 : CertTree := (.conflictDup 2 4 8 10)
theorem t106096_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,8,0,4,6] [] [] t106096 = true := by
  decide +kernel
def t106095 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106095_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,8,0,4,6] [9] [] t106095 = true := by
  decide +kernel
def t106094 : CertTree := (.advance 8 10 t145326)
theorem t106094_ok : checkTreeNode 11 72 10 [3,2,0,1,8,7,0,0,4,6] [] [] t106094 = true := by
  dsimp only [t106094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145326_ok]
  decide +kernel
def t106093 : CertTree := (.advance 8 10 t145325)
theorem t106093_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,0,9,4,6] [] [] t106093 = true := by
  dsimp only [t106093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145325_ok]
  decide +kernel
def t106092 : CertTree := (.advance 8 10 t145324)
theorem t106092_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,9,0,4,6] [] [] t106092 = true := by
  dsimp only [t106092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145324_ok]
  decide +kernel
def t106091 : CertTree := (.advance 8 10 t145323)
theorem t106091_ok : checkTreeNode 11 72 10 [3,2,0,1,7,9,0,0,4,6] [] [] t106091 = true := by
  dsimp only [t106091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145323_ok]
  decide +kernel
def t106090 : CertTree := (.conflictDup 2 4 8 10)
theorem t106090_ok : checkTreeNode 11 72 10 [3,2,9,1,7,0,0,0,4,6] [] [] t106090 = true := by
  decide +kernel
def t106089 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106089_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,0,0,4,6] [9] [] t106089 = true := by
  decide +kernel
def t106088 : CertTree := (.conflictDup 5 7 7 10)
theorem t106088_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,8,6,4,7] [] [] t106088 = true := by
  decide +kernel
def t106087 : CertTree := (.conflictDup 3 5 7 9)
theorem t106087_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,8,6,4,7] [] [] t106087 = true := by
  decide +kernel
def t106086 : CertTree := (.conflictDup 1 3 8 10)
theorem t106086_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,8,6,4,7] [] [] t106086 = true := by
  decide +kernel
def t106085 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106085_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,8,6,4,7] [9] [] t106085 = true := by
  decide +kernel
def t106084 : CertTree := (.conflictDup 5 7 7 10)
theorem t106084_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,9,6,4,7] [] [] t106084 = true := by
  decide +kernel
def t106083 : CertTree := (.conflictDup 4 6 7 10)
theorem t106083_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,0,6,4,7] [] [] t106083 = true := by
  decide +kernel
def t106082 : CertTree := (.conflictDup 1 3 8 10)
theorem t106082_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,0,6,4,7] [] [] t106082 = true := by
  decide +kernel
def t106081 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106081_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,0,6,4,7] [9] [] t106081 = true := by
  decide +kernel
def t106080 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t106080_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,9,6,4,8] [] [] t106080 = true := by
  decide +kernel
def t106079 : CertTree := (.conflictDup 3 5 7 9)
theorem t106079_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,0,6,4,8] [] [] t106079 = true := by
  decide +kernel
def t106078 : CertTree := (.conflictDup 1 4 8 10)
theorem t106078_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,0,6,4,8] [] [] t106078 = true := by
  decide +kernel
def t106077 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106077_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,0,6,4,8] [9] [] t106077 = true := by
  decide +kernel
def t106076 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106076_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,6,8,4,7] [] [] t106076 = true := by
  decide +kernel
def t106075 : CertTree := (.advance 3 5 t145322)
theorem t106075_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,6,8,4,7] [] [] t106075 = true := by
  dsimp only [t106075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145322_ok]
  decide +kernel
def t106074 : CertTree := (.conflictDup 1 3 8 10)
theorem t106074_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,6,8,4,7] [] [] t106074 = true := by
  decide +kernel
def t106073 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106073_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,6,8,4,7] [9] [] t106073 = true := by
  decide +kernel
def t106072 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106072_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,6,9,4,7] [] [] t106072 = true := by
  decide +kernel
def t106071 : CertTree := (.advance 3 5 t145321)
theorem t106071_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,6,0,4,7] [] [] t106071 = true := by
  dsimp only [t106071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145321_ok]
  decide +kernel
def t106070 : CertTree := (.conflictDup 1 3 8 10)
theorem t106070_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,6,0,4,7] [] [] t106070 = true := by
  decide +kernel
def t106069 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106069_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,6,0,4,7] [9] [] t106069 = true := by
  decide +kernel
def t106068 : CertTree := (.branch false t145317 [(2,t145318),(5,t145319),(7,t145320)])
theorem t106068_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,6,0,4,7] [] [] t106068 = true := by
  dsimp only [t106068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145317_ok,t145318_ok,t145319_ok,t145320_ok]
  decide +kernel
def t106067 : CertTree := (.branch false t145314 [(2,t145315),(4,t145316)])
theorem t106067_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,9,8,4,7] [] [] t106067 = true := by
  dsimp only [t106067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145314_ok,t145315_ok,t145316_ok]
  decide +kernel
def t106066 : CertTree := (.advance 3 5 t145313)
theorem t106066_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,0,8,4,7] [] [] t106066 = true := by
  dsimp only [t106066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145313_ok]
  decide +kernel
def t106065 : CertTree := (.conflictDup 1 3 8 10)
theorem t106065_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,0,8,4,7] [] [] t106065 = true := by
  decide +kernel
def t106064 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106064_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,0,8,4,7] [9] [] t106064 = true := by
  decide +kernel
def t106063 : CertTree := (.branch false t145310 [(2,t145311),(4,t145312)])
theorem t106063_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,8,9,4,7] [] [] t106063 = true := by
  dsimp only [t106063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145310_ok,t145311_ok,t145312_ok]
  decide +kernel
def t106062 : CertTree := (.advance 3 5 t145309)
theorem t106062_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,8,0,4,7] [] [] t106062 = true := by
  dsimp only [t106062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145309_ok]
  decide +kernel
def t106061 : CertTree := (.conflictDup 1 3 8 10)
theorem t106061_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,8,0,4,7] [] [] t106061 = true := by
  decide +kernel
def t106060 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106060_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,8,0,4,7] [9] [] t106060 = true := by
  decide +kernel
def t106059 : CertTree := (.branch false t145305 [(2,t145306),(6,t145307),(7,t145308)])
theorem t106059_ok : checkTreeNode 11 72 10 [3,2,0,1,8,6,0,0,4,7] [] [] t106059 = true := by
  dsimp only [t106059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145305_ok,t145306_ok,t145307_ok,t145308_ok]
  decide +kernel
def t106058 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t106058_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,9,7,4,8] [] [] t106058 = true := by
  decide +kernel
def t106057 : CertTree := (.advance 3 5 t145304)
theorem t106057_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,0,7,4,8] [] [] t106057 = true := by
  dsimp only [t106057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145304_ok]
  decide +kernel
def t106056 : CertTree := (.conflictDup 1 4 8 10)
theorem t106056_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,0,7,4,8] [] [] t106056 = true := by
  decide +kernel
def t106055 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106055_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,0,7,4,8] [9] [] t106055 = true := by
  decide +kernel
def t66930 : CertTree := (.branch false t106116 [(2,t106117),(4,t106118),(5,t106119)])
theorem t66930_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,8,7,4,6] [] [] t66930 = true := by
  dsimp only [t66930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106116_ok,t106117_ok,t106118_ok,t106119_ok]
  decide +kernel
def t66929 : CertTree := (.branch false t106112 [(2,t106113),(4,t106114),(6,t106115)])
theorem t66929_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,0,7,4,6] [] [] t66929 = true := by
  dsimp only [t66929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106112_ok,t106113_ok,t106114_ok,t106115_ok]
  decide +kernel
def t66928 : CertTree := (.dual 10000 [(1111,p 0x133c631431882c518828c2),(5556,p 0x1e318c)] [])
theorem t66928_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,0,7,4,6] [] [] t66928 = true := by
  decide +kernel
def t66927 : CertTree := (.conflictDup 1 3 8 10)
theorem t66927_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,0,7,4,6] [] [] t66927 = true := by
  decide +kernel
def t66926 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66926_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,0,7,4,6] [8] [] t66926 = true := by
  decide +kernel
def t66925 : CertTree := (.branch false t106108 [(2,t106109),(4,t106110),(5,t106111)])
theorem t66925_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,7,8,4,6] [] [] t66925 = true := by
  dsimp only [t66925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106108_ok,t106109_ok,t106110_ok,t106111_ok]
  decide +kernel
def t66924 : CertTree := (.branch false t106104 [(2,t106105),(4,t106106),(7,t106107)])
theorem t66924_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,7,0,4,6] [] [] t66924 = true := by
  dsimp only [t66924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106104_ok,t106105_ok,t106106_ok,t106107_ok]
  decide +kernel
def t66923 : CertTree := (.advance 3 5 t106103)
theorem t66923_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,7,0,4,6] [] [] t66923 = true := by
  dsimp only [t66923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106103_ok]
  decide +kernel
def t66922 : CertTree := (.conflictDup 1 3 8 10)
theorem t66922_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,7,0,4,6] [] [] t66922 = true := by
  decide +kernel
def t66921 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66921_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,7,0,4,6] [8] [] t66921 = true := by
  decide +kernel
def t66920 : CertTree := (.branch false t106099 [(2,t106100),(4,t106101),(6,t106102)])
theorem t66920_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,8,4,6] [] [] t66920 = true := by
  dsimp only [t66920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106099_ok,t106100_ok,t106101_ok,t106102_ok]
  decide +kernel
def t66919 : CertTree := (.branch false t106095 [(2,t106096),(4,t106097),(7,t106098)])
theorem t66919_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,8,0,4,6] [] [] t66919 = true := by
  dsimp only [t66919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106095_ok,t106096_ok,t106097_ok,t106098_ok]
  decide +kernel
def t66918 : CertTree := (.advance 3 5 t106094)
theorem t66918_ok : checkTreeNode 11 72 9 [3,2,0,1,8,7,0,0,4,6] [] [] t66918 = true := by
  dsimp only [t66918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106094_ok]
  decide +kernel
def t66917 : CertTree := (.conflictDup 1 3 8 10)
theorem t66917_ok : checkTreeNode 11 72 9 [3,2,8,1,0,7,0,0,4,6] [] [] t66917 = true := by
  decide +kernel
def t66916 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66916_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,0,4,6] [8] [] t66916 = true := by
  decide +kernel
def t66915 : CertTree := (.branch false t106089 [(2,t106090),(5,t106091),(6,t106092),(7,t106093)])
theorem t66915_ok : checkTreeNode 11 72 9 [3,2,0,1,7,0,0,0,4,6] [] [] t66915 = true := by
  dsimp only [t66915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106089_ok,t106090_ok,t106091_ok,t106092_ok,t106093_ok]
  decide +kernel
def t66914 : CertTree := (.branch false t106085 [(2,t106086),(4,t106087),(5,t106088)])
theorem t66914_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,8,6,4,7] [] [] t66914 = true := by
  dsimp only [t66914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106085_ok,t106086_ok,t106087_ok,t106088_ok]
  decide +kernel
def t66913 : CertTree := (.branch false t106081 [(2,t106082),(4,t106083),(6,t106084)])
theorem t66913_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,0,6,4,7] [] [] t66913 = true := by
  dsimp only [t66913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106081_ok,t106082_ok,t106083_ok,t106084_ok]
  decide +kernel
def t66912 : CertTree := (.dual 10000 [(1111,p 0x133c631431882c518828c2),(5556,p 0x1e318c)] [])
theorem t66912_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,0,6,4,7] [] [] t66912 = true := by
  decide +kernel
def t66911 : CertTree := (.conflictDup 1 4 8 10)
theorem t66911_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,0,6,4,7] [] [] t66911 = true := by
  decide +kernel
def t66910 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66910_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,0,6,4,7] [8] [] t66910 = true := by
  decide +kernel
def t66909 : CertTree := (.branch false t106077 [(2,t106078),(4,t106079),(6,t106080)])
theorem t66909_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,6,4,8] [] [] t66909 = true := by
  dsimp only [t66909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106077_ok,t106078_ok,t106079_ok,t106080_ok]
  decide +kernel
def t66908 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66908_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,8,6,4,0] [] [] t66908 = true := by
  decide +kernel
def t66907 : CertTree := (.dual 10002 [(370,p 0xa94a48a520a92730839441c834618830c2),(618,p 0xa94a48a520a90730739439c82c518828c2),(987,p 0x54a52439ce),(62,p 0x2a5292),(1296,p 0x5294)] [])
theorem t66907_ok : checkTreeNode 11 72 9 [3,2,0,1,8,7,0,6,4,0] [] [] t66907 = true := by
  decide +kernel
def t66906 : CertTree := (.conflictDup 1 3 7 9)
theorem t66906_ok : checkTreeNode 11 72 9 [3,2,8,1,0,7,0,6,4,0] [] [] t66906 = true := by
  decide +kernel
def t66905 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66905_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,6,4,0] [8] [] t66905 = true := by
  decide +kernel
def t66904 : CertTree := (.branch false t106073 [(2,t106074),(4,t106075),(5,t106076)])
theorem t66904_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,6,8,4,7] [] [] t66904 = true := by
  dsimp only [t66904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106073_ok,t106074_ok,t106075_ok,t106076_ok]
  decide +kernel
def t66903 : CertTree := (.branch false t106069 [(2,t106070),(4,t106071),(7,t106072)])
theorem t66903_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,6,0,4,7] [] [] t66903 = true := by
  dsimp only [t66903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106069_ok,t106070_ok,t106071_ok,t106072_ok]
  decide +kernel
def t66902 : CertTree := (.advance 3 5 t106068)
theorem t66902_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,6,0,4,7] [] [] t66902 = true := by
  dsimp only [t66902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106068_ok]
  decide +kernel
def t66901 : CertTree := (.conflictDup 1 4 8 10)
theorem t66901_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,6,0,4,7] [] [] t66901 = true := by
  decide +kernel
def t66900 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66900_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,6,0,4,7] [8] [] t66900 = true := by
  decide +kernel
def t66899 : CertTree := (.branch false t106064 [(2,t106065),(4,t106066),(6,t106067)])
theorem t66899_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,8,4,7] [] [] t66899 = true := by
  dsimp only [t66899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106064_ok,t106065_ok,t106066_ok,t106067_ok]
  decide +kernel
def t66898 : CertTree := (.branch false t106060 [(2,t106061),(4,t106062),(7,t106063)])
theorem t66898_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,8,0,4,7] [] [] t66898 = true := by
  dsimp only [t66898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106060_ok,t106061_ok,t106062_ok,t106063_ok]
  decide +kernel
def t66897 : CertTree := (.advance 3 5 t106059)
theorem t66897_ok : checkTreeNode 11 72 9 [3,2,0,1,8,6,0,0,4,7] [] [] t66897 = true := by
  dsimp only [t66897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106059_ok]
  decide +kernel
def t66896 : CertTree := (.conflictDup 1 4 8 10)
theorem t66896_ok : checkTreeNode 11 72 9 [3,2,8,1,0,6,0,0,4,7] [] [] t66896 = true := by
  decide +kernel
def t66895 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66895_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,0,4,7] [8] [] t66895 = true := by
  decide +kernel
def t66894 : CertTree := (.branch false t106055 [(2,t106056),(4,t106057),(6,t106058)])
theorem t66894_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,7,4,8] [] [] t66894 = true := by
  dsimp only [t66894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106055_ok,t106056_ok,t106057_ok,t106058_ok]
  decide +kernel
def t66893 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t66893_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,8,7,4,0] [] [] t66893 = true := by
  decide +kernel
def t66892 : CertTree := (.dual 10002 [(370,p 0xa94a48a520a92730839441c834618830c2),(618,p 0xa94a48a520a90730739439c82c518828c2),(987,p 0x54a52439ce),(62,p 0x2a5292),(1296,p 0x5294)] [])
theorem t66892_ok : checkTreeNode 11 72 9 [3,2,0,1,8,6,0,7,4,0] [] [] t66892 = true := by
  decide +kernel
def t66891 : CertTree := (.conflictDup 1 4 7 9)
theorem t66891_ok : checkTreeNode 11 72 9 [3,2,8,1,0,6,0,7,4,0] [] [] t66891 = true := by
  decide +kernel
def t66890 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66890_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,7,4,0] [8] [] t66890 = true := by
  decide +kernel
def t35499 : CertTree := (.branch false t66926 [(2,t66927),(4,t66928),(5,t66929),(6,t66930)])
theorem t35499_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,7,4,6] [] [] t35499 = true := by
  dsimp only [t35499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66926_ok,t66927_ok,t66928_ok,t66929_ok,t66930_ok]
  decide +kernel
def t35498 : CertTree := (.branch false t66921 [(2,t66922),(4,t66923),(5,t66924),(7,t66925)])
theorem t35498_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,7,0,4,6] [] [] t35498 = true := by
  dsimp only [t35498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66921_ok,t66922_ok,t66923_ok,t66924_ok,t66925_ok]
  decide +kernel
def t35497 : CertTree := (.branch false t66916 [(2,t66917),(4,t66918),(6,t66919),(7,t66920)])
theorem t35497_ok : checkTreeNode 11 72 8 [3,2,0,1,0,7,0,0,4,6] [] [] t35497 = true := by
  dsimp only [t35497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66916_ok,t66917_ok,t66918_ok,t66919_ok,t66920_ok]
  decide +kernel
def t35496 : CertTree := (.advance 3 5 t66915)
theorem t35496_ok : checkTreeNode 11 72 8 [3,2,0,1,7,0,0,0,4,6] [] [] t35496 = true := by
  dsimp only [t35496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66915_ok]
  decide +kernel
def t35495 : CertTree := (.conflictDup 1 4 8 10)
theorem t35495_ok : checkTreeNode 11 72 8 [3,2,7,1,0,0,0,0,4,6] [] [] t35495 = true := by
  decide +kernel
def t35494 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t35494_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,0,4,6] [7] [] t35494 = true := by
  decide +kernel
def t35493 : CertTree := (.branch false t66910 [(2,t66911),(4,t66912),(5,t66913),(6,t66914)])
theorem t35493_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,6,4,7] [] [] t35493 = true := by
  dsimp only [t35493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66910_ok,t66911_ok,t66912_ok,t66913_ok,t66914_ok]
  decide +kernel
def t35492 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c89a314824418820c2),(1666,p 0x54a5246962948)] [])
theorem t35492_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,7,6,4,0] [] [] t35492 = true := by
  decide +kernel
def t35491 : CertTree := (.branch false t66905 [(2,t66906),(4,t66907),(6,t66908),(9,t66909)])
theorem t35491_ok : checkTreeNode 11 72 8 [3,2,0,1,0,7,0,6,4,0] [] [] t35491 = true := by
  dsimp only [t35491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66905_ok,t66906_ok,t66907_ok,t66908_ok,t66909_ok]
  decide +kernel
def t35490 : CertTree := (.dual 10000 [(435,p 0x15294914a4154c731439882c518828c2),(869,p 0x15294914a4133c631431882c418820c2),(2609,p 0x1529491e318c),(435,p 0xa528318c)] [])
theorem t35490_ok : checkTreeNode 11 72 8 [3,2,0,1,7,0,0,6,4,0] [] [] t35490 = true := by
  decide +kernel
def t35489 : CertTree := (.conflictDup 1 4 7 9)
theorem t35489_ok : checkTreeNode 11 72 8 [3,2,7,1,0,0,0,6,4,0] [] [] t35489 = true := by
  decide +kernel
def t35488 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t35488_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,6,4,0] [7] [] t35488 = true := by
  decide +kernel
def t35487 : CertTree := (.branch false t66900 [(2,t66901),(4,t66902),(5,t66903),(7,t66904)])
theorem t35487_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,6,0,4,7] [] [] t35487 = true := by
  dsimp only [t35487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66900_ok,t66901_ok,t66902_ok,t66903_ok,t66904_ok]
  decide +kernel
def t35486 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c99e39482c518820c2),(666,p 0x15294914a40a51c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t35486_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,6,7,4,0] [] [] t35486 = true := by
  decide +kernel
def t35485 : CertTree := (.dual 10001 [(417,p 0x1529492a520e25061e394834518828c2),(833,p 0x1529492a520e25061e39482c418820c2)] [])
theorem t35485_ok : checkTreeNode 11 72 8 [3,2,0,1,0,7,6,0,4,0] [] [] t35485 = true := by
  decide +kernel
def t35484 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c731439882c518820c2),(666,p 0x1529492a520e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t35484_ok : checkTreeNode 11 72 8 [3,2,0,1,7,0,6,0,4,0] [] [] t35484 = true := by
  decide +kernel
def t35483 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t35483_ok : checkTreeNode 11 72 8 [3,2,7,1,0,0,6,0,4,0] [] [] t35483 = true := by
  decide +kernel
def t35482 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t35482_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,6,0,4,0] [7] [] t35482 = true := by
  decide +kernel
def t35481 : CertTree := (.branch false t66895 [(2,t66896),(4,t66897),(6,t66898),(7,t66899)])
theorem t35481_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,0,0,4,7] [] [] t35481 = true := by
  dsimp only [t35481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66895_ok,t66896_ok,t66897_ok,t66898_ok,t66899_ok]
  decide +kernel
def t35480 : CertTree := (.branch false t66890 [(2,t66891),(4,t66892),(6,t66893),(9,t66894)])
theorem t35480_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,0,7,4,0] [] [] t35480 = true := by
  dsimp only [t35480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66890_ok,t66891_ok,t66892_ok,t66893_ok,t66894_ok]
  decide +kernel
def t35479 : CertTree := (.dual 10001 [(417,p 0x1529492a520e25061e394834518828c2),(833,p 0x1529492a520e25061e39482c418820c2)] [])
theorem t35479_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,7,0,4,0] [] [] t35479 = true := by
  decide +kernel
def t35478 : CertTree := (.dual 10002 [(455,p 0x1529492aa94730939449c834618830c2),(454,p 0x1529492a992730739439c834518828c2),(909,p 0xa5284210),(5455,p 0x5294)] [])
theorem t35478_ok : checkTreeNode 11 72 8 [3,2,0,1,7,6,0,0,4,0] [] [] t35478 = true := by
  decide +kernel
def t35477 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35477_ok : checkTreeNode 11 72 8 [3,2,7,1,0,6,0,0,4,0] [] [] t35477 = true := by
  decide +kernel
def t35476 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t35476_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,0,0,4,0] [7] [] t35476 = true := by
  decide +kernel
def t15975 : CertTree := (.branch false t35494 [(2,t35495),(4,t35496),(5,t35497),(6,t35498),(7,t35499)])
theorem t15975_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,0,0,4,6] [] [] t15975 = true := by
  dsimp only [t15975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35494_ok,t35495_ok,t35496_ok,t35497_ok,t35498_ok,t35499_ok]
  decide +kernel
def t15974 : CertTree := (.branch false t35488 [(2,t35489),(4,t35490),(5,t35491),(6,t35492),(9,t35493)])
theorem t15974_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,0,6,4,0] [] [] t15974 = true := by
  dsimp only [t15974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35488_ok,t35489_ok,t35490_ok,t35491_ok,t35492_ok,t35493_ok]
  decide +kernel
def t15973 : CertTree := (.branch false t35482 [(2,t35483),(4,t35484),(5,t35485),(7,t35486),(9,t35487)])
theorem t15973_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,6,0,4,0] [] [] t15973 = true := by
  dsimp only [t15973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35482_ok,t35483_ok,t35484_ok,t35485_ok,t35486_ok,t35487_ok]
  decide +kernel
def t15972 : CertTree := (.branch false t35476 [(2,t35477),(4,t35478),(6,t35479),(7,t35480),(9,t35481)])
theorem t15972_ok : checkTreeNode 11 72 7 [3,2,0,1,0,6,0,0,4,0] [] [] t15972 = true := by
  dsimp only [t15972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35476_ok,t35477_ok,t35478_ok,t35479_ok,t35480_ok,t35481_ok]
  decide +kernel
def t15971 : CertTree := (.dual 9999 [(345,p 0x2a5292555447314398834618828c2),(345,p 0x2a529255544731439882c518828c2),(344,p 0x2a529255344731439882c518828c2),(2069,p 0xa52889e318c),(1035,p 0xa5284210),(3103,p 0x5294)] [])
theorem t15971_ok : checkTreeNode 11 72 7 [3,2,0,1,6,0,0,0,4,0] [] [] t15971 = true := by
  decide +kernel
def t15970 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t15970_ok : checkTreeNode 11 72 7 [3,2,6,1,0,0,0,0,4,0] [] [] t15970 = true := by
  decide +kernel
def t15969 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t15969_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,0,0,4,0] [6] [] t15969 = true := by
  decide +kernel
def t5487 : CertTree := (.branch false t15969 [(2,t15970),(4,t15971),(5,t15972),(6,t15973),(7,t15974),(9,t15975)])
theorem t5487_ok : checkTreeNode 11 72 6 [3,2,0,1,0,0,0,0,4,0] [] [] t5487 = true := by
  dsimp only [t5487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15969_ok,t15970_ok,t15971_ok,t15972_ok,t15973_ok,t15974_ok,t15975_ok]
  decide +kernel
def t1490 : CertTree := (.dual 30 [(1,p 0xa94a49555544729068a310b),(2,p 0xa94a4955513c62905883109),(2,p 0xa94a4953cf3452903863107),(1,p 0x1529491e68a5285),(9,p 0x14a503)] [])
theorem t1490_ok : checkTreeNode 11 72 5 [0,2,0,1,0,0,0,0,3,0] [4] [] t1490 = true := by
  decide +kernel
def t1464 : CertTree := (.advance 0 2 t5487)
theorem t1464_ok : checkTreeNode 11 72 5 [3,2,0,1,0,0,0,0,4,0] [] [] t1464 = true := by
  dsimp only [t1464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5487_ok]
  decide +kernel
end Pure11L72
