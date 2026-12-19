import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t183539 : CertTree := (.conflictDup 3 5 8 10)
theorem t183539_ok : checkTreeNode 11 72 13 [1,2,0,10,8,7,4,5,12,6] [] [] t183539 = true := by
  decide +kernel
def t183538 : CertTree := (.conflictDup 1 4 4 8)
theorem t183538_ok : checkTreeNode 11 72 13 [1,2,12,10,8,7,4,5,0,6] [] [] t183538 = true := by
  decide +kernel
def t183537 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t183537_ok : checkTreeNode 11 72 13 [1,2,0,10,8,7,4,5,0,6] [12] [] t183537 = true := by
  decide +kernel
def t183536 : CertTree := (.conflictDup 3 5 8 10)
theorem t183536_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,4,5,12,6] [] [] t183536 = true := by
  decide +kernel
def t183535 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c)] [])
theorem t183535_ok : checkTreeNode 11 72 13 [1,2,12,8,10,7,4,5,0,6] [] [] t183535 = true := by
  decide +kernel
def t183534 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t183534_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,4,5,0,6] [12] [] t183534 = true := by
  decide +kernel
def t183533 : CertTree := (.conflictDup 4 6 7 10)
theorem t183533_ok : checkTreeNode 11 72 13 [1,2,0,10,7,12,4,5,6,8] [] [] t183533 = true := by
  decide +kernel
def t183532 : CertTree := (.conflictDup 1 3 8 10)
theorem t183532_ok : checkTreeNode 11 72 13 [1,2,12,10,7,0,4,5,6,8] [] [] t183532 = true := by
  decide +kernel
def t183531 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183531_ok : checkTreeNode 11 72 13 [1,2,0,10,7,0,4,5,6,8] [12] [] t183531 = true := by
  decide +kernel
def t151147 : CertTree := (.conflictDup 3 5 5 8)
theorem t151147_ok : checkTreeNode 11 72 12 [1,2,0,8,11,10,4,5,7,6] [] [] t151147 = true := by
  decide +kernel
def t151146 : CertTree := (.conflictDup 1 3 8 10)
theorem t151146_ok : checkTreeNode 11 72 12 [1,2,11,8,0,10,4,5,7,6] [] [] t151146 = true := by
  decide +kernel
def t151145 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151145_ok : checkTreeNode 11 72 12 [1,2,0,8,0,10,4,5,7,6] [11] [] t151145 = true := by
  decide +kernel
def t151144 : CertTree := (.branch false t183537 [(2,t183538),(8,t183539)])
theorem t151144_ok : checkTreeNode 11 72 12 [1,2,0,10,8,7,4,5,0,6] [] [] t151144 = true := by
  dsimp only [t151144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183537_ok,t183538_ok,t183539_ok]
  decide +kernel
def t151143 : CertTree := (.branch false t183534 [(2,t183535),(8,t183536)])
theorem t151143_ok : checkTreeNode 11 72 12 [1,2,0,8,10,7,4,5,0,6] [] [] t151143 = true := by
  dsimp only [t151143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183534_ok,t183535_ok,t183536_ok]
  decide +kernel
def t151142 : CertTree := (.conflictDup 4 6 8 10)
theorem t151142_ok : checkTreeNode 11 72 12 [1,2,0,8,7,10,4,5,11,6] [] [] t151142 = true := by
  decide +kernel
def t151141 : CertTree := (.conflictDup 2 4 5 8)
theorem t151141_ok : checkTreeNode 11 72 12 [1,2,11,8,7,10,4,5,0,6] [] [] t151141 = true := by
  decide +kernel
def t151140 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151140_ok : checkTreeNode 11 72 12 [1,2,0,8,7,10,4,5,0,6] [11] [] t151140 = true := by
  decide +kernel
def t151139 : CertTree := (.conflictDup 4 6 6 9)
theorem t151139_ok : checkTreeNode 11 72 12 [1,2,0,7,11,8,4,5,10,6] [] [] t151139 = true := by
  decide +kernel
def t151138 : CertTree := (.conflictDup 0 4 7 10)
theorem t151138_ok : checkTreeNode 11 72 12 [1,2,11,7,0,8,4,5,10,6] [] [] t151138 = true := by
  decide +kernel
def t151137 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151137_ok : checkTreeNode 11 72 12 [1,2,0,7,0,8,4,5,10,6] [11] [] t151137 = true := by
  decide +kernel
def t151136 : CertTree := (.conflictDup 4 7 7 10)
theorem t151136_ok : checkTreeNode 11 72 12 [1,2,0,7,8,10,4,5,11,6] [] [] t151136 = true := by
  decide +kernel
def t151135 : CertTree := (.conflictDup 0 3 5 7)
theorem t151135_ok : checkTreeNode 11 72 12 [1,2,11,7,8,10,4,5,0,6] [] [] t151135 = true := by
  decide +kernel
def t151134 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t151134_ok : checkTreeNode 11 72 12 [1,2,0,7,8,10,4,5,0,6] [11] [] t151134 = true := by
  decide +kernel
def t151133 : CertTree := (.branch false t183531 [(2,t183532),(5,t183533)])
theorem t151133_ok : checkTreeNode 11 72 12 [1,2,0,10,7,0,4,5,6,8] [] [] t151133 = true := by
  dsimp only [t151133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183531_ok,t183532_ok,t183533_ok]
  decide +kernel
def t151132 : CertTree := (.conflictDup 5 7 8 10)
theorem t151132_ok : checkTreeNode 11 72 12 [1,2,0,10,6,11,4,5,8,7] [] [] t151132 = true := by
  decide +kernel
def t151131 : CertTree := (.conflictDup 1 3 7 9)
theorem t151131_ok : checkTreeNode 11 72 12 [1,2,11,10,6,0,4,5,8,7] [] [] t151131 = true := by
  decide +kernel
def t151130 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151130_ok : checkTreeNode 11 72 12 [1,2,0,10,6,0,4,5,8,7] [11] [] t151130 = true := by
  decide +kernel
def t151129 : CertTree := (.conflictDup 4 6 8 10)
theorem t151129_ok : checkTreeNode 11 72 12 [1,2,0,8,6,11,4,5,10,7] [] [] t151129 = true := by
  decide +kernel
def t151128 : CertTree := (.conflictDup 0 4 7 10)
theorem t151128_ok : checkTreeNode 11 72 12 [1,2,11,8,6,0,4,5,10,7] [] [] t151128 = true := by
  decide +kernel
def t151127 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151127_ok : checkTreeNode 11 72 12 [1,2,0,8,6,0,4,5,10,7] [11] [] t151127 = true := by
  decide +kernel
def t151126 : CertTree := (.conflictDup 3 5 6 9)
theorem t151126_ok : checkTreeNode 11 72 12 [1,2,0,6,11,10,4,5,8,7] [] [] t151126 = true := by
  decide +kernel
def t151125 : CertTree := (.conflictDup 0 4 7 10)
theorem t151125_ok : checkTreeNode 11 72 12 [1,2,11,6,0,10,4,5,8,7] [] [] t151125 = true := by
  decide +kernel
def t151124 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151124_ok : checkTreeNode 11 72 12 [1,2,0,6,0,10,4,5,8,7] [11] [] t151124 = true := by
  decide +kernel
def t151123 : CertTree := (.conflictDup 5 7 8 10)
theorem t151123_ok : checkTreeNode 11 72 12 [1,2,0,6,10,11,4,5,8,7] [] [] t151123 = true := by
  decide +kernel
def t151122 : CertTree := (.conflictDup 0 4 7 10)
theorem t151122_ok : checkTreeNode 11 72 12 [1,2,11,6,10,0,4,5,8,7] [] [] t151122 = true := by
  decide +kernel
def t151121 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151121_ok : checkTreeNode 11 72 12 [1,2,0,6,10,0,4,5,8,7] [11] [] t151121 = true := by
  decide +kernel
def t151120 : CertTree := (.conflictDup 5 7 7 9)
theorem t151120_ok : checkTreeNode 11 72 12 [1,2,0,6,8,11,4,5,10,7] [] [] t151120 = true := by
  decide +kernel
def t151119 : CertTree := (.conflictDup 2 4 8 10)
theorem t151119_ok : checkTreeNode 11 72 12 [1,2,11,6,8,0,4,5,10,7] [] [] t151119 = true := by
  decide +kernel
def t151118 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151118_ok : checkTreeNode 11 72 12 [1,2,0,6,8,0,4,5,10,7] [11] [] t151118 = true := by
  decide +kernel
def t112563 : CertTree := (.conflictDup 4 6 7 10)
theorem t112563_ok : checkTreeNode 11 72 11 [1,2,0,0,8,10,4,5,7,6] [] [] t112563 = true := by
  decide +kernel
def t112562 : CertTree := (.conflictDup 3 5 7 10)
theorem t112562_ok : checkTreeNode 11 72 11 [1,2,0,10,8,0,4,5,7,6] [] [] t112562 = true := by
  decide +kernel
def t112561 : CertTree := (.conflictDup 0 3 8 10)
theorem t112561_ok : checkTreeNode 11 72 11 [1,2,10,0,8,0,4,5,7,6] [] [] t112561 = true := by
  decide +kernel
def t112560 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112560_ok : checkTreeNode 11 72 11 [1,2,0,0,8,0,4,5,7,6] [10] [] t112560 = true := by
  decide +kernel
def t112559 : CertTree := (.branch false t151145 [(2,t151146),(4,t151147)])
theorem t112559_ok : checkTreeNode 11 72 11 [1,2,0,8,0,10,4,5,7,6] [] [] t112559 = true := by
  dsimp only [t112559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151145_ok,t151146_ok,t151147_ok]
  decide +kernel
def t112558 : CertTree := (.conflictDup 3 5 7 10)
theorem t112558_ok : checkTreeNode 11 72 11 [1,2,0,8,10,0,4,5,7,6] [] [] t112558 = true := by
  decide +kernel
def t112557 : CertTree := (.conflictDup 0 3 8 10)
theorem t112557_ok : checkTreeNode 11 72 11 [1,2,10,8,0,0,4,5,7,6] [] [] t112557 = true := by
  decide +kernel
def t112556 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112556_ok : checkTreeNode 11 72 11 [1,2,0,8,0,0,4,5,7,6] [10] [] t112556 = true := by
  decide +kernel
def t112555 : CertTree := (.conflictDup 5 8 8 10)
theorem t112555_ok : checkTreeNode 11 72 11 [1,2,0,0,8,7,4,5,10,6] [] [] t112555 = true := by
  decide +kernel
def t112554 : CertTree := (.advance 5 7 t151144)
theorem t112554_ok : checkTreeNode 11 72 11 [1,2,0,10,8,7,4,5,0,6] [] [] t112554 = true := by
  dsimp only [t112554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151144_ok]
  decide +kernel
def t112553 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t112553_ok : checkTreeNode 11 72 11 [1,2,10,0,8,7,4,5,0,6] [] [] t112553 = true := by
  decide +kernel
def t112552 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t112552_ok : checkTreeNode 11 72 11 [1,2,0,0,8,7,4,5,0,6] [10] [] t112552 = true := by
  decide +kernel
def t112551 : CertTree := (.conflictDup 5 8 8 10)
theorem t112551_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,4,5,10,6] [] [] t112551 = true := by
  decide +kernel
def t112550 : CertTree := (.advance 5 7 t151143)
theorem t112550_ok : checkTreeNode 11 72 11 [1,2,0,8,10,7,4,5,0,6] [] [] t112550 = true := by
  dsimp only [t112550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151143_ok]
  decide +kernel
def t112549 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t112549_ok : checkTreeNode 11 72 11 [1,2,10,8,0,7,4,5,0,6] [] [] t112549 = true := by
  decide +kernel
def t112548 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112548_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,4,5,0,6] [10] [] t112548 = true := by
  decide +kernel
def t112547 : CertTree := (.conflictDup 5 7 8 10)
theorem t112547_ok : checkTreeNode 11 72 11 [1,2,0,0,7,10,4,5,8,6] [] [] t112547 = true := by
  decide +kernel
def t112546 : CertTree := (.conflictDup 3 5 6 9)
theorem t112546_ok : checkTreeNode 11 72 11 [1,2,0,10,7,0,4,5,8,6] [] [] t112546 = true := by
  decide +kernel
def t112545 : CertTree := (.conflictDup 0 3 7 9)
theorem t112545_ok : checkTreeNode 11 72 11 [1,2,10,0,7,0,4,5,8,6] [] [] t112545 = true := by
  decide +kernel
def t112544 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112544_ok : checkTreeNode 11 72 11 [1,2,0,0,7,0,4,5,8,6] [10] [] t112544 = true := by
  decide +kernel
def t112543 : CertTree := (.conflictDup 4 6 7 9)
theorem t112543_ok : checkTreeNode 11 72 11 [1,2,0,0,7,8,4,5,10,6] [] [] t112543 = true := by
  decide +kernel
def t112542 : CertTree := (.conflictDup 3 5 5 8)
theorem t112542_ok : checkTreeNode 11 72 11 [1,2,0,10,7,8,4,5,0,6] [] [] t112542 = true := by
  decide +kernel
def t112541 : CertTree := (.conflictDup 1 3 5 7)
theorem t112541_ok : checkTreeNode 11 72 11 [1,2,10,0,7,8,4,5,0,6] [] [] t112541 = true := by
  decide +kernel
def t112540 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t112540_ok : checkTreeNode 11 72 11 [1,2,0,0,7,8,4,5,0,6] [10] [] t112540 = true := by
  decide +kernel
def t112539 : CertTree := (.conflictDup 3 5 7 9)
theorem t112539_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,4,5,10,6] [] [] t112539 = true := by
  decide +kernel
def t112538 : CertTree := (.branch false t151140 [(2,t151141),(8,t151142)])
theorem t112538_ok : checkTreeNode 11 72 11 [1,2,0,8,7,10,4,5,0,6] [] [] t112538 = true := by
  dsimp only [t112538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151140_ok,t151141_ok,t151142_ok]
  decide +kernel
def t112537 : CertTree := (.dual 13 [(1,p 0x54a4a0524e4483143188),(1,p 0x2a5250292722418a)] [])
theorem t112537_ok : checkTreeNode 11 72 11 [1,2,10,8,7,0,4,5,0,6] [] [] t112537 = true := by
  decide +kernel
def t112536 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t112536_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,4,5,0,6] [10] [] t112536 = true := by
  decide +kernel
def t112535 : CertTree := (.conflictDup 5 7 8 10)
theorem t112535_ok : checkTreeNode 11 72 11 [1,2,0,7,0,10,4,5,8,6] [] [] t112535 = true := by
  decide +kernel
def t112534 : CertTree := (.conflictDup 3 5 6 9)
theorem t112534_ok : checkTreeNode 11 72 11 [1,2,0,7,10,0,4,5,8,6] [] [] t112534 = true := by
  decide +kernel
def t112533 : CertTree := (.conflictDup 1 4 7 10)
theorem t112533_ok : checkTreeNode 11 72 11 [1,2,10,7,0,0,4,5,8,6] [] [] t112533 = true := by
  decide +kernel
def t112532 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112532_ok : checkTreeNode 11 72 11 [1,2,0,7,0,0,4,5,8,6] [10] [] t112532 = true := by
  decide +kernel
def t112531 : CertTree := (.branch false t151137 [(2,t151138),(4,t151139)])
theorem t112531_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,4,5,10,6] [] [] t112531 = true := by
  dsimp only [t112531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151137_ok,t151138_ok,t151139_ok]
  decide +kernel
def t112530 : CertTree := (.conflictDup 3 5 5 8)
theorem t112530_ok : checkTreeNode 11 72 11 [1,2,0,7,10,8,4,5,0,6] [] [] t112530 = true := by
  decide +kernel
def t112529 : CertTree := (.conflictDup 2 4 5 8)
theorem t112529_ok : checkTreeNode 11 72 11 [1,2,10,7,0,8,4,5,0,6] [] [] t112529 = true := by
  decide +kernel
def t112528 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112528_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,4,5,0,6] [10] [] t112528 = true := by
  decide +kernel
def t112527 : CertTree := (.conflictDup 3 5 7 9)
theorem t112527_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,4,5,10,6] [] [] t112527 = true := by
  decide +kernel
def t112526 : CertTree := (.branch false t151134 [(2,t151135),(8,t151136)])
theorem t112526_ok : checkTreeNode 11 72 11 [1,2,0,7,8,10,4,5,0,6] [] [] t112526 = true := by
  dsimp only [t112526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151134_ok,t151135_ok,t151136_ok]
  decide +kernel
def t112525 : CertTree := (.dual 13 [(1,p 0x54a4a0524e4483143188),(1,p 0x2a5250292722418a)] [])
theorem t112525_ok : checkTreeNode 11 72 11 [1,2,10,7,8,0,4,5,0,6] [] [] t112525 = true := by
  decide +kernel
def t112524 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t112524_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,4,5,0,6] [10] [] t112524 = true := by
  decide +kernel
def t112523 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t112523_ok : checkTreeNode 11 72 11 [1,2,0,8,0,10,4,5,6,7] [] [] t112523 = true := by
  decide +kernel
def t112522 : CertTree := (.conflictDup 3 5 7 10)
theorem t112522_ok : checkTreeNode 11 72 11 [1,2,0,8,10,0,4,5,6,7] [] [] t112522 = true := by
  decide +kernel
def t112521 : CertTree := (.conflictDup 0 3 8 10)
theorem t112521_ok : checkTreeNode 11 72 11 [1,2,10,8,0,0,4,5,6,7] [] [] t112521 = true := by
  decide +kernel
def t112520 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112520_ok : checkTreeNode 11 72 11 [1,2,0,8,0,0,4,5,6,7] [10] [] t112520 = true := by
  decide +kernel
def t112519 : CertTree := (.conflictDup 5 7 8 10)
theorem t112519_ok : checkTreeNode 11 72 11 [1,2,0,0,7,10,4,5,6,8] [] [] t112519 = true := by
  decide +kernel
def t112518 : CertTree := (.advance 7 9 t151133)
theorem t112518_ok : checkTreeNode 11 72 11 [1,2,0,10,7,0,4,5,6,8] [] [] t112518 = true := by
  dsimp only [t112518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151133_ok]
  decide +kernel
def t112517 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t112517_ok : checkTreeNode 11 72 11 [1,2,10,0,7,0,4,5,6,8] [] [] t112517 = true := by
  decide +kernel
def t112516 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112516_ok : checkTreeNode 11 72 11 [1,2,0,0,7,0,4,5,6,8] [10] [] t112516 = true := by
  decide +kernel
def t112515 : CertTree := (.conflictDup 4 7 7 10)
theorem t112515_ok : checkTreeNode 11 72 11 [1,2,0,0,6,10,4,5,8,7] [] [] t112515 = true := by
  decide +kernel
def t112514 : CertTree := (.branch false t151130 [(2,t151131),(5,t151132)])
theorem t112514_ok : checkTreeNode 11 72 11 [1,2,0,10,6,0,4,5,8,7] [] [] t112514 = true := by
  dsimp only [t112514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151130_ok,t151131_ok,t151132_ok]
  decide +kernel
def t112513 : CertTree := (.conflictDup 0 3 7 9)
theorem t112513_ok : checkTreeNode 11 72 11 [1,2,10,0,6,0,4,5,8,7] [] [] t112513 = true := by
  decide +kernel
def t112512 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112512_ok : checkTreeNode 11 72 11 [1,2,0,0,6,0,4,5,8,7] [10] [] t112512 = true := by
  decide +kernel
def t112511 : CertTree := (.branch false t151127 [(2,t151128),(5,t151129)])
theorem t112511_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,4,5,10,7] [] [] t112511 = true := by
  dsimp only [t112511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151127_ok,t151128_ok,t151129_ok]
  decide +kernel
def t112510 : CertTree := (.conflictDup 3 5 5 7)
theorem t112510_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,4,5,0,7] [] [] t112510 = true := by
  decide +kernel
def t112509 : CertTree := (.dual 13 [(1,p 0x54a4a0524e4483143188),(1,p 0x2a5250292722418a)] [])
theorem t112509_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,4,5,0,7] [] [] t112509 = true := by
  decide +kernel
def t112508 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t112508_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,4,5,0,7] [10] [] t112508 = true := by
  decide +kernel
def t112507 : CertTree := (.conflictDup 4 7 7 10)
theorem t112507_ok : checkTreeNode 11 72 11 [1,2,0,0,6,10,4,5,7,8] [] [] t112507 = true := by
  decide +kernel
def t112506 : CertTree := (.conflictDup 3 5 6 9)
theorem t112506_ok : checkTreeNode 11 72 11 [1,2,0,10,6,0,4,5,7,8] [] [] t112506 = true := by
  decide +kernel
def t112505 : CertTree := (.conflictDup 1 3 7 9)
theorem t112505_ok : checkTreeNode 11 72 11 [1,2,10,0,6,0,4,5,7,8] [] [] t112505 = true := by
  decide +kernel
def t112504 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112504_ok : checkTreeNode 11 72 11 [1,2,0,0,6,0,4,5,7,8] [10] [] t112504 = true := by
  decide +kernel
def t112503 : CertTree := (.branch false t151124 [(2,t151125),(4,t151126)])
theorem t112503_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,4,5,8,7] [] [] t112503 = true := by
  dsimp only [t112503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151124_ok,t151125_ok,t151126_ok]
  decide +kernel
def t112502 : CertTree := (.branch false t151121 [(2,t151122),(5,t151123)])
theorem t112502_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,4,5,8,7] [] [] t112502 = true := by
  dsimp only [t112502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151121_ok,t151122_ok,t151123_ok]
  decide +kernel
def t112501 : CertTree := (.conflictDup 0 3 7 9)
theorem t112501_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,4,5,8,7] [] [] t112501 = true := by
  decide +kernel
def t112500 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112500_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,4,5,8,7] [10] [] t112500 = true := by
  decide +kernel
def t112499 : CertTree := (.conflictDup 5 8 8 10)
theorem t112499_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,4,5,10,7] [] [] t112499 = true := by
  decide +kernel
def t112498 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t112498_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,4,5,0,7] [] [] t112498 = true := by
  decide +kernel
def t112497 : CertTree := (.conflictDup 1 3 5 7)
theorem t112497_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,4,5,0,7] [] [] t112497 = true := by
  decide +kernel
def t112496 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t112496_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,4,5,0,7] [10] [] t112496 = true := by
  decide +kernel
def t112495 : CertTree := (.branch false t151118 [(2,t151119),(5,t151120)])
theorem t112495_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,4,5,10,7] [] [] t112495 = true := by
  dsimp only [t112495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151118_ok,t151119_ok,t151120_ok]
  decide +kernel
def t112494 : CertTree := (.conflictDup 3 5 5 7)
theorem t112494_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,4,5,0,7] [] [] t112494 = true := by
  decide +kernel
def t112493 : CertTree := (.dual 10001 [(270,p 0xa94940a49c88e62873103186),(1081,p 0x54a4a0524e4473143188),(271,p 0x52523c73143188)] [])
theorem t112493_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,4,5,0,7] [] [] t112493 = true := by
  decide +kernel
def t112492 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t112492_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,4,5,0,7] [10] [] t112492 = true := by
  decide +kernel
def t112491 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t112491_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,4,5,7,8] [] [] t112491 = true := by
  decide +kernel
def t112490 : CertTree := (.conflictDup 3 5 6 9)
theorem t112490_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,4,5,7,8] [] [] t112490 = true := by
  decide +kernel
def t112489 : CertTree := (.conflictDup 1 3 7 9)
theorem t112489_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,4,5,7,8] [] [] t112489 = true := by
  decide +kernel
def t112488 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t112488_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,4,5,7,8] [10] [] t112488 = true := by
  decide +kernel
def t73203 : CertTree := (.branch false t112560 [(2,t112561),(3,t112562),(5,t112563)])
theorem t73203_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,4,5,7,6] [] [] t73203 = true := by
  dsimp only [t73203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112560_ok,t112561_ok,t112562_ok,t112563_ok]
  decide +kernel
def t73202 : CertTree := (.branch false t112556 [(2,t112557),(4,t112558),(5,t112559)])
theorem t73202_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,4,5,7,6] [] [] t73202 = true := by
  dsimp only [t73202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112556_ok,t112557_ok,t112558_ok,t112559_ok]
  decide +kernel
def t73201 : CertTree := (.branch false t112552 [(2,t112553),(3,t112554),(8,t112555)])
theorem t73201_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,4,5,0,6] [] [] t73201 = true := by
  dsimp only [t73201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112552_ok,t112553_ok,t112554_ok,t112555_ok]
  decide +kernel
def t73200 : CertTree := (.branch false t112548 [(2,t112549),(4,t112550),(8,t112551)])
theorem t73200_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,4,5,0,6] [] [] t73200 = true := by
  dsimp only [t73200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112548_ok,t112549_ok,t112550_ok,t112551_ok]
  decide +kernel
def t73199 : CertTree := (.branch false t112544 [(2,t112545),(3,t112546),(5,t112547)])
theorem t73199_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,4,5,8,6] [] [] t73199 = true := by
  dsimp only [t73199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112544_ok,t112545_ok,t112546_ok,t112547_ok]
  decide +kernel
def t73198 : CertTree := (.branch false t112540 [(2,t112541),(3,t112542),(8,t112543)])
theorem t73198_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,4,5,0,6] [] [] t73198 = true := by
  dsimp only [t73198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112540_ok,t112541_ok,t112542_ok,t112543_ok]
  decide +kernel
def t73197 : CertTree := (.branch false t112536 [(2,t112537),(5,t112538),(8,t112539)])
theorem t73197_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,4,5,0,6] [] [] t73197 = true := by
  dsimp only [t73197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112536_ok,t112537_ok,t112538_ok,t112539_ok]
  decide +kernel
def t73196 : CertTree := (.branch false t112532 [(2,t112533),(4,t112534),(5,t112535)])
theorem t73196_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,4,5,8,6] [] [] t73196 = true := by
  dsimp only [t73196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112532_ok,t112533_ok,t112534_ok,t112535_ok]
  decide +kernel
def t73195 : CertTree := (.branch false t112528 [(2,t112529),(4,t112530),(8,t112531)])
theorem t73195_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,4,5,0,6] [] [] t73195 = true := by
  dsimp only [t73195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112528_ok,t112529_ok,t112530_ok,t112531_ok]
  decide +kernel
def t73194 : CertTree := (.branch false t112524 [(2,t112525),(5,t112526),(8,t112527)])
theorem t73194_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,4,5,0,6] [] [] t73194 = true := by
  dsimp only [t73194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112524_ok,t112525_ok,t112526_ok,t112527_ok]
  decide +kernel
def t73193 : CertTree := (.branch false t112520 [(2,t112521),(4,t112522),(5,t112523)])
theorem t73193_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,4,5,6,7] [] [] t73193 = true := by
  dsimp only [t73193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112520_ok,t112521_ok,t112522_ok,t112523_ok]
  decide +kernel
def t73192 : CertTree := (.branch false t112516 [(2,t112517),(3,t112518),(5,t112519)])
theorem t73192_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,4,5,6,8] [] [] t73192 = true := by
  dsimp only [t73192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112516_ok,t112517_ok,t112518_ok,t112519_ok]
  decide +kernel
def t73191 : CertTree := (.branch false t112512 [(2,t112513),(3,t112514),(5,t112515)])
theorem t73191_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,4,5,8,7] [] [] t73191 = true := by
  dsimp only [t73191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112512_ok,t112513_ok,t112514_ok,t112515_ok]
  decide +kernel
def t73190 : CertTree := (.branch false t112508 [(2,t112509),(5,t112510),(8,t112511)])
theorem t73190_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,4,5,0,7] [] [] t73190 = true := by
  dsimp only [t73190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112508_ok,t112509_ok,t112510_ok,t112511_ok]
  decide +kernel
def t73189 : CertTree := (.branch false t112504 [(2,t112505),(3,t112506),(5,t112507)])
theorem t73189_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,4,5,7,8] [] [] t73189 = true := by
  dsimp only [t73189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112504_ok,t112505_ok,t112506_ok,t112507_ok]
  decide +kernel
def t73188 : CertTree := (.branch false t112500 [(2,t112501),(4,t112502),(5,t112503)])
theorem t73188_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,4,5,8,7] [] [] t73188 = true := by
  dsimp only [t73188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112500_ok,t112501_ok,t112502_ok,t112503_ok]
  decide +kernel
def t73187 : CertTree := (.branch false t112496 [(2,t112497),(4,t112498),(8,t112499)])
theorem t73187_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,4,5,0,7] [] [] t73187 = true := by
  dsimp only [t73187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112496_ok,t112497_ok,t112498_ok,t112499_ok]
  decide +kernel
def t73186 : CertTree := (.branch false t112492 [(2,t112493),(5,t112494),(8,t112495)])
theorem t73186_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,4,5,0,7] [] [] t73186 = true := by
  dsimp only [t73186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112492_ok,t112493_ok,t112494_ok,t112495_ok]
  decide +kernel
def t73185 : CertTree := (.branch false t112488 [(2,t112489),(4,t112490),(5,t112491)])
theorem t73185_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,4,5,7,8] [] [] t73185 = true := by
  dsimp only [t73185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112488_ok,t112489_ok,t112490_ok,t112491_ok]
  decide +kernel
def t40883 : CertTree := (.conflictDup 5 7 7 9)
theorem t40883_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,4,5,7,6] [] [] t40883 = true := by
  decide +kernel
def t40882 : CertTree := (.advance 6 8 t73203)
theorem t40882_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,4,5,7,6] [] [] t40882 = true := by
  dsimp only [t40882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73203_ok]
  decide +kernel
def t40881 : CertTree := (.advance 6 8 t73202)
theorem t40881_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,4,5,7,6] [] [] t40881 = true := by
  dsimp only [t40881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73202_ok]
  decide +kernel
def t40880 : CertTree := (.dual 10000 [(294,p 0x79e58a41852082102),(1471,p 0x3cf2c420c2104),(588,p 0x3cd24420c2104),(294,p 0x6962108),(882,p 0x1a294a)] [])
theorem t40880_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,4,5,7,6] [] [] t40880 = true := by
  decide +kernel
def t40879 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t40879_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,4,5,7,6] [8] [] t40879 = true := by
  decide +kernel
def t40878 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t40878_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,4,5,8,6] [] [] t40878 = true := by
  decide +kernel
def t40877 : CertTree := (.advance 6 8 t73201)
theorem t40877_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,4,5,0,6] [] [] t40877 = true := by
  dsimp only [t40877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73201_ok]
  decide +kernel
def t40876 : CertTree := (.advance 6 8 t73200)
theorem t40876_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,4,5,0,6] [] [] t40876 = true := by
  dsimp only [t40876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73200_ok]
  decide +kernel
def t40875 : CertTree := (.conflictDup 0 3 5 7)
theorem t40875_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,4,5,0,6] [] [] t40875 = true := by
  decide +kernel
def t40874 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t40874_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,4,5,0,6] [8] [] t40874 = true := by
  decide +kernel
def t40873 : CertTree := (.advance 6 8 t73199)
theorem t40873_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,5,8,6] [] [] t40873 = true := by
  dsimp only [t40873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73199_ok]
  decide +kernel
def t40872 : CertTree := (.advance 6 8 t73198)
theorem t40872_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,4,5,0,6] [] [] t40872 = true := by
  dsimp only [t40872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73198_ok]
  decide +kernel
def t40871 : CertTree := (.advance 6 8 t73197)
theorem t40871_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,4,5,0,6] [] [] t40871 = true := by
  dsimp only [t40871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73197_ok]
  decide +kernel
def t40870 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t40870_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,4,5,0,6] [] [] t40870 = true := by
  decide +kernel
def t40869 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t40869_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,5,0,6] [8] [] t40869 = true := by
  decide +kernel
def t40868 : CertTree := (.advance 6 8 t73196)
theorem t40868_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,5,8,6] [] [] t40868 = true := by
  dsimp only [t40868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73196_ok]
  decide +kernel
def t40867 : CertTree := (.advance 6 8 t73195)
theorem t40867_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,4,5,0,6] [] [] t40867 = true := by
  dsimp only [t40867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73195_ok]
  decide +kernel
def t40866 : CertTree := (.advance 6 8 t73194)
theorem t40866_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,4,5,0,6] [] [] t40866 = true := by
  dsimp only [t40866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73194_ok]
  decide +kernel
def t40865 : CertTree := (.dual 4 [(1,p 0xa92940949c8962948),(1,p 0x1a294a)] [])
theorem t40865_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,4,5,0,6] [] [] t40865 = true := by
  decide +kernel
def t40864 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t40864_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,5,0,6] [8] [] t40864 = true := by
  decide +kernel
def t40863 : CertTree := (.dual 10 [(1,p 0x3cd2c418820c2),(1,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t40863_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,4,5,6,7] [] [] t40863 = true := by
  decide +kernel
def t40862 : CertTree := (.dual 10000 [(1667,p 0x88c628b1c318818c2),(1666,p 0xe630b1c318818c2),(3334,p 0x2108)] [])
theorem t40862_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,4,5,6,7] [] [] t40862 = true := by
  decide +kernel
def t40861 : CertTree := (.advance 6 8 t73193)
theorem t40861_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,4,5,6,7] [] [] t40861 = true := by
  dsimp only [t40861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73193_ok]
  decide +kernel
def t40860 : CertTree := (.conflictDup 0 3 7 9)
theorem t40860_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,4,5,6,7] [] [] t40860 = true := by
  decide +kernel
def t40859 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t40859_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,4,5,6,7] [8] [] t40859 = true := by
  decide +kernel
def t40858 : CertTree := (.advance 6 8 t73192)
theorem t40858_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,5,6,8] [] [] t40858 = true := by
  dsimp only [t40858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73192_ok]
  decide +kernel
def t40857 : CertTree := (.conflictDup 4 6 6 9)
theorem t40857_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,4,5,6,0] [] [] t40857 = true := by
  decide +kernel
def t40856 : CertTree := (.conflictDup 3 5 6 9)
theorem t40856_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,4,5,6,0] [] [] t40856 = true := by
  decide +kernel
def t40855 : CertTree := (.conflictDup 0 3 7 9)
theorem t40855_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,4,5,6,0] [] [] t40855 = true := by
  decide +kernel
def t40854 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40854_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,5,6,0] [8] [] t40854 = true := by
  decide +kernel
def t40853 : CertTree := (.advance 6 8 t73191)
theorem t40853_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,5,8,7] [] [] t40853 = true := by
  dsimp only [t40853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73191_ok]
  decide +kernel
def t40852 : CertTree := (.dual 10003 [(667,p 0x54a4a0524e29261292912c518828c2),(1333,p 0xa92940b1c318818c2)] [])
theorem t40852_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,4,5,0,7] [] [] t40852 = true := by
  decide +kernel
def t40851 : CertTree := (.advance 6 8 t73190)
theorem t40851_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,4,5,0,7] [] [] t40851 = true := by
  dsimp only [t40851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73190_ok]
  decide +kernel
def t40850 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44831458a41852082902),(2,p 0x94a4318c)] [])
theorem t40850_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,4,5,0,7] [] [] t40850 = true := by
  decide +kernel
def t40849 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t40849_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,5,0,7] [8] [] t40849 = true := by
  decide +kernel
def t40848 : CertTree := (.advance 6 8 t73189)
theorem t40848_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,5,7,8] [] [] t40848 = true := by
  dsimp only [t40848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73189_ok]
  decide +kernel
def t40847 : CertTree := (.conflictDup 5 7 7 9)
theorem t40847_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,4,5,7,0] [] [] t40847 = true := by
  decide +kernel
def t40846 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t40846_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,4,5,7,0] [] [] t40846 = true := by
  decide +kernel
def t40845 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e54831478c41852082902),(2,p 0xa94a48a520528e44731468a41842082102),(2,p 0x54a52452903c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40845_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,4,5,7,0] [] [] t40845 = true := by
  decide +kernel
def t40844 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40844_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,4,5,7,0] [8] [] t40844 = true := by
  decide +kernel
def t40843 : CertTree := (.advance 6 8 t73188)
theorem t40843_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,5,8,7] [] [] t40843 = true := by
  dsimp only [t40843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73188_ok]
  decide +kernel
def t40842 : CertTree := (.advance 6 8 t73187)
theorem t40842_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,4,5,0,7] [] [] t40842 = true := by
  dsimp only [t40842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73187_ok]
  decide +kernel
def t40841 : CertTree := (.advance 6 8 t73186)
theorem t40841_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,4,5,0,7] [] [] t40841 = true := by
  dsimp only [t40841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73186_ok]
  decide +kernel
def t40840 : CertTree := (.dual 16 [(2,p 0x2a525029272278a520528c2944),(1,p 0x29291e394a),(1,p 0x29291e294a)] [])
theorem t40840_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,4,5,0,7] [] [] t40840 = true := by
  decide +kernel
def t40839 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t40839_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,5,0,7] [8] [] t40839 = true := by
  decide +kernel
def t40838 : CertTree := (.advance 6 8 t73185)
theorem t40838_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,5,7,8] [] [] t40838 = true := by
  dsimp only [t40838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73185_ok]
  decide +kernel
def t40837 : CertTree := (.conflictDup 5 7 7 9)
theorem t40837_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,4,5,7,0] [] [] t40837 = true := by
  decide +kernel
def t40836 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t40836_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,4,5,7,0] [] [] t40836 = true := by
  decide +kernel
def t40835 : CertTree := (.conflictDup 1 4 6 9)
theorem t40835_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,4,5,7,0] [] [] t40835 = true := by
  decide +kernel
def t40834 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t40834_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,4,5,7,0] [8] [] t40834 = true := by
  decide +kernel
def t19625 : CertTree := (.branch false t40879 [(2,t40880),(3,t40881),(4,t40882),(5,t40883)])
theorem t19625_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,5,7,6] [] [] t19625 = true := by
  dsimp only [t19625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40879_ok,t40880_ok,t40881_ok,t40882_ok,t40883_ok]
  decide +kernel
def t19624 : CertTree := (.branch false t40874 [(2,t40875),(3,t40876),(4,t40877),(8,t40878)])
theorem t19624_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,4,5,0,6] [] [] t19624 = true := by
  dsimp only [t19624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40874_ok,t40875_ok,t40876_ok,t40877_ok,t40878_ok]
  decide +kernel
def t19623 : CertTree := (.branch false t40869 [(2,t40870),(3,t40871),(5,t40872),(8,t40873)])
theorem t19623_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,4,5,0,6] [] [] t19623 = true := by
  dsimp only [t19623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40869_ok,t40870_ok,t40871_ok,t40872_ok,t40873_ok]
  decide +kernel
def t19622 : CertTree := (.branch false t40864 [(2,t40865),(4,t40866),(5,t40867),(8,t40868)])
theorem t19622_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,4,5,0,6] [] [] t19622 = true := by
  dsimp only [t19622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40864_ok,t40865_ok,t40866_ok,t40867_ok,t40868_ok]
  decide +kernel
def t19621 : CertTree := (.conflictDup 1 3 6 8)
theorem t19621_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,4,5,0,6] [] [] t19621 = true := by
  decide +kernel
def t19620 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t19620_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,5,0,6] [7] [] t19620 = true := by
  decide +kernel
def t19619 : CertTree := (.branch false t40859 [(2,t40860),(3,t40861),(4,t40862),(5,t40863)])
theorem t19619_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,5,6,7] [] [] t19619 = true := by
  dsimp only [t19619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40859_ok,t40860_ok,t40861_ok,t40862_ok,t40863_ok]
  decide +kernel
def t19618 : CertTree := (.conflictDup 5 7 7 9)
theorem t19618_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,4,5,6,0] [] [] t19618 = true := by
  decide +kernel
def t19617 : CertTree := (.branch false t40854 [(2,t40855),(3,t40856),(5,t40857),(9,t40858)])
theorem t19617_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,4,5,6,0] [] [] t19617 = true := by
  dsimp only [t19617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40854_ok,t40855_ok,t40856_ok,t40857_ok,t40858_ok]
  decide +kernel
def t19616 : CertTree := (.dual 10002 [(833,p 0x15294914a40a51c99e314824418820c2),(834,p 0x15294914a40a51c89e294824418820c2),(2500,p 0xa528294a)] [])
theorem t19616_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,4,5,6,0] [] [] t19616 = true := by
  decide +kernel
def t19615 : CertTree := (.conflictDup 1 3 6 8)
theorem t19615_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,4,5,6,0] [] [] t19615 = true := by
  decide +kernel
def t19614 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f34518828c2),(2,p 0x2a5292294814a3913cd2c418820c2),(2,p 0x15294914a40f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t19614_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,5,6,0] [7] [] t19614 = true := by
  decide +kernel
def t19613 : CertTree := (.branch false t40849 [(2,t40850),(3,t40851),(5,t40852),(8,t40853)])
theorem t19613_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,4,5,0,7] [] [] t19613 = true := by
  dsimp only [t19613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40849_ok,t40850_ok,t40851_ok,t40852_ok,t40853_ok]
  decide +kernel
def t19612 : CertTree := (.branch false t40844 [(2,t40845),(3,t40846),(5,t40847),(9,t40848)])
theorem t19612_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,4,5,7,0] [] [] t19612 = true := by
  dsimp only [t19612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40844_ok,t40845_ok,t40846_ok,t40847_ok,t40848_ok]
  decide +kernel
def t19611 : CertTree := (.dual 10002 [(244,p 0x1554a4a0524e292612929134518828c2),(244,p 0xaaa5250292714930f34518828c2),(244,p 0xaaa5250292714930f2c518828c2),(975,p 0x2aa94940b1c318818c2)] [])
theorem t19611_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,4,5,0,0] [] [] t19611 = true := by
  decide +kernel
def t19610 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19610_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,4,5,0,0] [] [] t19610 = true := by
  decide +kernel
def t19609 : CertTree := (.conflictDup 1 3 6 8)
theorem t19609_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,4,5,0,0] [] [] t19609 = true := by
  decide +kernel
def t19608 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t19608_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,4,5,0,0] [7] [] t19608 = true := by
  decide +kernel
def t19607 : CertTree := (.branch false t40839 [(2,t40840),(4,t40841),(5,t40842),(8,t40843)])
theorem t19607_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,4,5,0,7] [] [] t19607 = true := by
  dsimp only [t19607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40839_ok,t40840_ok,t40841_ok,t40842_ok,t40843_ok]
  decide +kernel
def t19606 : CertTree := (.branch false t40834 [(2,t40835),(4,t40836),(5,t40837),(9,t40838)])
theorem t19606_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,4,5,7,0] [] [] t19606 = true := by
  dsimp only [t19606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40834_ok,t40835_ok,t40836_ok,t40837_ok,t40838_ok]
  decide +kernel
def t19605 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t19605_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,4,5,0,0] [] [] t19605 = true := by
  decide +kernel
def t19604 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19604_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,4,5,0,0] [] [] t19604 = true := by
  decide +kernel
def t19603 : CertTree := (.conflictDup 1 3 6 8)
theorem t19603_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,4,5,0,0] [] [] t19603 = true := by
  decide +kernel
def t19602 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t19602_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,4,5,0,0] [7] [] t19602 = true := by
  decide +kernel
def t7072 : CertTree := (.branch false t19620 [(2,t19621),(3,t19622),(4,t19623),(5,t19624),(8,t19625)])
theorem t7072_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,4,5,0,6] [] [] t7072 = true := by
  dsimp only [t7072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19620_ok,t19621_ok,t19622_ok,t19623_ok,t19624_ok,t19625_ok]
  decide +kernel
def t7071 : CertTree := (.branch false t19614 [(2,t19615),(3,t19616),(4,t19617),(5,t19618),(9,t19619)])
theorem t7071_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,4,5,6,0] [] [] t7071 = true := by
  dsimp only [t7071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19614_ok,t19615_ok,t19616_ok,t19617_ok,t19618_ok,t19619_ok]
  decide +kernel
def t7070 : CertTree := (.dual 6 [(1,p 0x2aa94940949c4a4c44d24418820c2)] [])
theorem t7070_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,4,5,0,0] [] [] t7070 = true := by
  decide +kernel
def t7069 : CertTree := (.branch false t19608 [(2,t19609),(3,t19610),(5,t19611),(8,t19612),(9,t19613)])
theorem t7069_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,4,5,0,0] [] [] t7069 = true := by
  dsimp only [t7069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19608_ok,t19609_ok,t19610_ok,t19611_ok,t19612_ok,t19613_ok]
  decide +kernel
def t7068 : CertTree := (.branch false t19602 [(2,t19603),(4,t19604),(5,t19605),(8,t19606),(9,t19607)])
theorem t7068_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,4,5,0,0] [] [] t7068 = true := by
  dsimp only [t7068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19602_ok,t19603_ok,t19604_ok,t19605_ok,t19606_ok,t19607_ok]
  decide +kernel
def t7067 : CertTree := (.conflictDup 0 3 6 8)
theorem t7067_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,4,5,0,0] [] [] t7067 = true := by
  decide +kernel
def t7066 : CertTree := (.dual 30 [(1,p 0x555292814939544f34518828c2),(2,p 0x55529281493913cd2c418820c2),(2,p 0x2aa94940f34b1c318818c2),(1,p 0x54a4a46962108),(9,p 0x5294)] [])
theorem t7066_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,4,5,0,0] [6] [] t7066 = true := by
  decide +kernel
def t2008 : CertTree := (.dual 10002 [(1429,p 0x55529282689a58a41842082102),(1428,p 0x5532528226962108),(2857,p 0x294a1a294a),(1429,p 0x5294)] [])
theorem t2008_ok : checkTreeNode 11 72 6 [1,2,5,0,0,0,0,4,0,0] [] [] t2008 = true := by
  decide +kernel
def t2007 : CertTree := (.dual 30 [(1,p 0xaaa525055544f34518828c2),(2,p 0xaaa52505513cd2c418820c2),(2,p 0xaaa52503cf34b1c318818c2),(1,p 0x1529291e6962108),(9,p 0x5294)] [])
theorem t2007_ok : checkTreeNode 11 72 6 [1,2,0,0,0,0,0,4,0,0] [5] [] t2007 = true := by
  decide +kernel
def t2004 : CertTree := (.branch false t7066 [(2,t7067),(3,t7068),(4,t7069),(5,t7070),(8,t7071),(9,t7072)])
theorem t2004_ok : checkTreeNode 11 72 6 [1,2,0,0,0,0,4,5,0,0] [] [] t2004 = true := by
  dsimp only [t2004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7066_ok,t7067_ok,t7068_ok,t7069_ok,t7070_ok,t7071_ok,t7072_ok]
  decide +kernel
end Pure11L72
