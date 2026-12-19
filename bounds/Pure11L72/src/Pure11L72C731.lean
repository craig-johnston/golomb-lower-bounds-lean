import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222406 : CertTree := (.conflictDup 0 3 6 8)
theorem t222406_ok : checkTreeNode 11 72 15 [1,3,14,5,11,8,12,6,7,2] [10] [] t222406 = true := by
  decide +kernel
def t222405 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222405_ok : checkTreeNode 11 72 15 [1,3,0,5,11,8,12,6,7,2] [14,10] [] t222405 = true := by
  decide +kernel
def t222404 : CertTree := (.conflictDup 2 4 7 10)
theorem t222404_ok : checkTreeNode 11 72 15 [1,3,14,5,7,8,10,6,11,2] [9] [] t222404 = true := by
  decide +kernel
def t222403 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222403_ok : checkTreeNode 11 72 15 [1,3,0,5,7,8,10,6,11,2] [14,9] [] t222403 = true := by
  decide +kernel
def t212261 : CertTree := (.branch false t222405 [(2,t222406)])
theorem t212261_ok : checkTreeNode 11 72 14 [1,3,0,5,11,8,12,6,7,2] [10] [] t212261 = true := by
  dsimp only [t212261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222405_ok,t222406_ok]
  decide +kernel
def t212260 : CertTree := (.conflictDup 3 6 6 10)
theorem t212260_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,9,6,8,2] [11] [] t212260 = true := by
  decide +kernel
def t212259 : CertTree := (.conflictDup 1 3 7 10)
theorem t212259_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,9,6,8,2] [11] [] t212259 = true := by
  decide +kernel
def t212258 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212258_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,9,6,8,2] [13,11] [] t212258 = true := by
  decide +kernel
def t212257 : CertTree := (.conflictDup 3 6 6 10)
theorem t212257_ok : checkTreeNode 11 72 14 [1,3,0,5,7,13,8,6,9,2] [10] [] t212257 = true := by
  decide +kernel
def t212256 : CertTree := (.conflictDup 0 3 7 10)
theorem t212256_ok : checkTreeNode 11 72 14 [1,3,13,5,7,0,8,6,9,2] [10] [] t212256 = true := by
  decide +kernel
def t212255 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212255_ok : checkTreeNode 11 72 14 [1,3,0,5,7,0,8,6,9,2] [13,10] [] t212255 = true := by
  decide +kernel
def t212254 : CertTree := (.branch false t222403 [(2,t222404)])
theorem t212254_ok : checkTreeNode 11 72 14 [1,3,0,5,7,8,10,6,11,2] [9] [] t212254 = true := by
  dsimp only [t212254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222403_ok,t222404_ok]
  decide +kernel
def t192385 : CertTree := (.advance 7 9 t212261)
theorem t192385_ok : checkTreeNode 11 72 13 [1,3,0,5,11,8,12,6,7,2] [10] [] t192385 = true := by
  dsimp only [t192385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212261_ok]
  decide +kernel
def t192384 : CertTree := (.conflictDup 1 3 7 10)
theorem t192384_ok : checkTreeNode 11 72 13 [1,3,12,5,11,8,0,6,7,2] [10] [] t192384 = true := by
  decide +kernel
def t192383 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192383_ok : checkTreeNode 11 72 13 [1,3,0,5,11,8,0,6,7,2] [12,10] [] t192383 = true := by
  decide +kernel
def t192382 : CertTree := (.branch false t212258 [(2,t212259),(5,t212260)])
theorem t192382_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,9,6,8,2] [11] [] t192382 = true := by
  dsimp only [t192382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212258_ok,t212259_ok,t212260_ok]
  decide +kernel
def t192381 : CertTree := (.branch false t212255 [(2,t212256),(5,t212257)])
theorem t192381_ok : checkTreeNode 11 72 13 [1,3,0,5,7,0,8,6,9,2] [10] [] t192381 = true := by
  dsimp only [t192381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212255_ok,t212256_ok,t212257_ok]
  decide +kernel
def t192380 : CertTree := (.advance 8 10 t212254)
theorem t192380_ok : checkTreeNode 11 72 13 [1,3,0,5,7,8,10,6,11,2] [9] [] t192380 = true := by
  dsimp only [t192380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212254_ok]
  decide +kernel
def t163152 : CertTree := (.conflictDup 4 6 6 9)
theorem t163152_ok : checkTreeNode 11 72 12 [1,3,0,5,11,10,8,6,7,2] [] [] t163152 = true := by
  decide +kernel
def t163151 : CertTree := (.conflictDup 0 3 7 10)
theorem t163151_ok : checkTreeNode 11 72 12 [1,3,11,5,0,10,8,6,7,2] [] [] t163151 = true := by
  decide +kernel
def t163150 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t163150_ok : checkTreeNode 11 72 12 [1,3,0,5,0,10,8,6,7,2] [11] [] t163150 = true := by
  decide +kernel
def t163149 : CertTree := (.conflictDup 3 5 6 8)
theorem t163149_ok : checkTreeNode 11 72 12 [1,3,0,5,11,8,10,6,7,2] [] [] t163149 = true := by
  decide +kernel
def t163148 : CertTree := (.conflictDup 0 3 7 10)
theorem t163148_ok : checkTreeNode 11 72 12 [1,3,11,5,0,8,10,6,7,2] [] [] t163148 = true := by
  decide +kernel
def t163147 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t163147_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,10,6,7,2] [11] [] t163147 = true := by
  decide +kernel
def t163146 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t163146_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,11,6,7,2] [10] [] t163146 = true := by
  decide +kernel
def t163145 : CertTree := (.branch false t192383 [(2,t192384),(6,t192385)])
theorem t163145_ok : checkTreeNode 11 72 12 [1,3,0,5,11,8,0,6,7,2] [10] [] t163145 = true := by
  dsimp only [t163145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192383_ok,t192384_ok,t192385_ok]
  decide +kernel
def t163144 : CertTree := (.conflictDup 0 3 7 10)
theorem t163144_ok : checkTreeNode 11 72 12 [1,3,11,5,0,8,0,6,7,2] [10] [] t163144 = true := by
  decide +kernel
def t163143 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163143_ok : checkTreeNode 11 72 12 [1,3,0,5,0,8,0,6,7,2] [11,10] [] t163143 = true := by
  decide +kernel
def t163142 : CertTree := (.conflictDup 2 4 7 9)
theorem t163142_ok : checkTreeNode 11 72 12 [1,3,11,5,9,8,7,6,10,2] [] [] t163142 = true := by
  decide +kernel
def t163141 : CertTree := (.dual 10002 [(1429,p 0x24418820c2),(1428,p 0x18c6)] [])
theorem t163141_ok : checkTreeNode 11 72 12 [1,3,0,5,9,8,7,6,10,2] [11] [] t163141 = true := by
  decide +kernel
def t163140 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t163140_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,11,6,8,2] [9] [] t163140 = true := by
  decide +kernel
def t163139 : CertTree := (.conflictDup 3 5 7 10)
theorem t163139_ok : checkTreeNode 11 72 12 [1,3,0,5,11,7,0,6,8,2] [9] [] t163139 = true := by
  decide +kernel
def t163138 : CertTree := (.conflictDup 2 4 7 10)
theorem t163138_ok : checkTreeNode 11 72 12 [1,3,11,5,0,7,0,6,8,2] [9] [] t163138 = true := by
  decide +kernel
def t163137 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163137_ok : checkTreeNode 11 72 12 [1,3,0,5,0,7,0,6,8,2] [11,9] [] t163137 = true := by
  decide +kernel
def t163136 : CertTree := (.conflictDup 5 7 7 10)
theorem t163136_ok : checkTreeNode 11 72 12 [1,3,0,5,8,7,11,6,10,2] [9] [] t163136 = true := by
  decide +kernel
def t163135 : CertTree := (.conflictDup 2 4 7 9)
theorem t163135_ok : checkTreeNode 11 72 12 [1,3,11,5,8,7,0,6,10,2] [9] [] t163135 = true := by
  decide +kernel
def t163134 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163134_ok : checkTreeNode 11 72 12 [1,3,0,5,8,7,0,6,10,2] [11,9] [] t163134 = true := by
  decide +kernel
def t163133 : CertTree := (.conflictDup 3 5 8 10)
theorem t163133_ok : checkTreeNode 11 72 12 [1,3,0,5,8,7,10,6,11,2] [9] [] t163133 = true := by
  decide +kernel
def t163132 : CertTree := (.conflictDup 2 4 6 8)
theorem t163132_ok : checkTreeNode 11 72 12 [1,3,11,5,8,7,10,6,0,2] [9] [] t163132 = true := by
  decide +kernel
def t163131 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t163131_ok : checkTreeNode 11 72 12 [1,3,0,5,8,7,10,6,0,2] [11,9] [] t163131 = true := by
  decide +kernel
def t163130 : CertTree := (.conflictDup 3 6 6 9)
theorem t163130_ok : checkTreeNode 11 72 12 [1,3,0,5,7,11,9,6,8,2] [] [] t163130 = true := by
  decide +kernel
def t163129 : CertTree := (.conflictDup 2 4 7 10)
theorem t163129_ok : checkTreeNode 11 72 12 [1,3,11,5,7,0,9,6,8,2] [] [] t163129 = true := by
  decide +kernel
def t163128 : CertTree := (.advance 3 5 t192382)
theorem t163128_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,9,6,8,2] [11] [] t163128 = true := by
  dsimp only [t163128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192382_ok]
  decide +kernel
def t163127 : CertTree := (.advance 3 5 t192381)
theorem t163127_ok : checkTreeNode 11 72 12 [1,3,0,5,7,0,8,6,9,2] [10] [] t163127 = true := by
  dsimp only [t163127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192381_ok]
  decide +kernel
def t163126 : CertTree := (.advance 3 5 t192380)
theorem t163126_ok : checkTreeNode 11 72 12 [1,3,0,5,7,8,10,6,11,2] [9] [] t163126 = true := by
  dsimp only [t163126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192380_ok]
  decide +kernel
def t163125 : CertTree := (.conflictDup 2 4 6 8)
theorem t163125_ok : checkTreeNode 11 72 12 [1,3,11,5,7,8,10,6,0,2] [9] [] t163125 = true := by
  decide +kernel
def t163124 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t163124_ok : checkTreeNode 11 72 12 [1,3,0,5,7,8,10,6,0,2] [11,9] [] t163124 = true := by
  decide +kernel
def t163123 : CertTree := (.conflictDup 4 6 6 8)
theorem t163123_ok : checkTreeNode 11 72 12 [1,3,0,5,9,8,11,6,10,2] [7] [] t163123 = true := by
  decide +kernel
def t163122 : CertTree := (.conflictDup 2 4 7 9)
theorem t163122_ok : checkTreeNode 11 72 12 [1,3,11,5,9,8,0,6,10,2] [7] [] t163122 = true := by
  decide +kernel
def t163121 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163121_ok : checkTreeNode 11 72 12 [1,3,0,5,9,8,0,6,10,2] [11,7] [] t163121 = true := by
  decide +kernel
def t163120 : CertTree := (.conflictDup 4 6 6 8)
theorem t163120_ok : checkTreeNode 11 72 12 [1,3,0,5,8,9,11,6,10,2] [7] [] t163120 = true := by
  decide +kernel
def t163119 : CertTree := (.conflictDup 2 4 7 9)
theorem t163119_ok : checkTreeNode 11 72 12 [1,3,11,5,8,9,0,6,10,2] [7] [] t163119 = true := by
  decide +kernel
def t163118 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163118_ok : checkTreeNode 11 72 12 [1,3,0,5,8,9,0,6,10,2] [11,7] [] t163118 = true := by
  decide +kernel
def t126598 : CertTree := (.branch false t163150 [(2,t163151),(4,t163152)])
theorem t126598_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,8,6,7,2] [] [] t126598 = true := by
  dsimp only [t126598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163150_ok,t163151_ok,t163152_ok]
  decide +kernel
def t126597 : CertTree := (.conflictDup 3 5 7 10)
theorem t126597_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,8,6,7,2] [] [] t126597 = true := by
  decide +kernel
def t126596 : CertTree := (.conflictDup 2 4 7 10)
theorem t126596_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,8,6,7,2] [] [] t126596 = true := by
  decide +kernel
def t126595 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t126595_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,8,6,7,2] [10] [] t126595 = true := by
  decide +kernel
def t126594 : CertTree := (.branch false t163147 [(2,t163148),(4,t163149)])
theorem t126594_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,10,6,7,2] [] [] t126594 = true := by
  dsimp only [t126594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163147_ok,t163148_ok,t163149_ok]
  decide +kernel
def t126593 : CertTree := (.conflictDup 3 5 7 10)
theorem t126593_ok : checkTreeNode 11 72 11 [1,3,0,5,10,8,0,6,7,2] [] [] t126593 = true := by
  decide +kernel
def t126592 : CertTree := (.conflictDup 2 4 7 10)
theorem t126592_ok : checkTreeNode 11 72 11 [1,3,10,5,0,8,0,6,7,2] [] [] t126592 = true := by
  decide +kernel
def t126591 : CertTree := (.branch false t163143 [(2,t163144),(4,t163145),(6,t163146)])
theorem t126591_ok : checkTreeNode 11 72 11 [1,3,0,5,0,8,0,6,7,2] [10] [] t126591 = true := by
  dsimp only [t126591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163143_ok,t163144_ok,t163145_ok,t163146_ok]
  decide +kernel
def t126590 : CertTree := (.branch false t163141 [(2,t163142)])
theorem t126590_ok : checkTreeNode 11 72 11 [1,3,0,5,9,8,7,6,10,2] [] [] t126590 = true := by
  dsimp only [t126590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163141_ok,t163142_ok]
  decide +kernel
def t126589 : CertTree := (.conflictDup 1 3 6 8)
theorem t126589_ok : checkTreeNode 11 72 11 [1,3,10,5,9,8,7,6,0,2] [] [] t126589 = true := by
  decide +kernel
def t126588 : CertTree := (.dual 7 [(1,p 0x54a4a0524e2c418820c2)] [])
theorem t126588_ok : checkTreeNode 11 72 11 [1,3,0,5,9,8,7,6,0,2] [10] [] t126588 = true := by
  decide +kernel
def t126587 : CertTree := (.branch false t163137 [(2,t163138),(4,t163139),(6,t163140)])
theorem t126587_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,0,6,8,2] [9] [] t126587 = true := by
  dsimp only [t126587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163137_ok,t163138_ok,t163139_ok,t163140_ok]
  decide +kernel
def t126586 : CertTree := (.branch false t163134 [(2,t163135),(6,t163136)])
theorem t126586_ok : checkTreeNode 11 72 11 [1,3,0,5,8,7,0,6,10,2] [9] [] t126586 = true := by
  dsimp only [t126586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163134_ok,t163135_ok,t163136_ok]
  decide +kernel
def t126585 : CertTree := (.branch false t163131 [(2,t163132),(8,t163133)])
theorem t126585_ok : checkTreeNode 11 72 11 [1,3,0,5,8,7,10,6,0,2] [9] [] t126585 = true := by
  dsimp only [t126585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163131_ok,t163132_ok,t163133_ok]
  decide +kernel
def t126584 : CertTree := (.conflictDup 2 4 4 6)
theorem t126584_ok : checkTreeNode 11 72 11 [1,3,10,5,8,7,0,6,0,2] [9] [] t126584 = true := by
  decide +kernel
def t126583 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126583_ok : checkTreeNode 11 72 11 [1,3,0,5,8,7,0,6,0,2] [10,9] [] t126583 = true := by
  decide +kernel
def t126582 : CertTree := (.conflictDup 5 7 7 10)
theorem t126582_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,10,6,9,2] [8] [] t126582 = true := by
  decide +kernel
def t126581 : CertTree := (.conflictDup 4 6 7 10)
theorem t126581_ok : checkTreeNode 11 72 11 [1,3,0,5,10,7,0,6,9,2] [8] [] t126581 = true := by
  decide +kernel
def t126580 : CertTree := (.conflictDup 2 4 7 9)
theorem t126580_ok : checkTreeNode 11 72 11 [1,3,10,5,0,7,0,6,9,2] [8] [] t126580 = true := by
  decide +kernel
def t126579 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t126579_ok : checkTreeNode 11 72 11 [1,3,0,5,0,7,0,6,9,2] [10,8] [] t126579 = true := by
  decide +kernel
def t126578 : CertTree := (.conflictDup 4 6 7 9)
theorem t126578_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,6,10,2] [8] [] t126578 = true := by
  decide +kernel
def t126577 : CertTree := (.conflictDup 4 6 6 8)
theorem t126577_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,10,6,0,2] [8] [] t126577 = true := by
  decide +kernel
def t126576 : CertTree := (.conflictDup 0 3 3 5)
theorem t126576_ok : checkTreeNode 11 72 11 [1,3,10,5,9,7,0,6,0,2] [8] [] t126576 = true := by
  decide +kernel
def t126575 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126575_ok : checkTreeNode 11 72 11 [1,3,0,5,9,7,0,6,0,2] [10,8] [] t126575 = true := by
  decide +kernel
def t126574 : CertTree := (.branch false t163128 [(2,t163129),(5,t163130)])
theorem t126574_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,9,6,8,2] [] [] t126574 = true := by
  dsimp only [t126574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163128_ok,t163129_ok,t163130_ok]
  decide +kernel
def t126573 : CertTree := (.conflictDup 4 6 7 10)
theorem t126573_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,8,6,9,2] [] [] t126573 = true := by
  decide +kernel
def t126572 : CertTree := (.conflictDup 2 4 7 9)
theorem t126572_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,8,6,9,2] [] [] t126572 = true := by
  decide +kernel
def t126571 : CertTree := (.advance 8 10 t163127)
theorem t126571_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,8,6,9,2] [10] [] t126571 = true := by
  dsimp only [t126571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163127_ok]
  decide +kernel
def t126570 : CertTree := (.conflictDup 3 5 8 10)
theorem t126570_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,8,6,10,2] [] [] t126570 = true := by
  decide +kernel
def t126569 : CertTree := (.conflictDup 0 3 6 8)
theorem t126569_ok : checkTreeNode 11 72 11 [1,3,10,5,7,9,8,6,0,2] [] [] t126569 = true := by
  decide +kernel
def t126568 : CertTree := (.dual 7 [(1,p 0x54a4a0524e2c418820c2)] [])
theorem t126568_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,8,6,0,2] [10] [] t126568 = true := by
  decide +kernel
def t126567 : CertTree := (.conflictDup 3 5 8 10)
theorem t126567_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,8,6,10,2] [9] [] t126567 = true := by
  decide +kernel
def t126566 : CertTree := (.dual 7 [(1,p 0x54a4a0524e2c418820c2)] [])
theorem t126566_ok : checkTreeNode 11 72 11 [1,3,0,5,7,10,8,6,0,2] [9] [] t126566 = true := by
  decide +kernel
def t126565 : CertTree := (.conflictDup 0 3 6 8)
theorem t126565_ok : checkTreeNode 11 72 11 [1,3,10,5,7,0,8,6,0,2] [9] [] t126565 = true := by
  decide +kernel
def t126564 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t126564_ok : checkTreeNode 11 72 11 [1,3,0,5,7,0,8,6,0,2] [10,9] [] t126564 = true := by
  decide +kernel
def t126563 : CertTree := (.conflictDup 3 5 8 10)
theorem t126563_ok : checkTreeNode 11 72 11 [1,3,0,5,7,8,0,6,10,2] [9] [] t126563 = true := by
  decide +kernel
def t126562 : CertTree := (.branch false t163124 [(2,t163125),(8,t163126)])
theorem t126562_ok : checkTreeNode 11 72 11 [1,3,0,5,7,8,10,6,0,2] [9] [] t126562 = true := by
  dsimp only [t126562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163124_ok,t163125_ok,t163126_ok]
  decide +kernel
def t126561 : CertTree := (.conflictDup 2 4 4 6)
theorem t126561_ok : checkTreeNode 11 72 11 [1,3,10,5,7,8,0,6,0,2] [9] [] t126561 = true := by
  decide +kernel
def t126560 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126560_ok : checkTreeNode 11 72 11 [1,3,0,5,7,8,0,6,0,2] [10,9] [] t126560 = true := by
  decide +kernel
def t126559 : CertTree := (.conflictDup 3 5 8 10)
theorem t126559_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,6,10,2] [8] [] t126559 = true := by
  decide +kernel
def t126558 : CertTree := (.conflictDup 4 6 6 8)
theorem t126558_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,10,6,0,2] [8] [] t126558 = true := by
  decide +kernel
def t126557 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t126557_ok : checkTreeNode 11 72 11 [1,3,10,5,7,9,0,6,0,2] [8] [] t126557 = true := by
  decide +kernel
def t126556 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126556_ok : checkTreeNode 11 72 11 [1,3,0,5,7,9,0,6,0,2] [10,8] [] t126556 = true := by
  decide +kernel
def t126555 : CertTree := (.branch false t163121 [(2,t163122),(6,t163123)])
theorem t126555_ok : checkTreeNode 11 72 11 [1,3,0,5,9,8,0,6,10,2] [7] [] t126555 = true := by
  dsimp only [t126555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163121_ok,t163122_ok,t163123_ok]
  decide +kernel
def t126554 : CertTree := (.dual 7 [(1,p 0x54a4a0524e2c418820c2)] [])
theorem t126554_ok : checkTreeNode 11 72 11 [1,3,0,5,9,8,10,6,0,2] [7] [] t126554 = true := by
  decide +kernel
def t126553 : CertTree := (.conflictDup 0 3 3 5)
theorem t126553_ok : checkTreeNode 11 72 11 [1,3,10,5,9,8,0,6,0,2] [7] [] t126553 = true := by
  decide +kernel
def t126552 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126552_ok : checkTreeNode 11 72 11 [1,3,0,5,9,8,0,6,0,2] [10,7] [] t126552 = true := by
  decide +kernel
def t126551 : CertTree := (.branch false t163118 [(2,t163119),(6,t163120)])
theorem t126551_ok : checkTreeNode 11 72 11 [1,3,0,5,8,9,0,6,10,2] [7] [] t126551 = true := by
  dsimp only [t126551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163118_ok,t163119_ok,t163120_ok]
  decide +kernel
def t126550 : CertTree := (.dual 7 [(1,p 0x54a4a0524e2c418820c2)] [])
theorem t126550_ok : checkTreeNode 11 72 11 [1,3,0,5,8,9,10,6,0,2] [7] [] t126550 = true := by
  decide +kernel
def t126549 : CertTree := (.conflictDup 1 3 3 5)
theorem t126549_ok : checkTreeNode 11 72 11 [1,3,10,5,8,9,0,6,0,2] [7] [] t126549 = true := by
  decide +kernel
def t126548 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126548_ok : checkTreeNode 11 72 11 [1,3,0,5,8,9,0,6,0,2] [10,7] [] t126548 = true := by
  decide +kernel
def t87448 : CertTree := (.branch false t126595 [(2,t126596),(4,t126597),(5,t126598)])
theorem t87448_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,8,6,7,2] [] [] t87448 = true := by
  dsimp only [t87448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126595_ok,t126596_ok,t126597_ok,t126598_ok]
  decide +kernel
def t87447 : CertTree := (.branch false t126591 [(2,t126592),(4,t126593),(6,t126594)])
theorem t87447_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,0,6,7,2] [] [] t87447 = true := by
  dsimp only [t87447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126591_ok,t126592_ok,t126593_ok,t126594_ok]
  decide +kernel
def t87446 : CertTree := (.conflictDup 5 7 7 10)
theorem t87446_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,7,6,8,2] [] [] t87446 = true := by
  decide +kernel
def t87445 : CertTree := (.conflictDup 3 5 7 9)
theorem t87445_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,7,6,8,2] [] [] t87445 = true := by
  decide +kernel
def t87444 : CertTree := (.conflictDup 2 4 7 9)
theorem t87444_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,7,6,8,2] [] [] t87444 = true := by
  decide +kernel
def t87443 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t87443_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,7,6,8,2] [9] [] t87443 = true := by
  decide +kernel
def t87442 : CertTree := (.conflictDup 5 7 7 9)
theorem t87442_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,7,6,9,2] [] [] t87442 = true := by
  decide +kernel
def t87441 : CertTree := (.branch false t126588 [(2,t126589),(8,t126590)])
theorem t87441_ok : checkTreeNode 11 72 10 [1,3,0,5,9,8,7,6,0,2] [] [] t87441 = true := by
  dsimp only [t87441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126588_ok,t126589_ok,t126590_ok]
  decide +kernel
def t87440 : CertTree := (.conflictDup 0 3 6 8)
theorem t87440_ok : checkTreeNode 11 72 10 [1,3,9,5,0,8,7,6,0,2] [] [] t87440 = true := by
  decide +kernel
def t87439 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t87439_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,7,6,0,2] [9] [] t87439 = true := by
  decide +kernel
def t87438 : CertTree := (.conflictDup 5 7 7 10)
theorem t87438_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,9,6,8,2] [] [] t87438 = true := by
  decide +kernel
def t87437 : CertTree := (.conflictDup 4 6 7 10)
theorem t87437_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,0,6,8,2] [] [] t87437 = true := by
  decide +kernel
def t87436 : CertTree := (.conflictDup 2 4 7 9)
theorem t87436_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,0,6,8,2] [] [] t87436 = true := by
  decide +kernel
def t87435 : CertTree := (.advance 8 10 t126587)
theorem t87435_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,6,8,2] [9] [] t87435 = true := by
  dsimp only [t87435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126587_ok]
  decide +kernel
def t87434 : CertTree := (.conflictDup 5 7 7 9)
theorem t87434_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,8,6,9,2] [] [] t87434 = true := by
  decide +kernel
def t87433 : CertTree := (.conflictDup 3 5 6 8)
theorem t87433_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,8,6,0,2] [] [] t87433 = true := by
  decide +kernel
def t87432 : CertTree := (.conflictDup 2 4 6 8)
theorem t87432_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,8,6,0,2] [] [] t87432 = true := by
  decide +kernel
def t87431 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87431_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,8,6,0,2] [9] [] t87431 = true := by
  decide +kernel
def t87430 : CertTree := (.conflictDup 4 6 7 9)
theorem t87430_ok : checkTreeNode 11 72 10 [1,3,0,5,8,7,0,6,9,2] [] [] t87430 = true := by
  decide +kernel
def t87429 : CertTree := (.conflictDup 4 6 6 8)
theorem t87429_ok : checkTreeNode 11 72 10 [1,3,0,5,8,7,9,6,0,2] [] [] t87429 = true := by
  decide +kernel
def t87428 : CertTree := (.conflictDup 0 3 3 5)
theorem t87428_ok : checkTreeNode 11 72 10 [1,3,9,5,8,7,0,6,0,2] [] [] t87428 = true := by
  decide +kernel
def t87427 : CertTree := (.branch false t126583 [(2,t126584),(6,t126585),(8,t126586)])
theorem t87427_ok : checkTreeNode 11 72 10 [1,3,0,5,8,7,0,6,0,2] [9] [] t87427 = true := by
  dsimp only [t87427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126583_ok,t126584_ok,t126585_ok,t126586_ok]
  decide +kernel
def t87426 : CertTree := (.conflictDup 1 3 8 10)
theorem t87426_ok : checkTreeNode 11 72 10 [1,3,8,5,0,7,0,6,9,2] [] [] t87426 = true := by
  decide +kernel
def t87425 : CertTree := (.conflictDup 1 4 5 7)
theorem t87425_ok : checkTreeNode 11 72 10 [1,3,8,5,0,7,9,6,0,2] [] [] t87425 = true := by
  decide +kernel
def t87424 : CertTree := (.conflictDup 1 4 4 6)
theorem t87424_ok : checkTreeNode 11 72 10 [1,3,8,5,9,7,0,6,0,2] [] [] t87424 = true := by
  decide +kernel
def t87423 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87423_ok : checkTreeNode 11 72 10 [1,3,8,5,0,7,0,6,0,2] [9] [] t87423 = true := by
  decide +kernel
def t87422 : CertTree := (.branch false t126579 [(2,t126580),(4,t126581),(6,t126582)])
theorem t87422_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,6,9,2] [8] [] t87422 = true := by
  dsimp only [t87422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126579_ok,t126580_ok,t126581_ok,t126582_ok]
  decide +kernel
def t87421 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87421_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,9,6,0,2] [8] [] t87421 = true := by
  decide +kernel
def t87420 : CertTree := (.branch false t126575 [(2,t126576),(6,t126577),(8,t126578)])
theorem t87420_ok : checkTreeNode 11 72 10 [1,3,0,5,9,7,0,6,0,2] [8] [] t87420 = true := by
  dsimp only [t87420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126575_ok,t126576_ok,t126577_ok,t126578_ok]
  decide +kernel
def t87419 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87419_ok : checkTreeNode 11 72 10 [1,3,9,5,0,7,0,6,0,2] [8] [] t87419 = true := by
  decide +kernel
def t87418 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t87418_ok : checkTreeNode 11 72 10 [1,3,0,5,0,7,0,6,0,2] [9,8] [] t87418 = true := by
  decide +kernel
def t87417 : CertTree := (.advance 8 10 t126574)
theorem t87417_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,9,6,8,2] [] [] t87417 = true := by
  dsimp only [t87417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126574_ok]
  decide +kernel
def t87416 : CertTree := (.conflictDup 4 6 7 10)
theorem t87416_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,0,6,8,2] [] [] t87416 = true := by
  decide +kernel
def t87415 : CertTree := (.conflictDup 2 4 7 9)
theorem t87415_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,0,6,8,2] [] [] t87415 = true := by
  decide +kernel
def t87414 : CertTree := (.dual 4 [(1,p 0x89a318a24318818c2),(2,p 0x1e318c)] [])
theorem t87414_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,6,8,2] [9] [] t87414 = true := by
  decide +kernel
def t87413 : CertTree := (.branch false t126571 [(2,t126572),(5,t126573)])
theorem t87413_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,8,6,9,2] [] [] t87413 = true := by
  dsimp only [t87413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126571_ok,t126572_ok,t126573_ok]
  decide +kernel
def t87412 : CertTree := (.branch false t126568 [(2,t126569),(8,t126570)])
theorem t87412_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,8,6,0,2] [] [] t87412 = true := by
  dsimp only [t87412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126568_ok,t126569_ok,t126570_ok]
  decide +kernel
def t87411 : CertTree := (.conflictDup 2 4 6 8)
theorem t87411_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,8,6,0,2] [] [] t87411 = true := by
  decide +kernel
def t87410 : CertTree := (.branch false t126564 [(2,t126565),(5,t126566),(8,t126567)])
theorem t87410_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,8,6,0,2] [9] [] t87410 = true := by
  dsimp only [t87410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126564_ok,t126565_ok,t126566_ok,t126567_ok]
  decide +kernel
def t87409 : CertTree := (.conflictDup 4 6 7 9)
theorem t87409_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,0,6,9,2] [] [] t87409 = true := by
  decide +kernel
def t87408 : CertTree := (.conflictDup 4 6 6 8)
theorem t87408_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,9,6,0,2] [] [] t87408 = true := by
  decide +kernel
def t87407 : CertTree := (.conflictDup 1 3 3 5)
theorem t87407_ok : checkTreeNode 11 72 10 [1,3,9,5,7,8,0,6,0,2] [] [] t87407 = true := by
  decide +kernel
def t87406 : CertTree := (.branch false t126560 [(2,t126561),(6,t126562),(8,t126563)])
theorem t87406_ok : checkTreeNode 11 72 10 [1,3,0,5,7,8,0,6,0,2] [9] [] t87406 = true := by
  dsimp only [t87406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126560_ok,t126561_ok,t126562_ok,t126563_ok]
  decide +kernel
def t87405 : CertTree := (.dual 10001 [(667,p 0x1544731431882c518828c2),(666,p 0x113c6314318824418820c2),(3334,p 0x1e318c)] [])
theorem t87405_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,6,9,2] [8] [] t87405 = true := by
  decide +kernel
def t87404 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t87404_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,9,6,0,2] [8] [] t87404 = true := by
  decide +kernel
def t87403 : CertTree := (.branch false t126556 [(2,t126557),(6,t126558),(8,t126559)])
theorem t87403_ok : checkTreeNode 11 72 10 [1,3,0,5,7,9,0,6,0,2] [8] [] t87403 = true := by
  dsimp only [t87403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126556_ok,t126557_ok,t126558_ok,t126559_ok]
  decide +kernel
def t87402 : CertTree := (.conflictDup 1 3 3 5)
theorem t87402_ok : checkTreeNode 11 72 10 [1,3,9,5,7,0,0,6,0,2] [8] [] t87402 = true := by
  decide +kernel
def t87401 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t87401_ok : checkTreeNode 11 72 10 [1,3,0,5,7,0,0,6,0,2] [9,8] [] t87401 = true := by
  decide +kernel
def t87400 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t87400_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,0,6,9,2] [7] [] t87400 = true := by
  decide +kernel
def t87399 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87399_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,9,6,0,2] [7] [] t87399 = true := by
  decide +kernel
def t87398 : CertTree := (.branch false t126552 [(2,t126553),(6,t126554),(8,t126555)])
theorem t87398_ok : checkTreeNode 11 72 10 [1,3,0,5,9,8,0,6,0,2] [7] [] t87398 = true := by
  dsimp only [t87398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126552_ok,t126553_ok,t126554_ok,t126555_ok]
  decide +kernel
def t87397 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87397_ok : checkTreeNode 11 72 10 [1,3,9,5,0,8,0,6,0,2] [7] [] t87397 = true := by
  decide +kernel
def t87396 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t87396_ok : checkTreeNode 11 72 10 [1,3,0,5,0,8,0,6,0,2] [9,7] [] t87396 = true := by
  decide +kernel
def t87395 : CertTree := (.dual 9998 [(769,p 0x1544731431882c418820c2),(769,p 0x113c6314318824418820c2),(2308,p 0x1e318c)] [])
theorem t87395_ok : checkTreeNode 11 72 10 [1,3,0,5,8,0,0,6,9,2] [7] [] t87395 = true := by
  decide +kernel
def t87394 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t87394_ok : checkTreeNode 11 72 10 [1,3,0,5,8,0,9,6,0,2] [7] [] t87394 = true := by
  decide +kernel
def t87393 : CertTree := (.branch false t126548 [(2,t126549),(6,t126550),(8,t126551)])
theorem t87393_ok : checkTreeNode 11 72 10 [1,3,0,5,8,9,0,6,0,2] [7] [] t87393 = true := by
  dsimp only [t87393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126548_ok,t126549_ok,t126550_ok,t126551_ok]
  decide +kernel
def t87392 : CertTree := (.conflictDup 0 3 3 5)
theorem t87392_ok : checkTreeNode 11 72 10 [1,3,9,5,8,0,0,6,0,2] [7] [] t87392 = true := by
  decide +kernel
def t87391 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t87391_ok : checkTreeNode 11 72 10 [1,3,0,5,8,0,0,6,0,2] [9,7] [] t87391 = true := by
  decide +kernel
def t52487 : CertTree := (.advance 8 10 t87448)
theorem t52487_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,8,6,7,2] [] [] t52487 = true := by
  dsimp only [t52487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87448_ok]
  decide +kernel
def t52486 : CertTree := (.advance 8 10 t87447)
theorem t52486_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,0,6,7,2] [] [] t52486 = true := by
  dsimp only [t52486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87447_ok]
  decide +kernel
def t52485 : CertTree := (.conflictDup 3 5 7 9)
theorem t52485_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,0,6,7,2] [] [] t52485 = true := by
  decide +kernel
def t52484 : CertTree := (.conflictDup 2 4 7 9)
theorem t52484_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,0,6,7,2] [] [] t52484 = true := by
  decide +kernel
def t52483 : CertTree := (.dual 9998 [(769,p 0x2a89e31482c418820c2),(769,p 0x2279a314824418820c2),(2308,p 0x79a294a)] [])
theorem t52483_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,0,6,7,2] [8] [] t52483 = true := by
  decide +kernel
def t52482 : CertTree := (.branch false t87443 [(2,t87444),(4,t87445),(5,t87446)])
theorem t52482_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,7,6,8,2] [] [] t52482 = true := by
  dsimp only [t52482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87443_ok,t87444_ok,t87445_ok,t87446_ok]
  decide +kernel
def t52481 : CertTree := (.branch false t87439 [(2,t87440),(4,t87441),(8,t87442)])
theorem t52481_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,7,6,0,2] [] [] t52481 = true := by
  dsimp only [t52481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87439_ok,t87440_ok,t87441_ok,t87442_ok]
  decide +kernel
def t52480 : CertTree := (.conflictDup 3 5 6 8)
theorem t52480_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,7,6,0,2] [] [] t52480 = true := by
  decide +kernel
def t52479 : CertTree := (.conflictDup 2 4 6 8)
theorem t52479_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,7,6,0,2] [] [] t52479 = true := by
  decide +kernel
def t52478 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t52478_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,7,6,0,2] [8] [] t52478 = true := by
  decide +kernel
def t52477 : CertTree := (.branch false t87435 [(2,t87436),(4,t87437),(6,t87438)])
theorem t52477_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,0,6,8,2] [] [] t52477 = true := by
  dsimp only [t52477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87435_ok,t87436_ok,t87437_ok,t87438_ok]
  decide +kernel
def t52476 : CertTree := (.branch false t87431 [(2,t87432),(4,t87433),(8,t87434)])
theorem t52476_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,8,6,0,2] [] [] t52476 = true := by
  dsimp only [t52476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87431_ok,t87432_ok,t87433_ok,t87434_ok]
  decide +kernel
def t52475 : CertTree := (.branch false t87427 [(2,t87428),(6,t87429),(8,t87430)])
theorem t52475_ok : checkTreeNode 11 72 9 [1,3,0,5,8,7,0,6,0,2] [] [] t52475 = true := by
  dsimp only [t52475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87427_ok,t87428_ok,t87429_ok,t87430_ok]
  decide +kernel
def t52474 : CertTree := (.branch false t87423 [(4,t87424),(6,t87425),(8,t87426)])
theorem t52474_ok : checkTreeNode 11 72 9 [1,3,8,5,0,7,0,6,0,2] [] [] t52474 = true := by
  dsimp only [t52474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87423_ok,t87424_ok,t87425_ok,t87426_ok]
  decide +kernel
def t52473 : CertTree := (.branch false t87418 [(2,t87419),(4,t87420),(6,t87421),(8,t87422)])
theorem t52473_ok : checkTreeNode 11 72 9 [1,3,0,5,0,7,0,6,0,2] [8] [] t52473 = true := by
  dsimp only [t52473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87418_ok,t87419_ok,t87420_ok,t87421_ok,t87422_ok]
  decide +kernel
def t52472 : CertTree := (.branch false t87414 [(2,t87415),(5,t87416),(6,t87417)])
theorem t52472_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,0,6,8,2] [] [] t52472 = true := by
  dsimp only [t52472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87414_ok,t87415_ok,t87416_ok,t87417_ok]
  decide +kernel
def t52471 : CertTree := (.branch false t87410 [(2,t87411),(5,t87412),(8,t87413)])
theorem t52471_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,8,6,0,2] [] [] t52471 = true := by
  dsimp only [t52471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87410_ok,t87411_ok,t87412_ok,t87413_ok]
  decide +kernel
def t52470 : CertTree := (.branch false t87406 [(2,t87407),(6,t87408),(8,t87409)])
theorem t52470_ok : checkTreeNode 11 72 9 [1,3,0,5,7,8,0,6,0,2] [] [] t52470 = true := by
  dsimp only [t52470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87406_ok,t87407_ok,t87408_ok,t87409_ok]
  decide +kernel
def t52469 : CertTree := (.conflictDup 0 3 3 5)
theorem t52469_ok : checkTreeNode 11 72 9 [1,3,8,5,7,0,0,6,0,2] [] [] t52469 = true := by
  decide +kernel
def t52468 : CertTree := (.branch false t87401 [(2,t87402),(5,t87403),(6,t87404),(8,t87405)])
theorem t52468_ok : checkTreeNode 11 72 9 [1,3,0,5,7,0,0,6,0,2] [8] [] t52468 = true := by
  dsimp only [t52468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87401_ok,t87402_ok,t87403_ok,t87404_ok,t87405_ok]
  decide +kernel
def t52467 : CertTree := (.dual 10003 [(714,p 0x2a89e31482c418820c2),(715,p 0x2679a31482c418820c2),(2142,p 0x79a294a)] [])
theorem t52467_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,0,6,8,2] [7] [] t52467 = true := by
  decide +kernel
def t52466 : CertTree := (.dual 10001 [(263,p 0xa94940a49caa2394834518828c2),(1053,p 0xa94940a49c89e31482c418820c2),(789,p 0x29291a294a)] [])
theorem t52466_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,8,6,0,2] [7] [] t52466 = true := by
  decide +kernel
def t52465 : CertTree := (.branch false t87396 [(2,t87397),(4,t87398),(6,t87399),(8,t87400)])
theorem t52465_ok : checkTreeNode 11 72 9 [1,3,0,5,0,8,0,6,0,2] [7] [] t52465 = true := by
  dsimp only [t52465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87396_ok,t87397_ok,t87398_ok,t87399_ok,t87400_ok]
  decide +kernel
def t52464 : CertTree := (.branch false t87391 [(2,t87392),(5,t87393),(6,t87394),(8,t87395)])
theorem t52464_ok : checkTreeNode 11 72 9 [1,3,0,5,8,0,0,6,0,2] [7] [] t52464 = true := by
  dsimp only [t52464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87391_ok,t87392_ok,t87393_ok,t87394_ok,t87395_ok]
  decide +kernel
def t52463 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t52463_ok : checkTreeNode 11 72 9 [1,3,8,5,0,0,0,6,0,2] [7] [] t52463 = true := by
  decide +kernel
def t52462 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t52462_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,0,6,0,2] [8,7] [] t52462 = true := by
  decide +kernel
def t26889 : CertTree := (.branch false t52483 [(2,t52484),(4,t52485),(5,t52486),(6,t52487)])
theorem t26889_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,6,7,2] [] [] t26889 = true := by
  dsimp only [t26889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52483_ok,t52484_ok,t52485_ok,t52486_ok,t52487_ok]
  decide +kernel
def t26888 : CertTree := (.branch false t52478 [(2,t52479),(4,t52480),(5,t52481),(8,t52482)])
theorem t26888_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,7,6,0,2] [] [] t26888 = true := by
  dsimp only [t26888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52478_ok,t52479_ok,t52480_ok,t52481_ok,t52482_ok]
  decide +kernel
def t26887 : CertTree := (.branch false t52473 [(2,t52474),(4,t52475),(6,t52476),(8,t52477)])
theorem t26887_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,0,6,0,2] [] [] t26887 = true := by
  dsimp only [t26887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52473_ok,t52474_ok,t52475_ok,t52476_ok,t52477_ok]
  decide +kernel
def t26886 : CertTree := (.branch false t52468 [(2,t52469),(5,t52470),(6,t52471),(8,t52472)])
theorem t26886_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,0,6,0,2] [] [] t26886 = true := by
  dsimp only [t26886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52468_ok,t52469_ok,t52470_ok,t52471_ok,t52472_ok]
  decide +kernel
def t26885 : CertTree := (.dual 3 [(1,p 0x1525282279a2948)] [])
theorem t26885_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,0,6,0,2] [] [] t26885 = true := by
  decide +kernel
def t26884 : CertTree := (.branch false t52462 [(2,t52463),(4,t52464),(5,t52465),(6,t52466),(8,t52467)])
theorem t26884_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,0,6,0,2] [7] [] t26884 = true := by
  dsimp only [t26884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52462_ok,t52463_ok,t52464_ok,t52465_ok,t52466_ok,t52467_ok]
  decide +kernel
def t11071 : CertTree := (.branch false t26884 [(2,t26885),(4,t26886),(5,t26887),(6,t26888),(8,t26889)])
theorem t11071_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,0,6,0,2] [] [] t11071 = true := by
  dsimp only [t11071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26884_ok,t26885_ok,t26886_ok,t26887_ok,t26888_ok,t26889_ok]
  decide +kernel
end Pure11L72
