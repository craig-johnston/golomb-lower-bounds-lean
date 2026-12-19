import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229463 : CertTree := (.conflictDup 1 3 7 9)
theorem t229463_ok : checkTreeNode 11 72 17 [6,1,16,4,9,2,10,14,3,5] [] [] t229463 = true := by
  decide +kernel
def t229462 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229462_ok : checkTreeNode 11 72 17 [6,1,0,4,9,2,10,14,3,5] [16] [] t229462 = true := by
  decide +kernel
def t227623 : CertTree := (.branch false t229462 [(2,t229463)])
theorem t227623_ok : checkTreeNode 11 72 16 [6,1,0,4,9,2,10,14,3,5] [] [] t227623 = true := by
  dsimp only [t227623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229462_ok,t229463_ok]
  decide +kernel
def t224180 : CertTree := (.advance 3 6 t227623)
theorem t224180_ok : checkTreeNode 11 72 15 [6,1,0,4,9,2,10,14,3,5] [] [] t224180 = true := by
  dsimp only [t224180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227623_ok]
  decide +kernel
def t224179 : CertTree := (.conflictDup 0 3 4 7)
theorem t224179_ok : checkTreeNode 11 72 15 [6,1,14,4,9,2,10,0,3,5] [] [] t224179 = true := by
  decide +kernel
def t224178 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224178_ok : checkTreeNode 11 72 15 [6,1,0,4,9,2,10,0,3,5] [14] [] t224178 = true := by
  decide +kernel
def t224177 : CertTree := (.conflictDup 2 5 6 10)
theorem t224177_ok : checkTreeNode 11 72 15 [4,1,14,12,6,2,9,13,3,7] [] [] t224177 = true := by
  decide +kernel
def t224176 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224176_ok : checkTreeNode 11 72 15 [4,1,0,12,6,2,9,13,3,7] [14] [] t224176 = true := by
  decide +kernel
def t216111 : CertTree := (.conflictDup 4 7 7 10)
theorem t216111_ok : checkTreeNode 11 72 14 [6,1,0,4,10,2,9,13,3,5] [] [] t216111 = true := by
  decide +kernel
def t216110 : CertTree := (.conflictDup 1 3 3 5)
theorem t216110_ok : checkTreeNode 11 72 14 [6,1,13,4,10,2,9,0,3,5] [] [] t216110 = true := by
  decide +kernel
def t216109 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216109_ok : checkTreeNode 11 72 14 [6,1,0,4,10,2,9,0,3,5] [13] [] t216109 = true := by
  decide +kernel
def t216108 : CertTree := (.branch false t224178 [(2,t224179),(7,t224180)])
theorem t216108_ok : checkTreeNode 11 72 14 [6,1,0,4,9,2,10,0,3,5] [] [] t216108 = true := by
  dsimp only [t216108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224178_ok,t224179_ok,t224180_ok]
  decide +kernel
def t216107 : CertTree := (.conflictDup 0 3 7 9)
theorem t216107_ok : checkTreeNode 11 72 14 [4,1,11,7,0,2,8,13,3,6] [] [] t216107 = true := by
  decide +kernel
def t216106 : CertTree := (.conflictDup 0 4 4 7)
theorem t216106_ok : checkTreeNode 11 72 14 [4,1,11,7,13,2,8,0,3,6] [] [] t216106 = true := by
  decide +kernel
def t216105 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216105_ok : checkTreeNode 11 72 14 [4,1,11,7,0,2,8,0,3,6] [13] [] t216105 = true := by
  decide +kernel
def t216104 : CertTree := (.conflictDup 3 6 7 10)
theorem t216104_ok : checkTreeNode 11 72 14 [4,1,0,12,9,2,6,13,3,7] [] [] t216104 = true := by
  decide +kernel
def t216103 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216103_ok : checkTreeNode 11 72 14 [4,1,13,12,9,2,6,0,3,7] [] [] t216103 = true := by
  decide +kernel
def t216102 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216102_ok : checkTreeNode 11 72 14 [4,1,0,12,9,2,6,0,3,7] [13] [] t216102 = true := by
  decide +kernel
def t216101 : CertTree := (.conflictDup 0 3 7 9)
theorem t216101_ok : checkTreeNode 11 72 14 [4,1,11,9,0,2,6,13,3,7] [] [] t216101 = true := by
  decide +kernel
def t216100 : CertTree := (.conflictDup 1 4 4 7)
theorem t216100_ok : checkTreeNode 11 72 14 [4,1,11,9,13,2,6,0,3,7] [] [] t216100 = true := by
  decide +kernel
def t216099 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216099_ok : checkTreeNode 11 72 14 [4,1,11,9,0,2,6,0,3,7] [13] [] t216099 = true := by
  decide +kernel
def t216098 : CertTree := (.branch false t224176 [(2,t224177)])
theorem t216098_ok : checkTreeNode 11 72 14 [4,1,0,12,6,2,9,13,3,7] [] [] t216098 = true := by
  dsimp only [t216098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224176_ok,t224177_ok]
  decide +kernel
def t216097 : CertTree := (.conflictDup 0 3 3 5)
theorem t216097_ok : checkTreeNode 11 72 14 [4,1,13,12,6,2,9,0,3,7] [] [] t216097 = true := by
  decide +kernel
def t216096 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216096_ok : checkTreeNode 11 72 14 [4,1,0,12,6,2,9,0,3,7] [13] [] t216096 = true := by
  decide +kernel
def t199622 : CertTree := (.branch false t216109 [(2,t216110),(7,t216111)])
theorem t199622_ok : checkTreeNode 11 72 13 [6,1,0,4,10,2,9,0,3,5] [] [] t199622 = true := by
  dsimp only [t199622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216109_ok,t216110_ok,t216111_ok]
  decide +kernel
def t199621 : CertTree := (.advance 3 5 t216108)
theorem t199621_ok : checkTreeNode 11 72 13 [6,1,0,4,9,2,10,0,3,5] [] [] t199621 = true := by
  dsimp only [t199621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216108_ok]
  decide +kernel
def t199620 : CertTree := (.conflictDup 3 5 6 8)
theorem t199620_ok : checkTreeNode 11 72 13 [4,1,0,8,11,2,12,7,3,6] [] [] t199620 = true := by
  decide +kernel
def t199619 : CertTree := (.conflictDup 1 3 4 6)
theorem t199619_ok : checkTreeNode 11 72 13 [4,1,12,8,11,2,0,7,3,6] [] [] t199619 = true := by
  decide +kernel
def t199618 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199618_ok : checkTreeNode 11 72 13 [4,1,0,8,11,2,0,7,3,6] [12] [] t199618 = true := by
  decide +kernel
def t199617 : CertTree := (.conflictDup 4 6 7 9)
theorem t199617_ok : checkTreeNode 11 72 13 [4,1,0,7,12,2,8,11,3,6] [] [] t199617 = true := by
  decide +kernel
def t199616 : CertTree := (.conflictDup 1 4 7 10)
theorem t199616_ok : checkTreeNode 11 72 13 [4,1,12,7,0,2,8,11,3,6] [] [] t199616 = true := by
  decide +kernel
def t199615 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199615_ok : checkTreeNode 11 72 13 [4,1,0,7,0,2,8,11,3,6] [12] [] t199615 = true := by
  decide +kernel
def t199614 : CertTree := (.conflictDup 4 7 7 10)
theorem t199614_ok : checkTreeNode 11 72 13 [4,1,0,7,11,2,8,12,3,6] [] [] t199614 = true := by
  decide +kernel
def t199613 : CertTree := (.conflictDup 1 3 4 6)
theorem t199613_ok : checkTreeNode 11 72 13 [4,1,12,7,11,2,8,0,3,6] [] [] t199613 = true := by
  decide +kernel
def t199612 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199612_ok : checkTreeNode 11 72 13 [4,1,0,7,11,2,8,0,3,6] [12] [] t199612 = true := by
  decide +kernel
def t199611 : CertTree := (.branch false t216105 [(4,t216106),(7,t216107)])
theorem t199611_ok : checkTreeNode 11 72 13 [4,1,11,7,0,2,8,0,3,6] [] [] t199611 = true := by
  dsimp only [t199611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216105_ok,t216106_ok,t216107_ok]
  decide +kernel
def t199610 : CertTree := (.conflictDup 5 7 7 9)
theorem t199610_ok : checkTreeNode 11 72 13 [4,1,0,7,8,2,12,11,3,6] [] [] t199610 = true := by
  decide +kernel
def t199609 : CertTree := (.conflictDup 1 4 7 10)
theorem t199609_ok : checkTreeNode 11 72 13 [4,1,12,7,8,2,0,11,3,6] [] [] t199609 = true := by
  decide +kernel
def t199608 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199608_ok : checkTreeNode 11 72 13 [4,1,0,7,8,2,0,11,3,6] [12] [] t199608 = true := by
  decide +kernel
def t199607 : CertTree := (.conflictDup 4 7 7 10)
theorem t199607_ok : checkTreeNode 11 72 13 [4,1,0,7,8,2,11,12,3,6] [] [] t199607 = true := by
  decide +kernel
def t199606 : CertTree := (.conflictDup 1 3 5 7)
theorem t199606_ok : checkTreeNode 11 72 13 [4,1,12,7,8,2,11,0,3,6] [] [] t199606 = true := by
  decide +kernel
def t199605 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199605_ok : checkTreeNode 11 72 13 [4,1,0,7,8,2,11,0,3,6] [12] [] t199605 = true := by
  decide +kernel
def t199604 : CertTree := (.conflictDup 3 6 6 9)
theorem t199604_ok : checkTreeNode 11 72 13 [4,1,0,8,11,2,12,6,3,7] [] [] t199604 = true := by
  decide +kernel
def t199603 : CertTree := (.conflictDup 1 3 4 6)
theorem t199603_ok : checkTreeNode 11 72 13 [4,1,12,8,11,2,0,6,3,7] [] [] t199603 = true := by
  decide +kernel
def t199602 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199602_ok : checkTreeNode 11 72 13 [4,1,0,8,11,2,0,6,3,7] [12] [] t199602 = true := by
  decide +kernel
def t199601 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t199601_ok : checkTreeNode 11 72 13 [4,1,0,0,9,2,6,12,3,7] [] [] t199601 = true := by
  decide +kernel
def t199600 : CertTree := (.branch false t216102 [(2,t216103),(7,t216104)])
theorem t199600_ok : checkTreeNode 11 72 13 [4,1,0,12,9,2,6,0,3,7] [] [] t199600 = true := by
  dsimp only [t199600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216102_ok,t216103_ok,t216104_ok]
  decide +kernel
def t199599 : CertTree := (.conflictDup 0 3 4 7)
theorem t199599_ok : checkTreeNode 11 72 13 [4,1,12,0,9,2,6,0,3,7] [] [] t199599 = true := by
  decide +kernel
def t199598 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t199598_ok : checkTreeNode 11 72 13 [4,1,0,0,9,2,6,0,3,7] [12] [] t199598 = true := by
  decide +kernel
def t199597 : CertTree := (.conflictDup 3 6 7 10)
theorem t199597_ok : checkTreeNode 11 72 13 [4,1,0,9,11,2,6,12,3,7] [] [] t199597 = true := by
  decide +kernel
def t199596 : CertTree := (.conflictDup 1 3 4 6)
theorem t199596_ok : checkTreeNode 11 72 13 [4,1,12,9,11,2,6,0,3,7] [] [] t199596 = true := by
  decide +kernel
def t199595 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199595_ok : checkTreeNode 11 72 13 [4,1,0,9,11,2,6,0,3,7] [12] [] t199595 = true := by
  decide +kernel
def t199594 : CertTree := (.branch false t216099 [(4,t216100),(7,t216101)])
theorem t199594_ok : checkTreeNode 11 72 13 [4,1,11,9,0,2,6,0,3,7] [] [] t199594 = true := by
  dsimp only [t199594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216099_ok,t216100_ok,t216101_ok]
  decide +kernel
def t199593 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t199593_ok : checkTreeNode 11 72 13 [4,1,0,0,6,2,9,12,3,7] [] [] t199593 = true := by
  decide +kernel
def t199592 : CertTree := (.branch false t216096 [(2,t216097),(7,t216098)])
theorem t199592_ok : checkTreeNode 11 72 13 [4,1,0,12,6,2,9,0,3,7] [] [] t199592 = true := by
  dsimp only [t199592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216096_ok,t216097_ok,t216098_ok]
  decide +kernel
def t199591 : CertTree := (.conflictDup 0 3 4 7)
theorem t199591_ok : checkTreeNode 11 72 13 [4,1,12,0,6,2,9,0,3,7] [] [] t199591 = true := by
  decide +kernel
def t199590 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t199590_ok : checkTreeNode 11 72 13 [4,1,0,0,6,2,9,0,3,7] [12] [] t199590 = true := by
  decide +kernel
def t199589 : CertTree := (.conflictDup 5 7 7 9)
theorem t199589_ok : checkTreeNode 11 72 13 [4,1,0,9,6,2,12,11,3,7] [] [] t199589 = true := by
  decide +kernel
def t199588 : CertTree := (.conflictDup 2 4 7 10)
theorem t199588_ok : checkTreeNode 11 72 13 [4,1,12,9,6,2,0,11,3,7] [] [] t199588 = true := by
  decide +kernel
def t199587 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199587_ok : checkTreeNode 11 72 13 [4,1,0,9,6,2,0,11,3,7] [12] [] t199587 = true := by
  decide +kernel
def t199586 : CertTree := (.conflictDup 3 5 7 9)
theorem t199586_ok : checkTreeNode 11 72 13 [4,1,0,9,6,2,11,12,3,7] [] [] t199586 = true := by
  decide +kernel
def t199585 : CertTree := (.conflictDup 1 3 5 7)
theorem t199585_ok : checkTreeNode 11 72 13 [4,1,12,9,6,2,11,0,3,7] [] [] t199585 = true := by
  decide +kernel
def t199584 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199584_ok : checkTreeNode 11 72 13 [4,1,0,9,6,2,11,0,3,7] [12] [] t199584 = true := by
  decide +kernel
def t172387 : CertTree := (.advance 4 6 t199622)
theorem t172387_ok : checkTreeNode 11 72 12 [6,1,0,4,10,2,9,0,3,5] [] [] t172387 = true := by
  dsimp only [t172387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199622_ok]
  decide +kernel
def t172386 : CertTree := (.advance 5 7 t199621)
theorem t172386_ok : checkTreeNode 11 72 12 [6,1,0,4,9,2,10,0,3,5] [] [] t172386 = true := by
  dsimp only [t172386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199621_ok]
  decide +kernel
def t172385 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t172385_ok : checkTreeNode 11 72 12 [4,1,0,8,0,2,11,7,3,6] [] [] t172385 = true := by
  decide +kernel
def t172384 : CertTree := (.branch false t199618 [(2,t199619),(6,t199620)])
theorem t172384_ok : checkTreeNode 11 72 12 [4,1,0,8,11,2,0,7,3,6] [] [] t172384 = true := by
  dsimp only [t172384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199618_ok,t199619_ok,t199620_ok]
  decide +kernel
def t172383 : CertTree := (.conflictDup 0 3 7 10)
theorem t172383_ok : checkTreeNode 11 72 12 [4,1,11,8,0,2,0,7,3,6] [] [] t172383 = true := by
  decide +kernel
def t172382 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t172382_ok : checkTreeNode 11 72 12 [4,1,0,8,0,2,0,7,3,6] [11] [] t172382 = true := by
  decide +kernel
def t172381 : CertTree := (.branch false t199615 [(2,t199616),(4,t199617)])
theorem t172381_ok : checkTreeNode 11 72 12 [4,1,0,7,0,2,8,11,3,6] [] [] t172381 = true := by
  dsimp only [t172381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199615_ok,t199616_ok,t199617_ok]
  decide +kernel
def t172380 : CertTree := (.branch false t199612 [(2,t199613),(7,t199614)])
theorem t172380_ok : checkTreeNode 11 72 12 [4,1,0,7,11,2,8,0,3,6] [] [] t172380 = true := by
  dsimp only [t172380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199612_ok,t199613_ok,t199614_ok]
  decide +kernel
def t172379 : CertTree := (.advance 1 3 t199611)
theorem t172379_ok : checkTreeNode 11 72 12 [4,1,11,7,0,2,8,0,3,6] [] [] t172379 = true := by
  dsimp only [t172379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199611_ok]
  decide +kernel
def t172378 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t172378_ok : checkTreeNode 11 72 12 [4,1,0,7,0,2,8,0,3,6] [11] [] t172378 = true := by
  decide +kernel
def t172377 : CertTree := (.branch false t199608 [(2,t199609),(6,t199610)])
theorem t172377_ok : checkTreeNode 11 72 12 [4,1,0,7,8,2,0,11,3,6] [] [] t172377 = true := by
  dsimp only [t172377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199608_ok,t199609_ok,t199610_ok]
  decide +kernel
def t172376 : CertTree := (.branch false t199605 [(2,t199606),(7,t199607)])
theorem t172376_ok : checkTreeNode 11 72 12 [4,1,0,7,8,2,11,0,3,6] [] [] t172376 = true := by
  dsimp only [t172376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199605_ok,t199606_ok,t199607_ok]
  decide +kernel
def t172375 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t172375_ok : checkTreeNode 11 72 12 [4,1,11,7,8,2,0,0,3,6] [] [] t172375 = true := by
  decide +kernel
def t172374 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172374_ok : checkTreeNode 11 72 12 [4,1,0,7,8,2,0,0,3,6] [11] [] t172374 = true := by
  decide +kernel
def t172373 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t172373_ok : checkTreeNode 11 72 12 [4,1,0,8,0,2,11,6,3,7] [] [] t172373 = true := by
  decide +kernel
def t172372 : CertTree := (.branch false t199602 [(2,t199603),(6,t199604)])
theorem t172372_ok : checkTreeNode 11 72 12 [4,1,0,8,11,2,0,6,3,7] [] [] t172372 = true := by
  dsimp only [t172372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199602_ok,t199603_ok,t199604_ok]
  decide +kernel
def t172371 : CertTree := (.conflictDup 0 3 7 10)
theorem t172371_ok : checkTreeNode 11 72 12 [4,1,11,8,0,2,0,6,3,7] [] [] t172371 = true := by
  decide +kernel
def t172370 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t172370_ok : checkTreeNode 11 72 12 [4,1,0,8,0,2,0,6,3,7] [11] [] t172370 = true := by
  decide +kernel
def t172369 : CertTree := (.branch false t199598 [(2,t199599),(3,t199600),(7,t199601)])
theorem t172369_ok : checkTreeNode 11 72 12 [4,1,0,0,9,2,6,0,3,7] [] [] t172369 = true := by
  dsimp only [t172369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199598_ok,t199599_ok,t199600_ok,t199601_ok]
  decide +kernel
def t172368 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t172368_ok : checkTreeNode 11 72 12 [4,1,0,9,0,2,6,11,3,7] [] [] t172368 = true := by
  decide +kernel
def t172367 : CertTree := (.branch false t199595 [(2,t199596),(7,t199597)])
theorem t172367_ok : checkTreeNode 11 72 12 [4,1,0,9,11,2,6,0,3,7] [] [] t172367 = true := by
  dsimp only [t172367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199595_ok,t199596_ok,t199597_ok]
  decide +kernel
def t172366 : CertTree := (.advance 1 3 t199594)
theorem t172366_ok : checkTreeNode 11 72 12 [4,1,11,9,0,2,6,0,3,7] [] [] t172366 = true := by
  dsimp only [t172366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199594_ok]
  decide +kernel
def t172365 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t172365_ok : checkTreeNode 11 72 12 [4,1,0,9,0,2,6,0,3,7] [11] [] t172365 = true := by
  decide +kernel
def t172364 : CertTree := (.conflictDup 4 7 7 10)
theorem t172364_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,11,9,3,7] [] [] t172364 = true := by
  decide +kernel
def t172363 : CertTree := (.conflictDup 3 6 7 10)
theorem t172363_ok : checkTreeNode 11 72 12 [4,1,0,11,6,2,0,9,3,7] [] [] t172363 = true := by
  decide +kernel
def t172362 : CertTree := (.conflictDup 1 3 7 9)
theorem t172362_ok : checkTreeNode 11 72 12 [4,1,11,0,6,2,0,9,3,7] [] [] t172362 = true := by
  decide +kernel
def t172361 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t172361_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,0,9,3,7] [11] [] t172361 = true := by
  decide +kernel
def t172360 : CertTree := (.branch false t199590 [(2,t199591),(3,t199592),(7,t199593)])
theorem t172360_ok : checkTreeNode 11 72 12 [4,1,0,0,6,2,9,0,3,7] [] [] t172360 = true := by
  dsimp only [t172360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199590_ok,t199591_ok,t199592_ok,t199593_ok]
  decide +kernel
def t172359 : CertTree := (.branch false t199587 [(2,t199588),(6,t199589)])
theorem t172359_ok : checkTreeNode 11 72 12 [4,1,0,9,6,2,0,11,3,7] [] [] t172359 = true := by
  dsimp only [t172359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199587_ok,t199588_ok,t199589_ok]
  decide +kernel
def t172358 : CertTree := (.branch false t199584 [(2,t199585),(7,t199586)])
theorem t172358_ok : checkTreeNode 11 72 12 [4,1,0,9,6,2,11,0,3,7] [] [] t172358 = true := by
  dsimp only [t172358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199584_ok,t199585_ok,t199586_ok]
  decide +kernel
def t172357 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x89e39cc)] [])
theorem t172357_ok : checkTreeNode 11 72 12 [4,1,11,9,6,2,0,0,3,7] [] [] t172357 = true := by
  decide +kernel
def t172356 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t172356_ok : checkTreeNode 11 72 12 [4,1,0,9,6,2,0,0,3,7] [11] [] t172356 = true := by
  decide +kernel
def t137279 : CertTree := (.conflictDup 5 7 7 9)
theorem t137279_ok : checkTreeNode 11 72 11 [6,1,0,4,0,2,10,9,3,5] [] [] t137279 = true := by
  decide +kernel
def t137278 : CertTree := (.conflictDup 4 6 7 9)
theorem t137278_ok : checkTreeNode 11 72 11 [6,1,0,4,10,2,0,9,3,5] [] [] t137278 = true := by
  decide +kernel
def t137277 : CertTree := (.conflictDup 0 3 7 10)
theorem t137277_ok : checkTreeNode 11 72 11 [6,1,10,4,0,2,0,9,3,5] [] [] t137277 = true := by
  decide +kernel
def t137276 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137276_ok : checkTreeNode 11 72 11 [6,1,0,4,0,2,0,9,3,5] [10] [] t137276 = true := by
  decide +kernel
def t137275 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137275_ok : checkTreeNode 11 72 11 [6,1,0,4,0,2,9,10,3,5] [] [] t137275 = true := by
  decide +kernel
def t137274 : CertTree := (.advance 5 7 t172387)
theorem t137274_ok : checkTreeNode 11 72 11 [6,1,0,4,10,2,9,0,3,5] [] [] t137274 = true := by
  dsimp only [t137274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172387_ok]
  decide +kernel
def t137273 : CertTree := (.conflictDup 1 3 5 7)
theorem t137273_ok : checkTreeNode 11 72 11 [6,1,10,4,0,2,9,0,3,5] [] [] t137273 = true := by
  decide +kernel
def t137272 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137272_ok : checkTreeNode 11 72 11 [6,1,0,4,0,2,9,0,3,5] [10] [] t137272 = true := by
  decide +kernel
def t137271 : CertTree := (.conflictDup 3 5 7 9)
theorem t137271_ok : checkTreeNode 11 72 11 [6,1,0,4,9,2,0,10,3,5] [] [] t137271 = true := by
  decide +kernel
def t137270 : CertTree := (.advance 4 6 t172386)
theorem t137270_ok : checkTreeNode 11 72 11 [6,1,0,4,9,2,10,0,3,5] [] [] t137270 = true := by
  dsimp only [t137270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172386_ok]
  decide +kernel
def t137269 : CertTree := (.conflictDup 1 3 4 6)
theorem t137269_ok : checkTreeNode 11 72 11 [6,1,10,4,9,2,0,0,3,5] [] [] t137269 = true := by
  decide +kernel
def t137268 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t137268_ok : checkTreeNode 11 72 11 [6,1,0,4,9,2,0,0,3,5] [10] [] t137268 = true := by
  decide +kernel
def t137267 : CertTree := (.branch false t172382 [(2,t172383),(4,t172384),(6,t172385)])
theorem t137267_ok : checkTreeNode 11 72 11 [4,1,0,8,0,2,0,7,3,6] [] [] t137267 = true := by
  dsimp only [t137267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172382_ok,t172383_ok,t172384_ok,t172385_ok]
  decide +kernel
def t137266 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t137266_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,10,8,3,6] [] [] t137266 = true := by
  decide +kernel
def t137265 : CertTree := (.conflictDup 3 5 7 10)
theorem t137265_ok : checkTreeNode 11 72 11 [4,1,0,7,10,2,0,8,3,6] [] [] t137265 = true := by
  decide +kernel
def t137264 : CertTree := (.conflictDup 2 4 7 10)
theorem t137264_ok : checkTreeNode 11 72 11 [4,1,10,7,0,2,0,8,3,6] [] [] t137264 = true := by
  decide +kernel
def t137263 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137263_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,0,8,3,6] [10] [] t137263 = true := by
  decide +kernel
def t137262 : CertTree := (.branch false t172378 [(2,t172379),(4,t172380),(7,t172381)])
theorem t137262_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,8,0,3,6] [] [] t137262 = true := by
  dsimp only [t137262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172378_ok,t172379_ok,t172380_ok,t172381_ok]
  decide +kernel
def t137261 : CertTree := (.branch false t172374 [(2,t172375),(6,t172376),(7,t172377)])
theorem t137261_ok : checkTreeNode 11 72 11 [4,1,0,7,8,2,0,0,3,6] [] [] t137261 = true := by
  dsimp only [t137261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172374_ok,t172375_ok,t172376_ok,t172377_ok]
  decide +kernel
def t137260 : CertTree := (.branch false t172370 [(2,t172371),(4,t172372),(6,t172373)])
theorem t137260_ok : checkTreeNode 11 72 11 [4,1,0,8,0,2,0,6,3,7] [] [] t137260 = true := by
  dsimp only [t137260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172370_ok,t172371_ok,t172372_ok,t172373_ok]
  decide +kernel
def t137259 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t137259_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,10,6,3,8] [] [] t137259 = true := by
  decide +kernel
def t137258 : CertTree := (.conflictDup 3 5 7 10)
theorem t137258_ok : checkTreeNode 11 72 11 [4,1,0,7,10,2,0,6,3,8] [] [] t137258 = true := by
  decide +kernel
def t137257 : CertTree := (.conflictDup 1 3 8 10)
theorem t137257_ok : checkTreeNode 11 72 11 [4,1,10,7,0,2,0,6,3,8] [] [] t137257 = true := by
  decide +kernel
def t137256 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137256_ok : checkTreeNode 11 72 11 [4,1,0,7,0,2,0,6,3,8] [10] [] t137256 = true := by
  decide +kernel
def t137255 : CertTree := (.advance 4 6 t172369)
theorem t137255_ok : checkTreeNode 11 72 11 [4,1,0,0,9,2,6,0,3,7] [] [] t137255 = true := by
  dsimp only [t137255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172369_ok]
  decide +kernel
def t137254 : CertTree := (.branch false t172365 [(2,t172366),(4,t172367),(7,t172368)])
theorem t137254_ok : checkTreeNode 11 72 11 [4,1,0,9,0,2,6,0,3,7] [] [] t137254 = true := by
  dsimp only [t137254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172365_ok,t172366_ok,t172367_ok,t172368_ok]
  decide +kernel
def t137253 : CertTree := (.branch false t172361 [(2,t172362),(3,t172363),(6,t172364)])
theorem t137253_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,0,9,3,7] [] [] t137253 = true := by
  dsimp only [t137253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172361_ok,t172362_ok,t172363_ok,t172364_ok]
  decide +kernel
def t137252 : CertTree := (.advance 5 7 t172360)
theorem t137252_ok : checkTreeNode 11 72 11 [4,1,0,0,6,2,9,0,3,7] [] [] t137252 = true := by
  dsimp only [t137252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172360_ok]
  decide +kernel
def t137251 : CertTree := (.branch false t172356 [(2,t172357),(6,t172358),(7,t172359)])
theorem t137251_ok : checkTreeNode 11 72 11 [4,1,0,9,6,2,0,0,3,7] [] [] t137251 = true := by
  dsimp only [t137251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172356_ok,t172357_ok,t172358_ok,t172359_ok]
  decide +kernel
def t98438 : CertTree := (.branch false t137276 [(2,t137277),(4,t137278),(6,t137279)])
theorem t98438_ok : checkTreeNode 11 72 10 [6,1,0,4,0,2,0,9,3,5] [] [] t98438 = true := by
  dsimp only [t98438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137276_ok,t137277_ok,t137278_ok,t137279_ok]
  decide +kernel
def t98437 : CertTree := (.branch false t137272 [(2,t137273),(4,t137274),(7,t137275)])
theorem t98437_ok : checkTreeNode 11 72 10 [6,1,0,4,0,2,9,0,3,5] [] [] t98437 = true := by
  dsimp only [t98437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137272_ok,t137273_ok,t137274_ok,t137275_ok]
  decide +kernel
def t98436 : CertTree := (.branch false t137268 [(2,t137269),(6,t137270),(7,t137271)])
theorem t98436_ok : checkTreeNode 11 72 10 [6,1,0,4,9,2,0,0,3,5] [] [] t98436 = true := by
  dsimp only [t98436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137268_ok,t137269_ok,t137270_ok,t137271_ok]
  decide +kernel
def t98435 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t98435_ok : checkTreeNode 11 72 10 [6,1,9,4,0,2,0,0,3,5] [] [] t98435 = true := by
  decide +kernel
def t98434 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98434_ok : checkTreeNode 11 72 10 [6,1,0,4,0,2,0,0,3,5] [9] [] t98434 = true := by
  decide +kernel
def t98433 : CertTree := (.conflictDup 5 7 7 9)
theorem t98433_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,9,8,3,7] [] [] t98433 = true := by
  decide +kernel
def t98432 : CertTree := (.conflictDup 4 6 7 9)
theorem t98432_ok : checkTreeNode 11 72 10 [5,1,0,4,9,2,0,8,3,7] [] [] t98432 = true := by
  decide +kernel
def t98431 : CertTree := (.conflictDup 1 3 8 10)
theorem t98431_ok : checkTreeNode 11 72 10 [5,1,9,4,0,2,0,8,3,7] [] [] t98431 = true := by
  decide +kernel
def t98430 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98430_ok : checkTreeNode 11 72 10 [5,1,0,4,0,2,0,8,3,7] [9] [] t98430 = true := by
  decide +kernel
def t98429 : CertTree := (.advance 7 9 t137267)
theorem t98429_ok : checkTreeNode 11 72 10 [4,1,0,8,0,2,0,7,3,6] [] [] t98429 = true := by
  dsimp only [t98429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137267_ok]
  decide +kernel
def t98428 : CertTree := (.branch false t137263 [(2,t137264),(4,t137265),(6,t137266)])
theorem t98428_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,0,8,3,6] [] [] t98428 = true := by
  dsimp only [t98428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137263_ok,t137264_ok,t137265_ok,t137266_ok]
  decide +kernel
def t98427 : CertTree := (.advance 5 7 t137262)
theorem t98427_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,8,0,3,6] [] [] t98427 = true := by
  dsimp only [t98427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137262_ok]
  decide +kernel
def t98426 : CertTree := (.advance 4 6 t137261)
theorem t98426_ok : checkTreeNode 11 72 10 [4,1,0,7,8,2,0,0,3,6] [] [] t98426 = true := by
  dsimp only [t98426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137261_ok]
  decide +kernel
def t98425 : CertTree := (.advance 8 10 t137260)
theorem t98425_ok : checkTreeNode 11 72 10 [4,1,0,8,0,2,0,6,3,7] [] [] t98425 = true := by
  dsimp only [t98425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137260_ok]
  decide +kernel
def t98424 : CertTree := (.branch false t137256 [(2,t137257),(4,t137258),(6,t137259)])
theorem t98424_ok : checkTreeNode 11 72 10 [4,1,0,7,0,2,0,6,3,8] [] [] t98424 = true := by
  dsimp only [t98424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137256_ok,t137257_ok,t137258_ok,t137259_ok]
  decide +kernel
def t98423 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t98423_ok : checkTreeNode 11 72 10 [4,1,0,0,0,2,6,9,3,7] [] [] t98423 = true := by
  decide +kernel
def t98422 : CertTree := (.advance 8 10 t137255)
theorem t98422_ok : checkTreeNode 11 72 10 [4,1,0,0,9,2,6,0,3,7] [] [] t98422 = true := by
  dsimp only [t98422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137255_ok]
  decide +kernel
def t98421 : CertTree := (.advance 8 10 t137254)
theorem t98421_ok : checkTreeNode 11 72 10 [4,1,0,9,0,2,6,0,3,7] [] [] t98421 = true := by
  dsimp only [t98421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137254_ok]
  decide +kernel
def t98420 : CertTree := (.conflictDup 1 3 8 10)
theorem t98420_ok : checkTreeNode 11 72 10 [4,1,9,0,0,2,6,0,3,7] [] [] t98420 = true := by
  decide +kernel
def t98419 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98419_ok : checkTreeNode 11 72 10 [4,1,0,0,0,2,6,0,3,7] [9] [] t98419 = true := by
  decide +kernel
def t98418 : CertTree := (.advance 8 10 t137253)
theorem t98418_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,0,9,3,7] [] [] t98418 = true := by
  dsimp only [t98418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137253_ok]
  decide +kernel
def t98417 : CertTree := (.advance 8 10 t137252)
theorem t98417_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,9,0,3,7] [] [] t98417 = true := by
  dsimp only [t98417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137252_ok]
  decide +kernel
def t98416 : CertTree := (.advance 8 10 t137251)
theorem t98416_ok : checkTreeNode 11 72 10 [4,1,0,9,6,2,0,0,3,7] [] [] t98416 = true := by
  dsimp only [t98416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137251_ok]
  decide +kernel
def t98415 : CertTree := (.conflictDup 1 3 8 10)
theorem t98415_ok : checkTreeNode 11 72 10 [4,1,9,0,6,2,0,0,3,7] [] [] t98415 = true := by
  decide +kernel
def t98414 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t98414_ok : checkTreeNode 11 72 10 [4,1,0,0,6,2,0,0,3,7] [9] [] t98414 = true := by
  decide +kernel
def t98413 : CertTree := (.conflictDup 5 7 7 9)
theorem t98413_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,9,8,3,7] [] [] t98413 = true := by
  decide +kernel
def t98412 : CertTree := (.conflictDup 4 6 7 9)
theorem t98412_ok : checkTreeNode 11 72 10 [4,1,0,6,9,2,0,8,3,7] [] [] t98412 = true := by
  decide +kernel
def t98411 : CertTree := (.conflictDup 1 3 8 10)
theorem t98411_ok : checkTreeNode 11 72 10 [4,1,9,6,0,2,0,8,3,7] [] [] t98411 = true := by
  decide +kernel
def t98410 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98410_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,0,8,3,7] [9] [] t98410 = true := by
  decide +kernel
def t98409 : CertTree := (.conflictDup 5 7 8 10)
theorem t98409_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,9,7,3,8] [] [] t98409 = true := by
  decide +kernel
def t98408 : CertTree := (.conflictDup 4 6 8 10)
theorem t98408_ok : checkTreeNode 11 72 10 [4,1,0,6,9,2,0,7,3,8] [] [] t98408 = true := by
  decide +kernel
def t98407 : CertTree := (.conflictDup 1 3 7 9)
theorem t98407_ok : checkTreeNode 11 72 10 [4,1,9,6,0,2,0,7,3,8] [] [] t98407 = true := by
  decide +kernel
def t98406 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98406_ok : checkTreeNode 11 72 10 [4,1,0,6,0,2,0,7,3,8] [9] [] t98406 = true := by
  decide +kernel
def t60496 : CertTree := (.branch false t98434 [(2,t98435),(4,t98436),(6,t98437),(7,t98438)])
theorem t60496_ok : checkTreeNode 11 72 9 [6,1,0,4,0,2,0,0,3,5] [] [] t60496 = true := by
  dsimp only [t60496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98434_ok,t98435_ok,t98436_ok,t98437_ok,t98438_ok]
  decide +kernel
def t60495 : CertTree := (.branch false t98430 [(2,t98431),(4,t98432),(6,t98433)])
theorem t60495_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,0,8,3,7] [] [] t60495 = true := by
  dsimp only [t60495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98430_ok,t98431_ok,t98432_ok,t98433_ok]
  decide +kernel
def t60494 : CertTree := (.conflictDup 5 7 8 10)
theorem t60494_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,8,0,3,7] [] [] t60494 = true := by
  decide +kernel
def t60493 : CertTree := (.conflictDup 4 6 8 10)
theorem t60493_ok : checkTreeNode 11 72 9 [5,1,0,4,8,2,0,0,3,7] [] [] t60493 = true := by
  decide +kernel
def t60492 : CertTree := (.dual 10000 [(556,p 0x4d120e61a2948),(555,p 0x4cf1ce61a2948),(556,p 0x133c7398314a),(2777,p 0x113c7398314a)] [])
theorem t60492_ok : checkTreeNode 11 72 9 [5,1,8,4,0,2,0,0,3,7] [] [] t60492 = true := by
  decide +kernel
def t60491 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60491_ok : checkTreeNode 11 72 9 [5,1,0,4,0,2,0,0,3,7] [8] [] t60491 = true := by
  decide +kernel
def t60490 : CertTree := (.conflictDup 5 7 7 9)
theorem t60490_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,8,7,3,6] [] [] t60490 = true := by
  decide +kernel
def t60489 : CertTree := (.conflictDup 4 6 7 9)
theorem t60489_ok : checkTreeNode 11 72 9 [4,1,0,0,8,2,0,7,3,6] [] [] t60489 = true := by
  decide +kernel
def t60488 : CertTree := (.advance 8 10 t98429)
theorem t60488_ok : checkTreeNode 11 72 9 [4,1,0,8,0,2,0,7,3,6] [] [] t60488 = true := by
  dsimp only [t60488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98429_ok]
  decide +kernel
def t60487 : CertTree := (.conflictDup 1 3 8 10)
theorem t60487_ok : checkTreeNode 11 72 9 [4,1,8,0,0,2,0,7,3,6] [] [] t60487 = true := by
  decide +kernel
def t60486 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60486_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,0,7,3,6] [8] [] t60486 = true := by
  decide +kernel
def t60485 : CertTree := (.advance 8 10 t98428)
theorem t60485_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,8,3,6] [] [] t60485 = true := by
  dsimp only [t60485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98428_ok]
  decide +kernel
def t60484 : CertTree := (.advance 8 10 t98427)
theorem t60484_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,8,0,3,6] [] [] t60484 = true := by
  dsimp only [t60484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98427_ok]
  decide +kernel
def t60483 : CertTree := (.advance 8 10 t98426)
theorem t60483_ok : checkTreeNode 11 72 9 [4,1,0,7,8,2,0,0,3,6] [] [] t60483 = true := by
  dsimp only [t60483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98426_ok]
  decide +kernel
def t60482 : CertTree := (.conflictDup 1 3 8 10)
theorem t60482_ok : checkTreeNode 11 72 9 [4,1,8,7,0,2,0,0,3,6] [] [] t60482 = true := by
  decide +kernel
def t60481 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60481_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,0,3,6] [8] [] t60481 = true := by
  decide +kernel
def t60480 : CertTree := (.conflictDup 5 7 8 10)
theorem t60480_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,8,6,3,7] [] [] t60480 = true := by
  decide +kernel
def t60479 : CertTree := (.conflictDup 4 6 8 10)
theorem t60479_ok : checkTreeNode 11 72 9 [4,1,0,0,8,2,0,6,3,7] [] [] t60479 = true := by
  decide +kernel
def t60478 : CertTree := (.advance 7 9 t98425)
theorem t60478_ok : checkTreeNode 11 72 9 [4,1,0,8,0,2,0,6,3,7] [] [] t60478 = true := by
  dsimp only [t60478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98425_ok]
  decide +kernel
def t60477 : CertTree := (.conflictDup 1 3 7 9)
theorem t60477_ok : checkTreeNode 11 72 9 [4,1,8,0,0,2,0,6,3,7] [] [] t60477 = true := by
  decide +kernel
def t60476 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t60476_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,0,6,3,7] [8] [] t60476 = true := by
  decide +kernel
def t60475 : CertTree := (.advance 7 9 t98424)
theorem t60475_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,6,3,8] [] [] t60475 = true := by
  dsimp only [t60475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98424_ok]
  decide +kernel
def t60474 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t60474_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,8,6,3,0] [] [] t60474 = true := by
  decide +kernel
def t60473 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t60473_ok : checkTreeNode 11 72 9 [4,1,0,7,8,2,0,6,3,0] [] [] t60473 = true := by
  decide +kernel
def t60472 : CertTree := (.conflictDup 1 3 7 9)
theorem t60472_ok : checkTreeNode 11 72 9 [4,1,8,7,0,2,0,6,3,0] [] [] t60472 = true := by
  decide +kernel
def t60471 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60471_ok : checkTreeNode 11 72 9 [4,1,0,7,0,2,0,6,3,0] [8] [] t60471 = true := by
  decide +kernel
def t60470 : CertTree := (.branch false t98419 [(2,t98420),(3,t98421),(4,t98422),(7,t98423)])
theorem t60470_ok : checkTreeNode 11 72 9 [4,1,0,0,0,2,6,0,3,7] [] [] t60470 = true := by
  dsimp only [t60470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98419_ok,t98420_ok,t98421_ok,t98422_ok,t98423_ok]
  decide +kernel
def t60469 : CertTree := (.branch false t98414 [(2,t98415),(3,t98416),(6,t98417),(7,t98418)])
theorem t60469_ok : checkTreeNode 11 72 9 [4,1,0,0,6,2,0,0,3,7] [] [] t60469 = true := by
  dsimp only [t60469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98414_ok,t98415_ok,t98416_ok,t98417_ok,t98418_ok]
  decide +kernel
def t60468 : CertTree := (.branch false t98410 [(2,t98411),(4,t98412),(6,t98413)])
theorem t60468_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,0,8,3,7] [] [] t60468 = true := by
  dsimp only [t60468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98410_ok,t98411_ok,t98412_ok,t98413_ok]
  decide +kernel
def t60467 : CertTree := (.conflictDup 5 7 8 10)
theorem t60467_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,8,0,3,7] [] [] t60467 = true := by
  decide +kernel
def t60466 : CertTree := (.conflictDup 4 6 8 10)
theorem t60466_ok : checkTreeNode 11 72 9 [4,1,0,6,8,2,0,0,3,7] [] [] t60466 = true := by
  decide +kernel
def t60465 : CertTree := (.dual 10000 [(556,p 0x4d120e61a2948),(555,p 0x4cf1ce61a2948),(556,p 0x133c7398314a),(2777,p 0x113c7398314a)] [])
theorem t60465_ok : checkTreeNode 11 72 9 [4,1,8,6,0,2,0,0,3,7] [] [] t60465 = true := by
  decide +kernel
def t60464 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60464_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,0,0,3,7] [8] [] t60464 = true := by
  decide +kernel
def t60463 : CertTree := (.branch false t98406 [(2,t98407),(4,t98408),(6,t98409)])
theorem t60463_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,0,7,3,8] [] [] t60463 = true := by
  dsimp only [t60463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98406_ok,t98407_ok,t98408_ok,t98409_ok]
  decide +kernel
def t60462 : CertTree := (.conflictDup 5 7 7 9)
theorem t60462_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,8,7,3,0] [] [] t60462 = true := by
  decide +kernel
def t60461 : CertTree := (.conflictDup 4 6 7 9)
theorem t60461_ok : checkTreeNode 11 72 9 [4,1,0,6,8,2,0,7,3,0] [] [] t60461 = true := by
  decide +kernel
def t60460 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60460_ok : checkTreeNode 11 72 9 [4,1,8,6,0,2,0,7,3,0] [] [] t60460 = true := by
  decide +kernel
def t60459 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t60459_ok : checkTreeNode 11 72 9 [4,1,0,6,0,2,0,7,3,0] [8] [] t60459 = true := by
  decide +kernel
def t30852 : CertTree := (.advance 8 10 t60496)
theorem t30852_ok : checkTreeNode 11 72 8 [6,1,0,4,0,2,0,0,3,5] [] [] t30852 = true := by
  dsimp only [t30852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60496_ok]
  decide +kernel
def t30851 : CertTree := (.branch false t60491 [(2,t60492),(4,t60493),(6,t60494),(7,t60495)])
theorem t30851_ok : checkTreeNode 11 72 8 [5,1,0,4,0,2,0,0,3,7] [] [] t30851 = true := by
  dsimp only [t30851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60491_ok,t60492_ok,t60493_ok,t60494_ok,t60495_ok]
  decide +kernel
def t30850 : CertTree := (.dual 10003 [(417,p 0x15294914a41528e626414834618830c2),(416,p 0x15294914a41324e61e314824418820c2),(417,p 0x15294914a41120e61a314824418820c2)] [])
theorem t30850_ok : checkTreeNode 11 72 8 [5,1,0,4,0,2,0,7,3,0] [] [] t30850 = true := by
  decide +kernel
def t30849 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t30849_ok : checkTreeNode 11 72 8 [5,1,0,4,0,2,7,0,3,0] [] [] t30849 = true := by
  decide +kernel
def t30848 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30848_ok : checkTreeNode 11 72 8 [5,1,0,4,7,2,0,0,3,0] [] [] t30848 = true := by
  decide +kernel
def t30847 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30847_ok : checkTreeNode 11 72 8 [5,1,7,4,0,2,0,0,3,0] [] [] t30847 = true := by
  decide +kernel
def t30846 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30846_ok : checkTreeNode 11 72 8 [5,1,0,4,0,2,0,0,3,0] [7] [] t30846 = true := by
  decide +kernel
def t30845 : CertTree := (.branch false t60486 [(2,t60487),(3,t60488),(4,t60489),(6,t60490)])
theorem t30845_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,7,3,6] [] [] t30845 = true := by
  dsimp only [t30845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60486_ok,t60487_ok,t60488_ok,t60489_ok,t60490_ok]
  decide +kernel
def t30844 : CertTree := (.conflictDup 5 7 8 10)
theorem t30844_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,7,0,3,6] [] [] t30844 = true := by
  decide +kernel
def t30843 : CertTree := (.conflictDup 4 6 8 10)
theorem t30843_ok : checkTreeNode 11 72 8 [4,1,0,0,7,2,0,0,3,6] [] [] t30843 = true := by
  decide +kernel
def t30842 : CertTree := (.branch false t60481 [(2,t60482),(4,t60483),(6,t60484),(7,t60485)])
theorem t30842_ok : checkTreeNode 11 72 8 [4,1,0,7,0,2,0,0,3,6] [] [] t30842 = true := by
  dsimp only [t30842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60481_ok,t60482_ok,t60483_ok,t60484_ok,t60485_ok]
  decide +kernel
def t30841 : CertTree := (.dual 4 [(1,p 0x54f1ce61a2108),(1,p 0x44f1ce61a2108),(2,p 0x2108)] [])
theorem t30841_ok : checkTreeNode 11 72 8 [4,1,7,0,0,2,0,0,3,6] [] [] t30841 = true := by
  decide +kernel
def t30840 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t30840_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,0,3,6] [7] [] t30840 = true := by
  decide +kernel
def t30839 : CertTree := (.branch false t60476 [(2,t60477),(3,t60478),(4,t60479),(6,t60480)])
theorem t30839_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,6,3,7] [] [] t30839 = true := by
  dsimp only [t30839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60476_ok,t60477_ok,t60478_ok,t60479_ok,t60480_ok]
  decide +kernel
def t30838 : CertTree := (.conflictDup 5 7 7 9)
theorem t30838_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,7,6,3,0] [] [] t30838 = true := by
  decide +kernel
def t30837 : CertTree := (.conflictDup 4 6 7 9)
theorem t30837_ok : checkTreeNode 11 72 8 [4,1,0,0,7,2,0,6,3,0] [] [] t30837 = true := by
  decide +kernel
def t30836 : CertTree := (.branch false t60471 [(2,t60472),(4,t60473),(6,t60474),(9,t60475)])
theorem t30836_ok : checkTreeNode 11 72 8 [4,1,0,7,0,2,0,6,3,0] [] [] t30836 = true := by
  dsimp only [t30836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60471_ok,t60472_ok,t60473_ok,t60474_ok,t60475_ok]
  decide +kernel
def t30835 : CertTree := (.dual 16 [(1,p 0x15294914a41324e61e68c41862082102),(1,p 0xa94a48a520890730f24420c2104),(1,p 0xa94a48a52078e730d24420c2104),(1,p 0x2a52923c7398314a),(5,p 0x5294)] [])
theorem t30835_ok : checkTreeNode 11 72 8 [4,1,7,0,0,2,0,6,3,0] [] [] t30835 = true := by
  decide +kernel
def t30834 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t30834_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,0,6,3,0] [7] [] t30834 = true := by
  decide +kernel
def t30833 : CertTree := (.advance 5 7 t60470)
theorem t30833_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,6,0,3,7] [] [] t30833 = true := by
  dsimp only [t30833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60470_ok]
  decide +kernel
def t30832 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t30832_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,6,7,3,0] [] [] t30832 = true := by
  decide +kernel
def t30831 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30831_ok : checkTreeNode 11 72 8 [4,1,0,0,7,2,6,0,3,0] [] [] t30831 = true := by
  decide +kernel
def t30830 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t30830_ok : checkTreeNode 11 72 8 [4,1,0,7,0,2,6,0,3,0] [] [] t30830 = true := by
  decide +kernel
def t30829 : CertTree := (.conflictDup 1 3 5 7)
theorem t30829_ok : checkTreeNode 11 72 8 [4,1,7,0,0,2,6,0,3,0] [] [] t30829 = true := by
  decide +kernel
def t30828 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t30828_ok : checkTreeNode 11 72 8 [4,1,0,0,0,2,6,0,3,0] [7] [] t30828 = true := by
  decide +kernel
def t30827 : CertTree := (.advance 4 6 t60469)
theorem t30827_ok : checkTreeNode 11 72 8 [4,1,0,0,6,2,0,0,3,7] [] [] t30827 = true := by
  dsimp only [t30827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60469_ok]
  decide +kernel
def t30826 : CertTree := (.dual 10002 [(702,p 0x15294914a41528e612728f34618830c2),(175,p 0x15294914a41120e60e728d1c318818c2),(351,p 0x54a52478e73091c318818c2),(5263,p 0x5294)] [])
theorem t30826_ok : checkTreeNode 11 72 8 [4,1,0,0,6,2,0,7,3,0] [] [] t30826 = true := by
  decide +kernel
def t30825 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30825_ok : checkTreeNode 11 72 8 [4,1,0,0,6,2,7,0,3,0] [] [] t30825 = true := by
  decide +kernel
def t30824 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30824_ok : checkTreeNode 11 72 8 [4,1,0,7,6,2,0,0,3,0] [] [] t30824 = true := by
  decide +kernel
def t30823 : CertTree := (.conflictDup 1 3 4 6)
theorem t30823_ok : checkTreeNode 11 72 8 [4,1,7,0,6,2,0,0,3,0] [] [] t30823 = true := by
  decide +kernel
def t30822 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t30822_ok : checkTreeNode 11 72 8 [4,1,0,0,6,2,0,0,3,0] [7] [] t30822 = true := by
  decide +kernel
def t30821 : CertTree := (.branch false t60464 [(2,t60465),(4,t60466),(6,t60467),(7,t60468)])
theorem t30821_ok : checkTreeNode 11 72 8 [4,1,0,6,0,2,0,0,3,7] [] [] t30821 = true := by
  dsimp only [t30821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60464_ok,t60465_ok,t60466_ok,t60467_ok,t60468_ok]
  decide +kernel
def t30820 : CertTree := (.branch false t60459 [(2,t60460),(4,t60461),(6,t60462),(9,t60463)])
theorem t30820_ok : checkTreeNode 11 72 8 [4,1,0,6,0,2,0,7,3,0] [] [] t30820 = true := by
  dsimp only [t30820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60459_ok,t60460_ok,t60461_ok,t60462_ok,t60463_ok]
  decide +kernel
def t30819 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t30819_ok : checkTreeNode 11 72 8 [4,1,0,6,0,2,7,0,3,0] [] [] t30819 = true := by
  decide +kernel
def t30818 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30818_ok : checkTreeNode 11 72 8 [4,1,0,6,7,2,0,0,3,0] [] [] t30818 = true := by
  decide +kernel
def t30817 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30817_ok : checkTreeNode 11 72 8 [4,1,7,6,0,2,0,0,3,0] [] [] t30817 = true := by
  decide +kernel
def t30816 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30816_ok : checkTreeNode 11 72 8 [4,1,0,6,0,2,0,0,3,0] [7] [] t30816 = true := by
  decide +kernel
def t12837 : CertTree := (.dual 10001 [(769,p 0x2a49cc3462904883107),(1539,p 0x2239cc3462904883105),(769,p 0xa5285),(1538,p 0x5)] [])
theorem t12837_ok : checkTreeNode 11 72 7 [0,1,0,4,0,2,0,6,3,5] [] [] t12837 = true := by
  decide +kernel
def t12836 : CertTree := (.conflictDup 5 7 8 10)
theorem t12836_ok : checkTreeNode 11 72 7 [0,1,0,4,0,2,6,0,3,5] [] [] t12836 = true := by
  decide +kernel
def t12835 : CertTree := (.conflictDup 4 6 8 10)
theorem t12835_ok : checkTreeNode 11 72 7 [0,1,0,4,6,2,0,0,3,5] [] [] t12835 = true := by
  decide +kernel
def t12834 : CertTree := (.dual 30 [(1,p 0x55528e622394818a30a510b),(2,p 0x2aa90730f18a40a5189),(2,p 0x153c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12834_ok : checkTreeNode 11 72 7 [0,1,6,4,0,2,0,0,3,5] [] [] t12834 = true := by
  decide +kernel
def t12833 : CertTree := (.advance 0 2 t30852)
theorem t12833_ok : checkTreeNode 11 72 7 [6,1,0,4,0,2,0,0,3,5] [] [] t12833 = true := by
  dsimp only [t12833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30852_ok]
  decide +kernel
def t12832 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12832_ok : checkTreeNode 11 72 7 [0,1,0,4,0,2,0,0,3,5] [6] [] t12832 = true := by
  decide +kernel
def t12831 : CertTree := (.branch false t30846 [(2,t30847),(4,t30848),(6,t30849),(7,t30850),(9,t30851)])
theorem t12831_ok : checkTreeNode 11 72 7 [5,1,0,4,0,2,0,0,3,0] [] [] t12831 = true := by
  dsimp only [t12831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30846_ok,t30847_ok,t30848_ok,t30849_ok,t30850_ok,t30851_ok]
  decide +kernel
def t12830 : CertTree := (.branch false t30840 [(2,t30841),(3,t30842),(4,t30843),(6,t30844),(7,t30845)])
theorem t12830_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,0,0,3,6] [] [] t12830 = true := by
  dsimp only [t12830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30840_ok,t30841_ok,t30842_ok,t30843_ok,t30844_ok,t30845_ok]
  decide +kernel
def t12829 : CertTree := (.branch false t30834 [(2,t30835),(3,t30836),(4,t30837),(6,t30838),(9,t30839)])
theorem t12829_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,0,6,3,0] [] [] t12829 = true := by
  dsimp only [t12829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30834_ok,t30835_ok,t30836_ok,t30837_ok,t30838_ok,t30839_ok]
  decide +kernel
def t12828 : CertTree := (.branch false t30828 [(2,t30829),(3,t30830),(4,t30831),(7,t30832),(9,t30833)])
theorem t12828_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,6,0,3,0] [] [] t12828 = true := by
  dsimp only [t12828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30828_ok,t30829_ok,t30830_ok,t30831_ok,t30832_ok,t30833_ok]
  decide +kernel
def t12827 : CertTree := (.branch false t30822 [(2,t30823),(3,t30824),(6,t30825),(7,t30826),(9,t30827)])
theorem t12827_ok : checkTreeNode 11 72 7 [4,1,0,0,6,2,0,0,3,0] [] [] t12827 = true := by
  dsimp only [t12827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30822_ok,t30823_ok,t30824_ok,t30825_ok,t30826_ok,t30827_ok]
  decide +kernel
def t12826 : CertTree := (.branch false t30816 [(2,t30817),(4,t30818),(6,t30819),(7,t30820),(9,t30821)])
theorem t12826_ok : checkTreeNode 11 72 7 [4,1,0,6,0,2,0,0,3,0] [] [] t12826 = true := by
  dsimp only [t12826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30816_ok,t30817_ok,t30818_ok,t30819_ok,t30820_ok,t30821_ok]
  decide +kernel
def t12825 : CertTree := (.dual 4 [(1,p 0xa94a4933c73986962106),(1,p 0x2a52924cf1ce6162108)] [])
theorem t12825_ok : checkTreeNode 11 72 7 [4,1,6,0,0,2,0,0,3,0] [] [] t12825 = true := by
  decide +kernel
def t12824 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f34518828c2),(2,p 0x54a524aaa41cc3cd2c418820c2),(2,p 0x54a524a9e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t12824_ok : checkTreeNode 11 72 7 [4,1,0,0,0,2,0,0,3,0] [6] [] t12824 = true := by
  decide +kernel
def t4069 : CertTree := (.branch false t12832 [(0,t12833),(2,t12834),(4,t12835),(6,t12836),(7,t12837)])
theorem t4069_ok : checkTreeNode 11 72 6 [0,1,0,4,0,2,0,0,3,5] [] [] t4069 = true := by
  dsimp only [t4069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12832_ok,t12833_ok,t12834_ok,t12835_ok,t12836_ok,t12837_ok]
  decide +kernel
def t4068 : CertTree := (.dual 10006 [(455,p 0x2a529229482a51cc44829068c310d),(909,p 0x2a529229482641cc3462904883107),(1818,p 0x14a505),(909,p 0x14a503)] [])
theorem t4068_ok : checkTreeNode 11 72 6 [0,1,0,4,0,2,0,5,3,0] [] [] t4068 = true := by
  decide +kernel
def t4067 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c729058a3109),(2,p 0xa94a485)] [])
theorem t4067_ok : checkTreeNode 11 72 6 [0,1,0,4,0,2,5,0,3,0] [] [] t4067 = true := by
  decide +kernel
def t4066 : CertTree := (.dual 2 [(1,p 0xa94a4933c73983863105)] [])
theorem t4066_ok : checkTreeNode 11 72 6 [0,1,0,4,5,2,0,0,3,0] [] [] t4066 = true := by
  decide +kernel
def t4065 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t4065_ok : checkTreeNode 11 72 6 [0,1,5,4,0,2,0,0,3,0] [] [] t4065 = true := by
  decide +kernel
def t4064 : CertTree := (.advance 0 2 t12831)
theorem t4064_ok : checkTreeNode 11 72 6 [5,1,0,4,0,2,0,0,3,0] [] [] t4064 = true := by
  dsimp only [t4064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12831_ok]
  decide +kernel
def t4063 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t4063_ok : checkTreeNode 11 72 6 [0,1,0,4,0,2,0,0,3,0] [5] [] t4063 = true := by
  decide +kernel
def t4062 : CertTree := (.branch false t12824 [(2,t12825),(3,t12826),(4,t12827),(6,t12828),(7,t12829),(9,t12830)])
theorem t4062_ok : checkTreeNode 11 72 6 [4,1,0,0,0,2,0,0,3,0] [] [] t4062 = true := by
  dsimp only [t4062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12824_ok,t12825_ok,t12826_ok,t12827_ok,t12828_ok,t12829_ok,t12830_ok]
  decide +kernel
def t961 : CertTree := (.dual 10002 [(1667,p 0x54a52452904c939869a4883107),(833,p 0xa94a48a5206923863105),(833,p 0x54a5246884205),(834,p 0x14a505)] [])
theorem t961_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,0,4,3,0] [] [] t961 = true := by
  decide +kernel
def t960 : CertTree := (.dual 10001 [(294,p 0x54a524a94838a41889e68c3109),(662,p 0x54a524a94838a41879e4883109),(1103,p 0xa94a4884206923863105),(441,p 0x54a5245923863105),(147,p 0x54a5245884205),(441,p 0x152949084205),(956,p 0x14a505)] [])
theorem t960_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,4,0,3,0] [] [] t960 = true := by
  decide +kernel
def t959 : CertTree := (.dual 9999 [(571,p 0x54a524aaa51cc28e51e68c310d),(858,p 0x54a524a9e39cc1ce51a3863107),(285,p 0xa94a4884203863105),(286,p 0x294a108405),(2857,p 0x14a503)] [])
theorem t959_ok : checkTreeNode 11 72 5 [0,1,0,0,4,2,0,0,3,0] [] [] t959 = true := by
  decide +kernel
def t958 : CertTree := (.branch false t4063 [(0,t4064),(2,t4065),(4,t4066),(6,t4067),(7,t4068),(9,t4069)])
theorem t958_ok : checkTreeNode 11 72 5 [0,1,0,4,0,2,0,0,3,0] [] [] t958 = true := by
  dsimp only [t958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4063_ok,t4064_ok,t4065_ok,t4066_ok,t4067_ok,t4068_ok,t4069_ok]
  decide +kernel
def t957 : CertTree := (.dual 16 [(1,p 0x54a524aa649cc3cd18830c4109),(1,p 0x54a524aa241cc3c91083084107),(1,p 0x54a524a9e39cc3491083084107),(1,p 0x2a529244f1ce60c5287),(3,p 0x14a503),(2,p 0x5294)] [])
theorem t957_ok : checkTreeNode 11 72 5 [0,1,4,0,0,2,0,0,3,0] [] [] t957 = true := by
  decide +kernel
def t956 : CertTree := (.advance 0 2 t4062)
theorem t956_ok : checkTreeNode 11 72 5 [4,1,0,0,0,2,0,0,3,0] [] [] t956 = true := by
  dsimp only [t956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4062_ok]
  decide +kernel
end Pure11L72
