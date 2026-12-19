import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227519 : CertTree := (.conflictDup 1 4 7 9)
theorem t227519_ok : checkTreeNode 11 72 16 [2,1,11,7,9,8,5,15,4,6] [] [] t227519 = true := by
  decide +kernel
def t227518 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227518_ok : checkTreeNode 11 72 16 [2,1,11,7,9,8,5,0,4,6] [15] [] t227518 = true := by
  decide +kernel
def t223949 : CertTree := (.branch false t227518 [(7,t227519)])
theorem t223949_ok : checkTreeNode 11 72 15 [2,1,11,7,9,8,5,0,4,6] [] [] t223949 = true := by
  dsimp only [t223949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227518_ok,t227519_ok]
  decide +kernel
def t223948 : CertTree := (.conflictDup 0 4 7 10)
theorem t223948_ok : checkTreeNode 11 72 15 [2,1,7,14,6,12,5,11,4,9] [] [] t223948 = true := by
  decide +kernel
def t223947 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223947_ok : checkTreeNode 11 72 15 [2,1,7,0,6,12,5,11,4,9] [14] [] t223947 = true := by
  decide +kernel
def t215511 : CertTree := (.advance 0 3 t223949)
theorem t215511_ok : checkTreeNode 11 72 14 [2,1,11,7,9,8,5,0,4,6] [] [] t215511 = true := by
  dsimp only [t215511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223949_ok]
  decide +kernel
def t215510 : CertTree := (.conflictDup 5 7 7 10)
theorem t215510_ok : checkTreeNode 11 72 14 [2,1,0,7,9,13,5,6,4,8] [] [] t215510 = true := by
  decide +kernel
def t215509 : CertTree := (.conflictDup 0 4 6 10)
theorem t215509_ok : checkTreeNode 11 72 14 [2,1,13,7,9,0,5,6,4,8] [] [] t215509 = true := by
  decide +kernel
def t215508 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215508_ok : checkTreeNode 11 72 14 [2,1,0,7,9,0,5,6,4,8] [13] [] t215508 = true := by
  decide +kernel
def t215507 : CertTree := (.branch false t223947 [(3,t223948)])
theorem t215507_ok : checkTreeNode 11 72 14 [2,1,7,0,6,12,5,11,4,9] [] [] t215507 = true := by
  dsimp only [t215507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223947_ok,t223948_ok]
  decide +kernel
def t198272 : CertTree := (.advance 5 7 t215511)
theorem t198272_ok : checkTreeNode 11 72 13 [2,1,11,7,9,8,5,0,4,6] [] [] t198272 = true := by
  dsimp only [t198272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215511_ok]
  decide +kernel
def t198271 : CertTree := (.branch false t215508 [(2,t215509),(5,t215510)])
theorem t198271_ok : checkTreeNode 11 72 13 [2,1,0,7,9,0,5,6,4,8] [] [] t198271 = true := by
  dsimp only [t198271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215508_ok,t215509_ok,t215510_ok]
  decide +kernel
def t198270 : CertTree := (.advance 8 10 t215507)
theorem t198270_ok : checkTreeNode 11 72 13 [2,1,7,0,6,12,5,11,4,9] [] [] t198270 = true := by
  dsimp only [t198270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215507_ok]
  decide +kernel
def t198269 : CertTree := (.conflictDup 1 4 6 9)
theorem t198269_ok : checkTreeNode 11 72 13 [2,1,7,12,6,0,5,11,4,9] [] [] t198269 = true := by
  decide +kernel
def t198268 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198268_ok : checkTreeNode 11 72 13 [2,1,7,0,6,0,5,11,4,9] [12] [] t198268 = true := by
  decide +kernel
def t198267 : CertTree := (.conflictDup 5 7 7 9)
theorem t198267_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,5,12,4,9] [] [] t198267 = true := by
  decide +kernel
def t198266 : CertTree := (.conflictDup 0 4 4 7)
theorem t198266_ok : checkTreeNode 11 72 13 [2,1,7,12,6,11,5,0,4,9] [] [] t198266 = true := by
  decide +kernel
def t198265 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t198265_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,5,0,4,9] [12] [] t198265 = true := by
  decide +kernel
def t170636 : CertTree := (.conflictDup 4 6 7 9)
theorem t170636_ok : checkTreeNode 11 72 12 [2,1,0,9,8,7,5,11,4,6] [] [] t170636 = true := by
  decide +kernel
def t170635 : CertTree := (.conflictDup 1 3 5 7)
theorem t170635_ok : checkTreeNode 11 72 12 [2,1,11,9,8,7,5,0,4,6] [] [] t170635 = true := by
  decide +kernel
def t170634 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170634_ok : checkTreeNode 11 72 12 [2,1,0,9,8,7,5,0,4,6] [11] [] t170634 = true := by
  decide +kernel
def t170633 : CertTree := (.conflictDup 3 5 7 10)
theorem t170633_ok : checkTreeNode 11 72 12 [2,1,0,8,11,7,5,9,4,6] [] [] t170633 = true := by
  decide +kernel
def t170632 : CertTree := (.conflictDup 2 4 7 10)
theorem t170632_ok : checkTreeNode 11 72 12 [2,1,11,8,0,7,5,9,4,6] [] [] t170632 = true := by
  decide +kernel
def t170631 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170631_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,5,9,4,6] [11] [] t170631 = true := by
  decide +kernel
def t170630 : CertTree := (.conflictDup 4 7 7 10)
theorem t170630_ok : checkTreeNode 11 72 12 [2,1,0,8,9,7,5,11,4,6] [] [] t170630 = true := by
  decide +kernel
def t170629 : CertTree := (.conflictDup 1 3 5 7)
theorem t170629_ok : checkTreeNode 11 72 12 [2,1,11,8,9,7,5,0,4,6] [] [] t170629 = true := by
  decide +kernel
def t170628 : CertTree := (.dual 9999 [(833,p 0x54a41c4a0c24418820c2),(1667,p 0x4a101c318818c2)] [])
theorem t170628_ok : checkTreeNode 11 72 12 [2,1,0,8,9,7,5,0,4,6] [11] [] t170628 = true := by
  decide +kernel
def t170627 : CertTree := (.conflictDup 4 6 7 10)
theorem t170627_ok : checkTreeNode 11 72 12 [2,1,0,9,7,11,5,8,4,6] [] [] t170627 = true := by
  decide +kernel
def t170626 : CertTree := (.conflictDup 1 3 7 9)
theorem t170626_ok : checkTreeNode 11 72 12 [2,1,11,9,7,0,5,8,4,6] [] [] t170626 = true := by
  decide +kernel
def t170625 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170625_ok : checkTreeNode 11 72 12 [2,1,0,9,7,0,5,8,4,6] [11] [] t170625 = true := by
  decide +kernel
def t170624 : CertTree := (.conflictDup 4 6 7 9)
theorem t170624_ok : checkTreeNode 11 72 12 [2,1,0,9,7,8,5,11,4,6] [] [] t170624 = true := by
  decide +kernel
def t170623 : CertTree := (.conflictDup 2 4 4 7)
theorem t170623_ok : checkTreeNode 11 72 12 [2,1,11,9,7,8,5,0,4,6] [] [] t170623 = true := by
  decide +kernel
def t170622 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170622_ok : checkTreeNode 11 72 12 [2,1,0,9,7,8,5,0,4,6] [11] [] t170622 = true := by
  decide +kernel
def t170621 : CertTree := (.conflictDup 4 6 6 9)
theorem t170621_ok : checkTreeNode 11 72 12 [2,1,0,8,7,11,5,9,4,6] [] [] t170621 = true := by
  decide +kernel
def t170620 : CertTree := (.conflictDup 2 4 7 10)
theorem t170620_ok : checkTreeNode 11 72 12 [2,1,11,8,7,0,5,9,4,6] [] [] t170620 = true := by
  decide +kernel
def t170619 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170619_ok : checkTreeNode 11 72 12 [2,1,0,8,7,0,5,9,4,6] [11] [] t170619 = true := by
  decide +kernel
def t170618 : CertTree := (.conflictDup 4 7 7 10)
theorem t170618_ok : checkTreeNode 11 72 12 [2,1,0,8,7,9,5,11,4,6] [] [] t170618 = true := by
  decide +kernel
def t170617 : CertTree := (.conflictDup 0 3 5 7)
theorem t170617_ok : checkTreeNode 11 72 12 [2,1,11,8,7,9,5,0,4,6] [] [] t170617 = true := by
  decide +kernel
def t170616 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t170616_ok : checkTreeNode 11 72 12 [2,1,0,8,7,9,5,0,4,6] [11] [] t170616 = true := by
  decide +kernel
def t170615 : CertTree := (.conflictDup 3 5 7 10)
theorem t170615_ok : checkTreeNode 11 72 12 [2,1,0,7,11,9,5,8,4,6] [] [] t170615 = true := by
  decide +kernel
def t170614 : CertTree := (.conflictDup 2 4 7 10)
theorem t170614_ok : checkTreeNode 11 72 12 [2,1,11,7,0,9,5,8,4,6] [] [] t170614 = true := by
  decide +kernel
def t170613 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170613_ok : checkTreeNode 11 72 12 [2,1,0,7,0,9,5,8,4,6] [11] [] t170613 = true := by
  decide +kernel
def t170612 : CertTree := (.conflictDup 3 5 5 7)
theorem t170612_ok : checkTreeNode 11 72 12 [2,1,0,7,9,11,5,8,4,6] [] [] t170612 = true := by
  decide +kernel
def t170611 : CertTree := (.conflictDup 2 4 7 10)
theorem t170611_ok : checkTreeNode 11 72 12 [2,1,11,7,9,0,5,8,4,6] [] [] t170611 = true := by
  decide +kernel
def t170610 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170610_ok : checkTreeNode 11 72 12 [2,1,0,7,9,0,5,8,4,6] [11] [] t170610 = true := by
  decide +kernel
def t170609 : CertTree := (.conflictDup 3 5 6 8)
theorem t170609_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,5,11,4,6] [] [] t170609 = true := by
  decide +kernel
def t170608 : CertTree := (.advance 1 3 t198272)
theorem t170608_ok : checkTreeNode 11 72 12 [2,1,11,7,9,8,5,0,4,6] [] [] t170608 = true := by
  dsimp only [t170608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198272_ok]
  decide +kernel
def t170607 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t170607_ok : checkTreeNode 11 72 12 [2,1,0,7,9,8,5,0,4,6] [11] [] t170607 = true := by
  decide +kernel
def t170606 : CertTree := (.conflictDup 4 6 7 10)
theorem t170606_ok : checkTreeNode 11 72 12 [2,1,0,7,8,11,5,9,4,6] [] [] t170606 = true := by
  decide +kernel
def t170605 : CertTree := (.conflictDup 1 4 7 10)
theorem t170605_ok : checkTreeNode 11 72 12 [2,1,11,7,8,0,5,9,4,6] [] [] t170605 = true := by
  decide +kernel
def t170604 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170604_ok : checkTreeNode 11 72 12 [2,1,0,7,8,0,5,9,4,6] [11] [] t170604 = true := by
  decide +kernel
def t170603 : CertTree := (.conflictDup 3 5 7 9)
theorem t170603_ok : checkTreeNode 11 72 12 [2,1,0,7,8,9,5,11,4,6] [] [] t170603 = true := by
  decide +kernel
def t170602 : CertTree := (.conflictDup 0 3 5 7)
theorem t170602_ok : checkTreeNode 11 72 12 [2,1,11,7,8,9,5,0,4,6] [] [] t170602 = true := by
  decide +kernel
def t170601 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t170601_ok : checkTreeNode 11 72 12 [2,1,0,7,8,9,5,0,4,6] [11] [] t170601 = true := by
  decide +kernel
def t170600 : CertTree := (.advance 8 10 t198271)
theorem t170600_ok : checkTreeNode 11 72 12 [2,1,0,7,9,0,5,6,4,8] [] [] t170600 = true := by
  dsimp only [t170600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198271_ok]
  decide +kernel
def t170599 : CertTree := (.branch false t198268 [(3,t198269),(5,t198270)])
theorem t170599_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,5,11,4,9] [] [] t170599 = true := by
  dsimp only [t170599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198268_ok,t198269_ok,t198270_ok]
  decide +kernel
def t170598 : CertTree := (.branch false t198265 [(3,t198266),(7,t198267)])
theorem t170598_ok : checkTreeNode 11 72 12 [2,1,7,0,6,11,5,0,4,9] [] [] t170598 = true := by
  dsimp only [t170598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198265_ok,t198266_ok,t198267_ok]
  decide +kernel
def t170597 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t170597_ok : checkTreeNode 11 72 12 [2,1,7,11,6,0,5,0,4,9] [] [] t170597 = true := by
  decide +kernel
def t170596 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t170596_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,5,0,4,9] [11] [] t170596 = true := by
  decide +kernel
def t134618 : CertTree := (.branch false t170634 [(2,t170635),(7,t170636)])
theorem t134618_ok : checkTreeNode 11 72 11 [2,1,0,9,8,7,5,0,4,6] [] [] t134618 = true := by
  dsimp only [t134618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170634_ok,t170635_ok,t170636_ok]
  decide +kernel
def t134617 : CertTree := (.branch false t170631 [(2,t170632),(4,t170633)])
theorem t134617_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,5,9,4,6] [] [] t134617 = true := by
  dsimp only [t134617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170631_ok,t170632_ok,t170633_ok]
  decide +kernel
def t134616 : CertTree := (.branch false t170628 [(2,t170629),(7,t170630)])
theorem t134616_ok : checkTreeNode 11 72 11 [2,1,0,8,9,7,5,0,4,6] [] [] t134616 = true := by
  dsimp only [t134616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170628_ok,t170629_ok,t170630_ok]
  decide +kernel
def t134615 : CertTree := (.branch false t170625 [(2,t170626),(5,t170627)])
theorem t134615_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,5,8,4,6] [] [] t134615 = true := by
  dsimp only [t134615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170625_ok,t170626_ok,t170627_ok]
  decide +kernel
def t134614 : CertTree := (.branch false t170622 [(2,t170623),(7,t170624)])
theorem t134614_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,5,0,4,6] [] [] t134614 = true := by
  dsimp only [t134614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170622_ok,t170623_ok,t170624_ok]
  decide +kernel
def t134613 : CertTree := (.branch false t170619 [(2,t170620),(5,t170621)])
theorem t134613_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,5,9,4,6] [] [] t134613 = true := by
  dsimp only [t134613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170619_ok,t170620_ok,t170621_ok]
  decide +kernel
def t134612 : CertTree := (.branch false t170616 [(2,t170617),(7,t170618)])
theorem t134612_ok : checkTreeNode 11 72 11 [2,1,0,8,7,9,5,0,4,6] [] [] t134612 = true := by
  dsimp only [t134612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170616_ok,t170617_ok,t170618_ok]
  decide +kernel
def t134611 : CertTree := (.branch false t170613 [(2,t170614),(4,t170615)])
theorem t134611_ok : checkTreeNode 11 72 11 [2,1,0,7,0,9,5,8,4,6] [] [] t134611 = true := by
  dsimp only [t134611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170613_ok,t170614_ok,t170615_ok]
  decide +kernel
def t134610 : CertTree := (.branch false t170610 [(2,t170611),(5,t170612)])
theorem t134610_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,5,8,4,6] [] [] t134610 = true := by
  dsimp only [t134610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170610_ok,t170611_ok,t170612_ok]
  decide +kernel
def t134609 : CertTree := (.branch false t170607 [(2,t170608),(7,t170609)])
theorem t134609_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,5,0,4,6] [] [] t134609 = true := by
  dsimp only [t134609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170607_ok,t170608_ok,t170609_ok]
  decide +kernel
def t134608 : CertTree := (.branch false t170604 [(2,t170605),(5,t170606)])
theorem t134608_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,5,9,4,6] [] [] t134608 = true := by
  dsimp only [t134608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170604_ok,t170605_ok,t170606_ok]
  decide +kernel
def t134607 : CertTree := (.branch false t170601 [(2,t170602),(7,t170603)])
theorem t134607_ok : checkTreeNode 11 72 11 [2,1,0,7,8,9,5,0,4,6] [] [] t134607 = true := by
  dsimp only [t134607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170601_ok,t170602_ok,t170603_ok]
  decide +kernel
def t134606 : CertTree := (.advance 6 8 t170600)
theorem t134606_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,5,6,4,8] [] [] t134606 = true := by
  dsimp only [t134606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170600_ok]
  decide +kernel
def t134605 : CertTree := (.conflictDup 3 6 7 10)
theorem t134605_ok : checkTreeNode 11 72 11 [2,1,0,9,7,6,5,10,4,8] [] [] t134605 = true := by
  decide +kernel
def t134604 : CertTree := (.conflictDup 1 3 5 7)
theorem t134604_ok : checkTreeNode 11 72 11 [2,1,10,9,7,6,5,0,4,8] [] [] t134604 = true := by
  decide +kernel
def t134603 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134603_ok : checkTreeNode 11 72 11 [2,1,0,9,7,6,5,0,4,8] [10] [] t134603 = true := by
  decide +kernel
def t134602 : CertTree := (.conflictDup 3 6 7 10)
theorem t134602_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,5,10,4,8] [] [] t134602 = true := by
  decide +kernel
def t134601 : CertTree := (.conflictDup 1 3 5 7)
theorem t134601_ok : checkTreeNode 11 72 11 [2,1,10,7,9,6,5,0,4,8] [] [] t134601 = true := by
  decide +kernel
def t134600 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134600_ok : checkTreeNode 11 72 11 [2,1,0,7,9,6,5,0,4,8] [10] [] t134600 = true := by
  decide +kernel
def t134599 : CertTree := (.conflictDup 4 6 7 9)
theorem t134599_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,5,10,4,9] [] [] t134599 = true := by
  decide +kernel
def t134598 : CertTree := (.conflictDup 0 3 8 10)
theorem t134598_ok : checkTreeNode 11 72 11 [2,1,10,7,8,6,5,0,4,9] [] [] t134598 = true := by
  decide +kernel
def t134597 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134597_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,5,0,4,9] [10] [] t134597 = true := by
  decide +kernel
def t134596 : CertTree := (.conflictDup 3 5 5 7)
theorem t134596_ok : checkTreeNode 11 72 11 [2,1,0,9,6,10,5,8,4,7] [] [] t134596 = true := by
  decide +kernel
def t134595 : CertTree := (.conflictDup 1 3 8 10)
theorem t134595_ok : checkTreeNode 11 72 11 [2,1,10,9,6,0,5,8,4,7] [] [] t134595 = true := by
  decide +kernel
def t134594 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134594_ok : checkTreeNode 11 72 11 [2,1,0,9,6,0,5,8,4,7] [10] [] t134594 = true := by
  decide +kernel
def t134593 : CertTree := (.conflictDup 4 6 7 9)
theorem t134593_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,5,10,4,7] [] [] t134593 = true := by
  decide +kernel
def t134592 : CertTree := (.conflictDup 1 3 8 10)
theorem t134592_ok : checkTreeNode 11 72 11 [2,1,10,9,6,8,5,0,4,7] [] [] t134592 = true := by
  decide +kernel
def t134591 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134591_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,5,0,4,7] [10] [] t134591 = true := by
  decide +kernel
def t134590 : CertTree := (.conflictDup 4 6 6 9)
theorem t134590_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,5,7,4,9] [] [] t134590 = true := by
  decide +kernel
def t134589 : CertTree := (.conflictDup 0 3 8 10)
theorem t134589_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,5,7,4,9] [] [] t134589 = true := by
  decide +kernel
def t134588 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134588_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,5,7,4,9] [10] [] t134588 = true := by
  decide +kernel
def t134587 : CertTree := (.conflictDup 3 6 7 10)
theorem t134587_ok : checkTreeNode 11 72 11 [2,1,0,7,6,9,5,10,4,8] [] [] t134587 = true := by
  decide +kernel
def t134586 : CertTree := (.conflictDup 0 4 4 7)
theorem t134586_ok : checkTreeNode 11 72 11 [2,1,10,7,6,9,5,0,4,8] [] [] t134586 = true := by
  decide +kernel
def t134585 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134585_ok : checkTreeNode 11 72 11 [2,1,0,7,6,9,5,0,4,8] [10] [] t134585 = true := by
  decide +kernel
def t134584 : CertTree := (.branch false t170596 [(3,t170597),(5,t170598),(7,t170599)])
theorem t134584_ok : checkTreeNode 11 72 11 [2,1,7,0,6,0,5,0,4,9] [] [] t134584 = true := by
  dsimp only [t134584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170596_ok,t170597_ok,t170598_ok,t170599_ok]
  decide +kernel
def t95766 : CertTree := (.conflictDup 4 6 7 10)
theorem t95766_ok : checkTreeNode 11 72 10 [2,1,0,0,8,9,5,7,4,6] [] [] t95766 = true := by
  decide +kernel
def t95765 : CertTree := (.conflictDup 3 5 7 10)
theorem t95765_ok : checkTreeNode 11 72 10 [2,1,0,9,8,0,5,7,4,6] [] [] t95765 = true := by
  decide +kernel
def t95764 : CertTree := (.conflictDup 1 3 8 10)
theorem t95764_ok : checkTreeNode 11 72 10 [2,1,9,0,8,0,5,7,4,6] [] [] t95764 = true := by
  decide +kernel
def t95763 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95763_ok : checkTreeNode 11 72 10 [2,1,0,0,8,0,5,7,4,6] [9] [] t95763 = true := by
  decide +kernel
def t95762 : CertTree := (.dual 10002 [(1667,p 0x1e294824418820c2),(3333,p 0x294a)] [])
theorem t95762_ok : checkTreeNode 11 72 10 [2,1,0,8,0,9,5,7,4,6] [] [] t95762 = true := by
  decide +kernel
def t95761 : CertTree := (.conflictDup 3 5 7 10)
theorem t95761_ok : checkTreeNode 11 72 10 [2,1,0,8,9,0,5,7,4,6] [] [] t95761 = true := by
  decide +kernel
def t95760 : CertTree := (.conflictDup 1 3 8 10)
theorem t95760_ok : checkTreeNode 11 72 10 [2,1,9,8,0,0,5,7,4,6] [] [] t95760 = true := by
  decide +kernel
def t95759 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95759_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,5,7,4,6] [9] [] t95759 = true := by
  decide +kernel
def t95758 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95758_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,5,9,4,6] [] [] t95758 = true := by
  decide +kernel
def t95757 : CertTree := (.advance 8 10 t134618)
theorem t95757_ok : checkTreeNode 11 72 10 [2,1,0,9,8,7,5,0,4,6] [] [] t95757 = true := by
  dsimp only [t95757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134618_ok]
  decide +kernel
def t95756 : CertTree := (.conflictDup 1 3 8 10)
theorem t95756_ok : checkTreeNode 11 72 10 [2,1,9,0,8,7,5,0,4,6] [] [] t95756 = true := by
  decide +kernel
def t95755 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95755_ok : checkTreeNode 11 72 10 [2,1,0,0,8,7,5,0,4,6] [9] [] t95755 = true := by
  decide +kernel
def t95754 : CertTree := (.advance 8 10 t134617)
theorem t95754_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,5,9,4,6] [] [] t95754 = true := by
  dsimp only [t95754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134617_ok]
  decide +kernel
def t95753 : CertTree := (.advance 8 10 t134616)
theorem t95753_ok : checkTreeNode 11 72 10 [2,1,0,8,9,7,5,0,4,6] [] [] t95753 = true := by
  dsimp only [t95753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134616_ok]
  decide +kernel
def t95752 : CertTree := (.conflictDup 1 3 8 10)
theorem t95752_ok : checkTreeNode 11 72 10 [2,1,9,8,0,7,5,0,4,6] [] [] t95752 = true := by
  decide +kernel
def t95751 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95751_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,5,0,4,6] [9] [] t95751 = true := by
  decide +kernel
def t95750 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95750_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,5,8,4,6] [] [] t95750 = true := by
  decide +kernel
def t95749 : CertTree := (.advance 8 10 t134615)
theorem t95749_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,5,8,4,6] [] [] t95749 = true := by
  dsimp only [t95749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134615_ok]
  decide +kernel
def t95748 : CertTree := (.conflictDup 1 3 8 10)
theorem t95748_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,5,8,4,6] [] [] t95748 = true := by
  decide +kernel
def t95747 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95747_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,5,8,4,6] [9] [] t95747 = true := by
  decide +kernel
def t95746 : CertTree := (.conflictDup 5 7 7 9)
theorem t95746_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,5,9,4,6] [] [] t95746 = true := by
  decide +kernel
def t95745 : CertTree := (.advance 8 10 t134614)
theorem t95745_ok : checkTreeNode 11 72 10 [2,1,0,9,7,8,5,0,4,6] [] [] t95745 = true := by
  dsimp only [t95745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134614_ok]
  decide +kernel
def t95744 : CertTree := (.conflictDup 1 3 8 10)
theorem t95744_ok : checkTreeNode 11 72 10 [2,1,9,0,7,8,5,0,4,6] [] [] t95744 = true := by
  decide +kernel
def t95743 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95743_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,5,0,4,6] [9] [] t95743 = true := by
  decide +kernel
def t95742 : CertTree := (.advance 8 10 t134613)
theorem t95742_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,5,9,4,6] [] [] t95742 = true := by
  dsimp only [t95742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134613_ok]
  decide +kernel
def t95741 : CertTree := (.advance 8 10 t134612)
theorem t95741_ok : checkTreeNode 11 72 10 [2,1,0,8,7,9,5,0,4,6] [] [] t95741 = true := by
  dsimp only [t95741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134612_ok]
  decide +kernel
def t95740 : CertTree := (.conflictDup 1 3 8 10)
theorem t95740_ok : checkTreeNode 11 72 10 [2,1,9,8,7,0,5,0,4,6] [] [] t95740 = true := by
  decide +kernel
def t95739 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95739_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,5,0,4,6] [9] [] t95739 = true := by
  decide +kernel
def t95738 : CertTree := (.advance 8 10 t134611)
theorem t95738_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,5,8,4,6] [] [] t95738 = true := by
  dsimp only [t95738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134611_ok]
  decide +kernel
def t95737 : CertTree := (.advance 8 10 t134610)
theorem t95737_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,5,8,4,6] [] [] t95737 = true := by
  dsimp only [t95737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134610_ok]
  decide +kernel
def t95736 : CertTree := (.conflictDup 1 3 8 10)
theorem t95736_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,5,8,4,6] [] [] t95736 = true := by
  decide +kernel
def t95735 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95735_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,5,8,4,6] [9] [] t95735 = true := by
  decide +kernel
def t95734 : CertTree := (.conflictDup 5 7 7 9)
theorem t95734_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,5,9,4,6] [] [] t95734 = true := by
  decide +kernel
def t95733 : CertTree := (.advance 8 10 t134609)
theorem t95733_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,5,0,4,6] [] [] t95733 = true := by
  dsimp only [t95733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134609_ok]
  decide +kernel
def t95732 : CertTree := (.conflictDup 1 3 8 10)
theorem t95732_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,5,0,4,6] [] [] t95732 = true := by
  decide +kernel
def t95731 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95731_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,5,0,4,6] [9] [] t95731 = true := by
  decide +kernel
def t95730 : CertTree := (.advance 8 10 t134608)
theorem t95730_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,5,9,4,6] [] [] t95730 = true := by
  dsimp only [t95730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134608_ok]
  decide +kernel
def t95729 : CertTree := (.advance 8 10 t134607)
theorem t95729_ok : checkTreeNode 11 72 10 [2,1,0,7,8,9,5,0,4,6] [] [] t95729 = true := by
  dsimp only [t95729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134607_ok]
  decide +kernel
def t95728 : CertTree := (.conflictDup 1 3 8 10)
theorem t95728_ok : checkTreeNode 11 72 10 [2,1,9,7,8,0,5,0,4,6] [] [] t95728 = true := by
  decide +kernel
def t95727 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95727_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,5,0,4,6] [9] [] t95727 = true := by
  decide +kernel
def t95726 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t95726_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,5,6,4,8] [] [] t95726 = true := by
  decide +kernel
def t95725 : CertTree := (.advance 7 9 t134606)
theorem t95725_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,5,6,4,8] [] [] t95725 = true := by
  dsimp only [t95725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134606_ok]
  decide +kernel
def t95724 : CertTree := (.conflictDup 0 3 8 10)
theorem t95724_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,5,6,4,8] [] [] t95724 = true := by
  decide +kernel
def t95723 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95723_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,5,6,4,8] [9] [] t95723 = true := by
  decide +kernel
def t95722 : CertTree := (.conflictDup 4 6 7 9)
theorem t95722_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,5,9,4,8] [] [] t95722 = true := by
  decide +kernel
def t95721 : CertTree := (.branch false t134603 [(2,t134604),(7,t134605)])
theorem t95721_ok : checkTreeNode 11 72 10 [2,1,0,9,7,6,5,0,4,8] [] [] t95721 = true := by
  dsimp only [t95721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134603_ok,t134604_ok,t134605_ok]
  decide +kernel
def t95720 : CertTree := (.conflictDup 0 3 8 10)
theorem t95720_ok : checkTreeNode 11 72 10 [2,1,9,0,7,6,5,0,4,8] [] [] t95720 = true := by
  decide +kernel
def t95719 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95719_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,5,0,4,8] [9] [] t95719 = true := by
  decide +kernel
def t95718 : CertTree := (.conflictDup 4 6 8 10)
theorem t95718_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,5,0,4,9] [] [] t95718 = true := by
  decide +kernel
def t95717 : CertTree := (.conflictDup 4 6 7 9)
theorem t95717_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,5,9,4,0] [] [] t95717 = true := by
  decide +kernel
def t95716 : CertTree := (.conflictDup 1 4 4 7)
theorem t95716_ok : checkTreeNode 11 72 10 [2,1,9,8,7,6,5,0,4,0] [] [] t95716 = true := by
  decide +kernel
def t95715 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95715_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,5,0,4,0] [9] [] t95715 = true := by
  decide +kernel
def t95714 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t95714_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,5,9,4,8] [] [] t95714 = true := by
  decide +kernel
def t95713 : CertTree := (.branch false t134600 [(2,t134601),(7,t134602)])
theorem t95713_ok : checkTreeNode 11 72 10 [2,1,0,7,9,6,5,0,4,8] [] [] t95713 = true := by
  dsimp only [t95713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134600_ok,t134601_ok,t134602_ok]
  decide +kernel
def t95712 : CertTree := (.conflictDup 0 3 8 10)
theorem t95712_ok : checkTreeNode 11 72 10 [2,1,9,7,0,6,5,0,4,8] [] [] t95712 = true := by
  decide +kernel
def t95711 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t95711_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,5,0,4,8] [9] [] t95711 = true := by
  decide +kernel
def t95710 : CertTree := (.branch false t134597 [(2,t134598),(7,t134599)])
theorem t95710_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,5,0,4,9] [] [] t95710 = true := by
  dsimp only [t95710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134597_ok,t134598_ok,t134599_ok]
  decide +kernel
def t95709 : CertTree := (.conflictDup 4 6 6 8)
theorem t95709_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,5,9,4,0] [] [] t95709 = true := by
  decide +kernel
def t95708 : CertTree := (.conflictDup 0 4 4 7)
theorem t95708_ok : checkTreeNode 11 72 10 [2,1,9,7,8,6,5,0,4,0] [] [] t95708 = true := by
  decide +kernel
def t95707 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95707_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,5,0,4,0] [9] [] t95707 = true := by
  decide +kernel
def t95706 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t95706_ok : checkTreeNode 11 72 10 [2,1,0,0,6,9,5,8,4,7] [] [] t95706 = true := by
  decide +kernel
def t95705 : CertTree := (.branch false t134594 [(2,t134595),(5,t134596)])
theorem t95705_ok : checkTreeNode 11 72 10 [2,1,0,9,6,0,5,8,4,7] [] [] t95705 = true := by
  dsimp only [t95705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134594_ok,t134595_ok,t134596_ok]
  decide +kernel
def t95704 : CertTree := (.conflictDup 0 3 7 9)
theorem t95704_ok : checkTreeNode 11 72 10 [2,1,9,0,6,0,5,8,4,7] [] [] t95704 = true := by
  decide +kernel
def t95703 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95703_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,5,8,4,7] [9] [] t95703 = true := by
  decide +kernel
def t95702 : CertTree := (.conflictDup 5 7 7 9)
theorem t95702_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,5,9,4,7] [] [] t95702 = true := by
  decide +kernel
def t95701 : CertTree := (.branch false t134591 [(2,t134592),(7,t134593)])
theorem t95701_ok : checkTreeNode 11 72 10 [2,1,0,9,6,8,5,0,4,7] [] [] t95701 = true := by
  dsimp only [t95701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134591_ok,t134592_ok,t134593_ok]
  decide +kernel
def t95700 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t95700_ok : checkTreeNode 11 72 10 [2,1,9,0,6,8,5,0,4,7] [] [] t95700 = true := by
  decide +kernel
def t95699 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t95699_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,5,0,4,7] [9] [] t95699 = true := by
  decide +kernel
def t95698 : CertTree := (.conflictDup 3 5 6 8)
theorem t95698_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,5,9,4,7] [] [] t95698 = true := by
  decide +kernel
def t95697 : CertTree := (.conflictDup 3 5 5 7)
theorem t95697_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,5,0,4,7] [] [] t95697 = true := by
  decide +kernel
def t95696 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t95696_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,5,0,4,7] [] [] t95696 = true := by
  decide +kernel
def t95695 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95695_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,5,0,4,7] [9] [] t95695 = true := by
  decide +kernel
def t95694 : CertTree := (.branch false t134588 [(2,t134589),(5,t134590)])
theorem t95694_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,5,7,4,9] [] [] t95694 = true := by
  dsimp only [t95694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134588_ok,t134589_ok,t134590_ok]
  decide +kernel
def t95693 : CertTree := (.conflictDup 3 5 5 7)
theorem t95693_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,5,7,4,0] [] [] t95693 = true := by
  decide +kernel
def t95692 : CertTree := (.conflictDup 0 3 6 8)
theorem t95692_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,5,7,4,0] [] [] t95692 = true := by
  decide +kernel
def t95691 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t95691_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,5,7,4,0] [9] [] t95691 = true := by
  decide +kernel
def t95690 : CertTree := (.conflictDup 4 6 8 10)
theorem t95690_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,5,0,4,9] [] [] t95690 = true := by
  decide +kernel
def t95689 : CertTree := (.conflictDup 4 6 7 9)
theorem t95689_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,5,9,4,0] [] [] t95689 = true := by
  decide +kernel
def t95688 : CertTree := (.conflictDup 0 3 5 7)
theorem t95688_ok : checkTreeNode 11 72 10 [2,1,9,8,6,7,5,0,4,0] [] [] t95688 = true := by
  decide +kernel
def t95687 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t95687_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,5,0,4,0] [9] [] t95687 = true := by
  decide +kernel
def t95686 : CertTree := (.conflictDup 3 5 7 9)
theorem t95686_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,5,9,4,8] [] [] t95686 = true := by
  decide +kernel
def t95685 : CertTree := (.branch false t134585 [(2,t134586),(7,t134587)])
theorem t95685_ok : checkTreeNode 11 72 10 [2,1,0,7,6,9,5,0,4,8] [] [] t95685 = true := by
  dsimp only [t95685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134585_ok,t134586_ok,t134587_ok]
  decide +kernel
def t95684 : CertTree := (.conflictDup 0 3 8 10)
theorem t95684_ok : checkTreeNode 11 72 10 [2,1,9,7,6,0,5,0,4,8] [] [] t95684 = true := by
  decide +kernel
def t95683 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t95683_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,5,0,4,8] [9] [] t95683 = true := by
  decide +kernel
def t95682 : CertTree := (.advance 0 3 t134584)
theorem t95682_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,5,0,4,9] [] [] t95682 = true := by
  dsimp only [t95682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134584_ok]
  decide +kernel
def t95681 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831468a41852082902),(1111,p 0xa528318c),(4445,p 0x5294)] [])
theorem t95681_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,5,9,4,0] [] [] t95681 = true := by
  decide +kernel
def t95680 : CertTree := (.dual 16 [(1,p 0xa94a495290712830941478c41862082902),(2,p 0x2a52924c841c2908),(8,p 0x5294)] [])
theorem t95680_ok : checkTreeNode 11 72 10 [2,1,7,0,6,9,5,0,4,0] [] [] t95680 = true := by
  decide +kernel
def t95679 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t95679_ok : checkTreeNode 11 72 10 [2,1,7,9,6,0,5,0,4,0] [] [] t95679 = true := by
  decide +kernel
def t95678 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t95678_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,5,0,4,0] [9] [] t95678 = true := by
  decide +kernel
def t58421 : CertTree := (.dual 10001 [(1667,p 0x3cb24318818c2),(3333,p 0x59218c6)] [])
theorem t58421_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,5,7,4,6] [] [] t58421 = true := by
  decide +kernel
def t58420 : CertTree := (.branch false t95763 [(2,t95764),(3,t95765),(5,t95766)])
theorem t58420_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,5,7,4,6] [] [] t58420 = true := by
  dsimp only [t58420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95763_ok,t95764_ok,t95765_ok,t95766_ok]
  decide +kernel
def t58419 : CertTree := (.branch false t95759 [(2,t95760),(4,t95761),(5,t95762)])
theorem t58419_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,5,7,4,6] [] [] t58419 = true := by
  dsimp only [t58419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95759_ok,t95760_ok,t95761_ok,t95762_ok]
  decide +kernel
def t58418 : CertTree := (.conflictDup 0 3 7 9)
theorem t58418_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,5,7,4,6] [] [] t58418 = true := by
  decide +kernel
def t58417 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t58417_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,5,7,4,6] [8] [] t58417 = true := by
  decide +kernel
def t58416 : CertTree := (.conflictDup 5 7 7 9)
theorem t58416_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,5,8,4,6] [] [] t58416 = true := by
  decide +kernel
def t58415 : CertTree := (.branch false t95755 [(2,t95756),(3,t95757),(7,t95758)])
theorem t58415_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,5,0,4,6] [] [] t58415 = true := by
  dsimp only [t58415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95755_ok,t95756_ok,t95757_ok,t95758_ok]
  decide +kernel
def t58414 : CertTree := (.branch false t95751 [(2,t95752),(4,t95753),(7,t95754)])
theorem t58414_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,5,0,4,6] [] [] t58414 = true := by
  dsimp only [t58414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95751_ok,t95752_ok,t95753_ok,t95754_ok]
  decide +kernel
def t58413 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t58413_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,5,0,4,6] [] [] t58413 = true := by
  decide +kernel
def t58412 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t58412_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,5,0,4,6] [8] [] t58412 = true := by
  decide +kernel
def t58411 : CertTree := (.branch false t95747 [(2,t95748),(3,t95749),(5,t95750)])
theorem t58411_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,8,4,6] [] [] t58411 = true := by
  dsimp only [t58411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95747_ok,t95748_ok,t95749_ok,t95750_ok]
  decide +kernel
def t58410 : CertTree := (.branch false t95743 [(2,t95744),(3,t95745),(7,t95746)])
theorem t58410_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,5,0,4,6] [] [] t58410 = true := by
  dsimp only [t58410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95743_ok,t95744_ok,t95745_ok,t95746_ok]
  decide +kernel
def t58409 : CertTree := (.branch false t95739 [(2,t95740),(5,t95741),(7,t95742)])
theorem t58409_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,5,0,4,6] [] [] t58409 = true := by
  dsimp only [t58409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95739_ok,t95740_ok,t95741_ok,t95742_ok]
  decide +kernel
def t58408 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t58408_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,5,0,4,6] [] [] t58408 = true := by
  decide +kernel
def t58407 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t58407_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,0,4,6] [8] [] t58407 = true := by
  decide +kernel
def t58406 : CertTree := (.branch false t95735 [(2,t95736),(4,t95737),(5,t95738)])
theorem t58406_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,8,4,6] [] [] t58406 = true := by
  dsimp only [t58406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95735_ok,t95736_ok,t95737_ok,t95738_ok]
  decide +kernel
def t58405 : CertTree := (.branch false t95731 [(2,t95732),(4,t95733),(7,t95734)])
theorem t58405_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,5,0,4,6] [] [] t58405 = true := by
  dsimp only [t58405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95731_ok,t95732_ok,t95733_ok,t95734_ok]
  decide +kernel
def t58404 : CertTree := (.branch false t95727 [(2,t95728),(5,t95729),(7,t95730)])
theorem t58404_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,5,0,4,6] [] [] t58404 = true := by
  dsimp only [t58404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95727_ok,t95728_ok,t95729_ok,t95730_ok]
  decide +kernel
def t58403 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t58403_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,5,0,4,6] [] [] t58403 = true := by
  decide +kernel
def t58402 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t58402_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,0,4,6] [8] [] t58402 = true := by
  decide +kernel
def t58401 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t58401_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,6,4,8] [] [] t58401 = true := by
  decide +kernel
def t58400 : CertTree := (.conflictDup 4 6 6 9)
theorem t58400_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,5,6,4,0] [] [] t58400 = true := by
  decide +kernel
def t58399 : CertTree := (.conflictDup 3 5 6 9)
theorem t58399_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,5,6,4,0] [] [] t58399 = true := by
  decide +kernel
def t58398 : CertTree := (.conflictDup 0 3 6 8)
theorem t58398_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,5,6,4,0] [] [] t58398 = true := by
  decide +kernel
def t58397 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t58397_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,5,6,4,0] [8] [] t58397 = true := by
  decide +kernel
def t58396 : CertTree := (.branch false t95723 [(2,t95724),(4,t95725),(5,t95726)])
theorem t58396_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,6,4,8] [] [] t58396 = true := by
  dsimp only [t58396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95723_ok,t95724_ok,t95725_ok,t95726_ok]
  decide +kernel
def t58395 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58395_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,5,6,4,0] [] [] t58395 = true := by
  decide +kernel
def t58394 : CertTree := (.conflictDup 3 5 6 9)
theorem t58394_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,5,6,4,0] [] [] t58394 = true := by
  decide +kernel
def t58393 : CertTree := (.conflictDup 2 4 6 9)
theorem t58393_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,5,6,4,0] [] [] t58393 = true := by
  decide +kernel
def t58392 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t58392_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,5,6,4,0] [8] [] t58392 = true := by
  decide +kernel
def t58391 : CertTree := (.branch false t95719 [(2,t95720),(3,t95721),(7,t95722)])
theorem t58391_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,5,0,4,8] [] [] t58391 = true := by
  dsimp only [t58391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95719_ok,t95720_ok,t95721_ok,t95722_ok]
  decide +kernel
def t58390 : CertTree := (.conflictDup 4 6 6 8)
theorem t58390_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,5,8,4,0] [] [] t58390 = true := by
  decide +kernel
def t58389 : CertTree := (.branch false t95715 [(2,t95716),(7,t95717),(9,t95718)])
theorem t58389_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,5,0,4,0] [] [] t58389 = true := by
  dsimp only [t58389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95715_ok,t95716_ok,t95717_ok,t95718_ok]
  decide +kernel
def t58388 : CertTree := (.conflictDup 0 3 5 7)
theorem t58388_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,5,0,4,0] [] [] t58388 = true := by
  decide +kernel
def t58387 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58387_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,5,0,4,0] [8] [] t58387 = true := by
  decide +kernel
def t58386 : CertTree := (.branch false t95711 [(2,t95712),(4,t95713),(7,t95714)])
theorem t58386_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,5,0,4,8] [] [] t58386 = true := by
  dsimp only [t58386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95711_ok,t95712_ok,t95713_ok,t95714_ok]
  decide +kernel
def t58385 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t58385_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,5,8,4,0] [] [] t58385 = true := by
  decide +kernel
def t58384 : CertTree := (.branch false t95707 [(2,t95708),(7,t95709),(9,t95710)])
theorem t58384_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,5,0,4,0] [] [] t58384 = true := by
  dsimp only [t58384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95707_ok,t95708_ok,t95709_ok,t95710_ok]
  decide +kernel
def t58383 : CertTree := (.conflictDup 0 3 5 7)
theorem t58383_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,5,0,4,0] [] [] t58383 = true := by
  decide +kernel
def t58382 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t58382_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,5,0,4,0] [8] [] t58382 = true := by
  decide +kernel
def t58381 : CertTree := (.branch false t95703 [(2,t95704),(3,t95705),(5,t95706)])
theorem t58381_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,8,4,7] [] [] t58381 = true := by
  dsimp only [t58381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95703_ok,t95704_ok,t95705_ok,t95706_ok]
  decide +kernel
def t58380 : CertTree := (.branch false t95699 [(2,t95700),(3,t95701),(7,t95702)])
theorem t58380_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,5,0,4,7] [] [] t58380 = true := by
  dsimp only [t58380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95699_ok,t95700_ok,t95701_ok,t95702_ok]
  decide +kernel
def t58379 : CertTree := (.branch false t95695 [(2,t95696),(5,t95697),(7,t95698)])
theorem t58379_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,5,0,4,7] [] [] t58379 = true := by
  dsimp only [t58379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95695_ok,t95696_ok,t95697_ok,t95698_ok]
  decide +kernel
def t58378 : CertTree := (.conflictDup 0 3 8 10)
theorem t58378_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,5,0,4,7] [] [] t58378 = true := by
  decide +kernel
def t58377 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t58377_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,0,4,7] [8] [] t58377 = true := by
  decide +kernel
def t58376 : CertTree := (.conflictDup 6 8 8 10)
theorem t58376_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,7,4,8] [] [] t58376 = true := by
  decide +kernel
def t58375 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58375_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,5,7,4,0] [] [] t58375 = true := by
  decide +kernel
def t58374 : CertTree := (.branch false t95691 [(2,t95692),(5,t95693),(9,t95694)])
theorem t58374_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,5,7,4,0] [] [] t58374 = true := by
  dsimp only [t58374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95691_ok,t95692_ok,t95693_ok,t95694_ok]
  decide +kernel
def t58373 : CertTree := (.conflictDup 0 3 7 9)
theorem t58373_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,5,7,4,0] [] [] t58373 = true := by
  decide +kernel
def t58372 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t58372_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,5,7,4,0] [8] [] t58372 = true := by
  decide +kernel
def t58371 : CertTree := (.conflictDup 5 7 8 10)
theorem t58371_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,5,0,4,8] [] [] t58371 = true := by
  decide +kernel
def t58370 : CertTree := (.conflictDup 5 7 7 9)
theorem t58370_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,5,8,4,0] [] [] t58370 = true := by
  decide +kernel
def t58369 : CertTree := (.branch false t95687 [(2,t95688),(7,t95689),(9,t95690)])
theorem t58369_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,5,0,4,0] [] [] t58369 = true := by
  dsimp only [t58369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95687_ok,t95688_ok,t95689_ok,t95690_ok]
  decide +kernel
def t58368 : CertTree := (.dual 10000 [(357,p 0xa94a495290712830941478c41862083102),(1072,p 0x2a52924c841c2908),(3214,p 0xa94a4884202108)] [])
theorem t58368_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,5,0,4,0] [] [] t58368 = true := by
  decide +kernel
def t58367 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t58367_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,5,0,4,0] [8] [] t58367 = true := by
  decide +kernel
def t58366 : CertTree := (.branch false t95683 [(2,t95684),(5,t95685),(7,t95686)])
theorem t58366_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,5,0,4,8] [] [] t58366 = true := by
  dsimp only [t58366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95683_ok,t95684_ok,t95685_ok,t95686_ok]
  decide +kernel
def t58365 : CertTree := (.conflictDup 3 5 6 8)
theorem t58365_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,5,8,4,0] [] [] t58365 = true := by
  decide +kernel
def t58364 : CertTree := (.conflictDup 3 5 5 7)
theorem t58364_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,5,0,4,0] [] [] t58364 = true := by
  decide +kernel
def t58363 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58363_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,5,0,4,0] [] [] t58363 = true := by
  decide +kernel
def t58362 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t58362_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,5,0,4,0] [8] [] t58362 = true := by
  decide +kernel
def t58361 : CertTree := (.branch false t95678 [(3,t95679),(5,t95680),(7,t95681),(9,t95682)])
theorem t58361_ok : checkTreeNode 11 72 9 [2,1,7,0,6,0,5,0,4,0] [] [] t58361 = true := by
  dsimp only [t58361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95678_ok,t95679_ok,t95680_ok,t95681_ok,t95682_ok]
  decide +kernel
def t29861 : CertTree := (.branch false t58417 [(2,t58418),(3,t58419),(4,t58420),(5,t58421)])
theorem t29861_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,7,4,6] [] [] t29861 = true := by
  dsimp only [t29861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58417_ok,t58418_ok,t58419_ok,t58420_ok,t58421_ok]
  decide +kernel
def t29860 : CertTree := (.branch false t58412 [(2,t58413),(3,t58414),(4,t58415),(7,t58416)])
theorem t29860_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,5,0,4,6] [] [] t29860 = true := by
  dsimp only [t29860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58412_ok,t58413_ok,t58414_ok,t58415_ok,t58416_ok]
  decide +kernel
def t29859 : CertTree := (.branch false t58407 [(2,t58408),(3,t58409),(5,t58410),(7,t58411)])
theorem t29859_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,5,0,4,6] [] [] t29859 = true := by
  dsimp only [t29859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58407_ok,t58408_ok,t58409_ok,t58410_ok,t58411_ok]
  decide +kernel
def t29858 : CertTree := (.branch false t58402 [(2,t58403),(4,t58404),(5,t58405),(7,t58406)])
theorem t29858_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,5,0,4,6] [] [] t29858 = true := by
  dsimp only [t29858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58402_ok,t58403_ok,t58404_ok,t58405_ok,t58406_ok]
  decide +kernel
def t29857 : CertTree := (.conflictDup 0 3 8 10)
theorem t29857_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,5,0,4,6] [] [] t29857 = true := by
  decide +kernel
def t29856 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t29856_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,0,4,6] [7] [] t29856 = true := by
  decide +kernel
def t29855 : CertTree := (.conflictDup 6 8 8 10)
theorem t29855_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,6,4,7] [] [] t29855 = true := by
  decide +kernel
def t29854 : CertTree := (.dual 3 [(1,p 0x54a524529034b1c318818c2)] [])
theorem t29854_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,5,6,4,0] [] [] t29854 = true := by
  decide +kernel
def t29853 : CertTree := (.branch false t58397 [(2,t58398),(3,t58399),(5,t58400),(9,t58401)])
theorem t29853_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,5,6,4,0] [] [] t29853 = true := by
  dsimp only [t29853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58397_ok,t58398_ok,t58399_ok,t58400_ok,t58401_ok]
  decide +kernel
def t29852 : CertTree := (.branch false t58392 [(2,t58393),(4,t58394),(5,t58395),(9,t58396)])
theorem t29852_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,5,6,4,0] [] [] t29852 = true := by
  dsimp only [t29852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58392_ok,t58393_ok,t58394_ok,t58395_ok,t58396_ok]
  decide +kernel
def t29851 : CertTree := (.conflictDup 0 3 7 9)
theorem t29851_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,5,6,4,0] [] [] t29851 = true := by
  decide +kernel
def t29850 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f34518828c2),(2,p 0x2a5292294814a3913cd2c418820c2),(2,p 0x15294914a40f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t29850_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,5,6,4,0] [7] [] t29850 = true := by
  decide +kernel
def t29849 : CertTree := (.conflictDup 5 7 8 10)
theorem t29849_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,5,0,4,7] [] [] t29849 = true := by
  decide +kernel
def t29848 : CertTree := (.conflictDup 5 7 7 9)
theorem t29848_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,5,7,4,0] [] [] t29848 = true := by
  decide +kernel
def t29847 : CertTree := (.branch false t58387 [(2,t58388),(3,t58389),(7,t58390),(9,t58391)])
theorem t29847_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,5,0,4,0] [] [] t29847 = true := by
  dsimp only [t29847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58387_ok,t58388_ok,t58389_ok,t58390_ok,t58391_ok]
  decide +kernel
def t29846 : CertTree := (.branch false t58382 [(2,t58383),(4,t58384),(7,t58385),(9,t58386)])
theorem t29846_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,5,0,4,0] [] [] t29846 = true := by
  dsimp only [t29846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58382_ok,t58383_ok,t58384_ok,t58385_ok,t58386_ok]
  decide +kernel
def t29845 : CertTree := (.dual 10002 [(455,p 0x1529492a520e25061e58841842082102),(909,p 0xa94a49325071e58841842082102),(1363,p 0x2a529225081a2108),(1818,p 0x152949162108)] [])
theorem t29845_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,5,0,4,0] [] [] t29845 = true := by
  decide +kernel
def t29844 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t29844_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,5,0,4,0] [7] [] t29844 = true := by
  decide +kernel
def t29843 : CertTree := (.branch false t58377 [(2,t58378),(3,t58379),(5,t58380),(7,t58381)])
theorem t29843_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,5,0,4,7] [] [] t29843 = true := by
  dsimp only [t29843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58377_ok,t58378_ok,t58379_ok,t58380_ok,t58381_ok]
  decide +kernel
def t29842 : CertTree := (.branch false t58372 [(2,t58373),(3,t58374),(5,t58375),(9,t58376)])
theorem t29842_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,5,7,4,0] [] [] t29842 = true := by
  dsimp only [t29842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58372_ok,t58373_ok,t58374_ok,t58375_ok,t58376_ok]
  decide +kernel
def t29841 : CertTree := (.branch false t58367 [(2,t58368),(3,t58369),(7,t58370),(9,t58371)])
theorem t29841_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,5,0,4,0] [] [] t29841 = true := by
  dsimp only [t29841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58367_ok,t58368_ok,t58369_ok,t58370_ok,t58371_ok]
  decide +kernel
def t29840 : CertTree := (.branch false t58362 [(2,t58363),(5,t58364),(7,t58365),(9,t58366)])
theorem t29840_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,5,0,4,0] [] [] t29840 = true := by
  dsimp only [t29840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58362_ok,t58363_ok,t58364_ok,t58365_ok,t58366_ok]
  decide +kernel
def t29839 : CertTree := (.advance 1 3 t58361)
theorem t29839_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,5,0,4,0] [] [] t29839 = true := by
  dsimp only [t29839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58361_ok]
  decide +kernel
def t29838 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t29838_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,5,0,4,0] [7] [] t29838 = true := by
  decide +kernel
def t12334 : CertTree := (.conflictDup 0 3 8 10)
theorem t12334_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,0,0,4,5] [] [] t12334 = true := by
  decide +kernel
def t12333 : CertTree := (.dual 30 [(1,p 0x1555544f34518828c2),(2,p 0x155513cd2c418820c2),(2,p 0x153cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t12333_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,0,4,5] [6] [] t12333 = true := by
  decide +kernel
def t12325 : CertTree := (.branch false t29856 [(2,t29857),(3,t29858),(4,t29859),(5,t29860),(7,t29861)])
theorem t12325_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,5,0,4,6] [] [] t12325 = true := by
  dsimp only [t12325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29856_ok,t29857_ok,t29858_ok,t29859_ok,t29860_ok,t29861_ok]
  decide +kernel
def t12324 : CertTree := (.branch false t29850 [(2,t29851),(3,t29852),(4,t29853),(5,t29854),(9,t29855)])
theorem t12324_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,5,6,4,0] [] [] t12324 = true := by
  dsimp only [t12324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29850_ok,t29851_ok,t29852_ok,t29853_ok,t29854_ok,t29855_ok]
  decide +kernel
def t12323 : CertTree := (.branch false t29844 [(2,t29845),(3,t29846),(4,t29847),(7,t29848),(9,t29849)])
theorem t12323_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,5,0,4,0] [] [] t12323 = true := by
  dsimp only [t12323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29844_ok,t29845_ok,t29846_ok,t29847_ok,t29848_ok,t29849_ok]
  decide +kernel
def t12322 : CertTree := (.branch false t29838 [(2,t29839),(3,t29840),(5,t29841),(7,t29842),(9,t29843)])
theorem t12322_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,5,0,4,0] [] [] t12322 = true := by
  dsimp only [t12322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29838_ok,t29839_ok,t29840_ok,t29841_ok,t29842_ok,t29843_ok]
  decide +kernel
end Pure11L72
