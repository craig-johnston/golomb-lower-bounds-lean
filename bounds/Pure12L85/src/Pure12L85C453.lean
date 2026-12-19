import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186828 : CertTree := (.conflictDup 4 6 8 10)
theorem t186828_ok : checkTreeNode 12 85 14 [1,2,0,11,8,9,7,5,13,4,6] [] [] t186828 = true := by
  decide +kernel
def t186827 : CertTree := (.conflictDup 0 3 5 7)
theorem t186827_ok : checkTreeNode 12 85 14 [1,2,13,11,8,9,7,5,0,4,6] [] [] t186827 = true := by
  decide +kernel
def t186826 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186826_ok : checkTreeNode 12 85 14 [1,2,0,11,8,9,7,5,0,4,6] [13] [] t186826 = true := by
  decide +kernel
def t186825 : CertTree := (.conflictDup 3 6 7 11)
theorem t186825_ok : checkTreeNode 12 85 14 [1,2,0,8,11,9,7,5,13,4,6] [] [] t186825 = true := by
  decide +kernel
def t186824 : CertTree := (.conflictDup 2 4 5 8)
theorem t186824_ok : checkTreeNode 12 85 14 [1,2,13,8,11,9,7,5,0,4,6] [] [] t186824 = true := by
  decide +kernel
def t186823 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186823_ok : checkTreeNode 12 85 14 [1,2,0,8,11,9,7,5,0,4,6] [13] [] t186823 = true := by
  decide +kernel
def t158144 : CertTree := (.branch false t186826 [(2,t186827),(8,t186828)])
theorem t158144_ok : checkTreeNode 12 85 13 [1,2,0,11,8,9,7,5,0,4,6] [] [] t158144 = true := by
  dsimp only [t158144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186826_ok,t186827_ok,t186828_ok]
  decide +kernel
def t158143 : CertTree := (.branch false t186823 [(2,t186824),(8,t186825)])
theorem t158143_ok : checkTreeNode 12 85 13 [1,2,0,8,11,9,7,5,0,4,6] [] [] t158143 = true := by
  dsimp only [t158143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186823_ok,t186824_ok,t186825_ok]
  decide +kernel
def t158142 : CertTree := (.conflictDup 5 7 8 10)
theorem t158142_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,9,5,12,4,6] [] [] t158142 = true := by
  decide +kernel
def t158141 : CertTree := (.conflictDup 1 3 6 8)
theorem t158141_ok : checkTreeNode 12 85 13 [1,2,12,11,8,7,9,5,0,4,6] [] [] t158141 = true := by
  decide +kernel
def t158140 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158140_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,9,5,0,4,6] [12] [] t158140 = true := by
  decide +kernel
def t158139 : CertTree := (.conflictDup 6 8 8 10)
theorem t158139_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,11,5,12,4,6] [] [] t158139 = true := by
  decide +kernel
def t158138 : CertTree := (.conflictDup 1 4 5 8)
theorem t158138_ok : checkTreeNode 12 85 13 [1,2,12,9,8,7,11,5,0,4,6] [] [] t158138 = true := by
  decide +kernel
def t158137 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158137_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,11,5,0,4,6] [12] [] t158137 = true := by
  decide +kernel
def t158136 : CertTree := (.conflictDup 5 7 8 10)
theorem t158136_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,9,5,12,4,6] [] [] t158136 = true := by
  decide +kernel
def t158135 : CertTree := (.conflictDup 1 3 6 8)
theorem t158135_ok : checkTreeNode 12 85 13 [1,2,12,8,11,7,9,5,0,4,6] [] [] t158135 = true := by
  decide +kernel
def t158134 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158134_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,9,5,0,4,6] [12] [] t158134 = true := by
  decide +kernel
def t158133 : CertTree := (.conflictDup 5 8 8 11)
theorem t158133_ok : checkTreeNode 12 85 13 [1,2,0,11,7,9,8,5,12,4,6] [] [] t158133 = true := by
  decide +kernel
def t158132 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e),(2,p 0x4a52)] [])
theorem t158132_ok : checkTreeNode 12 85 13 [1,2,12,11,7,9,8,5,0,4,6] [] [] t158132 = true := by
  decide +kernel
def t158131 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158131_ok : checkTreeNode 12 85 13 [1,2,0,11,7,9,8,5,0,4,6] [12] [] t158131 = true := by
  decide +kernel
def t158130 : CertTree := (.conflictDup 5 8 8 11)
theorem t158130_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,9,5,12,4,6] [] [] t158130 = true := by
  decide +kernel
def t158129 : CertTree := (.conflictDup 1 3 6 8)
theorem t158129_ok : checkTreeNode 12 85 13 [1,2,12,11,7,8,9,5,0,4,6] [] [] t158129 = true := by
  decide +kernel
def t158128 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158128_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,9,5,0,4,6] [12] [] t158128 = true := by
  decide +kernel
def t158127 : CertTree := (.conflictDup 5 8 8 11)
theorem t158127_ok : checkTreeNode 12 85 13 [1,2,0,7,11,9,8,5,12,4,6] [] [] t158127 = true := by
  decide +kernel
def t158126 : CertTree := (.conflictDup 0 4 5 8)
theorem t158126_ok : checkTreeNode 12 85 13 [1,2,12,7,11,9,8,5,0,4,6] [] [] t158126 = true := by
  decide +kernel
def t158125 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158125_ok : checkTreeNode 12 85 13 [1,2,0,7,11,9,8,5,0,4,6] [12] [] t158125 = true := by
  decide +kernel
def t158124 : CertTree := (.conflictDup 5 8 8 11)
theorem t158124_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,9,5,12,4,6] [] [] t158124 = true := by
  decide +kernel
def t158123 : CertTree := (.conflictDup 1 3 6 8)
theorem t158123_ok : checkTreeNode 12 85 13 [1,2,12,7,11,8,9,5,0,4,6] [] [] t158123 = true := by
  decide +kernel
def t158122 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158122_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,9,5,0,4,6] [12] [] t158122 = true := by
  decide +kernel
def t158121 : CertTree := (.conflictDup 6 8 8 10)
theorem t158121_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,11,5,12,4,6] [] [] t158121 = true := by
  decide +kernel
def t158120 : CertTree := (.conflictDup 0 3 3 5)
theorem t158120_ok : checkTreeNode 12 85 13 [1,2,12,7,8,9,11,5,0,4,6] [] [] t158120 = true := by
  decide +kernel
def t158119 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158119_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,11,5,0,4,6] [12] [] t158119 = true := by
  decide +kernel
def t118588 : CertTree := (.conflictDup 5 7 8 10)
theorem t118588_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,7,5,11,4,6] [] [] t118588 = true := by
  decide +kernel
def t118587 : CertTree := (.conflictDup 3 5 5 8)
theorem t118587_ok : checkTreeNode 12 85 12 [1,2,0,11,9,8,7,5,0,4,6] [] [] t118587 = true := by
  decide +kernel
def t118586 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t118586_ok : checkTreeNode 12 85 12 [1,2,11,0,9,8,7,5,0,4,6] [] [] t118586 = true := by
  decide +kernel
def t118585 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118585_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,7,5,0,4,6] [11] [] t118585 = true := by
  decide +kernel
def t118584 : CertTree := (.conflictDup 5 7 8 10)
theorem t118584_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,7,5,11,4,6] [] [] t118584 = true := by
  decide +kernel
def t118583 : CertTree := (.conflictDup 3 5 5 8)
theorem t118583_ok : checkTreeNode 12 85 12 [1,2,0,9,11,8,7,5,0,4,6] [] [] t118583 = true := by
  decide +kernel
def t118582 : CertTree := (.conflictDup 2 4 5 8)
theorem t118582_ok : checkTreeNode 12 85 12 [1,2,11,9,0,8,7,5,0,4,6] [] [] t118582 = true := by
  decide +kernel
def t118581 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118581_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,7,5,0,4,6] [11] [] t118581 = true := by
  decide +kernel
def t118580 : CertTree := (.conflictDup 5 8 8 11)
theorem t118580_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,7,5,11,4,6] [] [] t118580 = true := by
  decide +kernel
def t118579 : CertTree := (.advance 6 8 t158144)
theorem t118579_ok : checkTreeNode 12 85 12 [1,2,0,11,8,9,7,5,0,4,6] [] [] t118579 = true := by
  dsimp only [t118579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158144_ok]
  decide +kernel
def t118578 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t118578_ok : checkTreeNode 12 85 12 [1,2,11,0,8,9,7,5,0,4,6] [] [] t118578 = true := by
  decide +kernel
def t118577 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118577_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,7,5,0,4,6] [11] [] t118577 = true := by
  decide +kernel
def t118576 : CertTree := (.conflictDup 5 8 8 11)
theorem t118576_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,7,5,11,4,6] [] [] t118576 = true := by
  decide +kernel
def t118575 : CertTree := (.advance 6 8 t158143)
theorem t118575_ok : checkTreeNode 12 85 12 [1,2,0,8,11,9,7,5,0,4,6] [] [] t118575 = true := by
  dsimp only [t118575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158143_ok]
  decide +kernel
def t118574 : CertTree := (.conflictDup 1 4 5 8)
theorem t118574_ok : checkTreeNode 12 85 12 [1,2,11,8,0,9,7,5,0,4,6] [] [] t118574 = true := by
  decide +kernel
def t118573 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118573_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,7,5,0,4,6] [11] [] t118573 = true := by
  decide +kernel
def t118572 : CertTree := (.conflictDup 5 7 8 10)
theorem t118572_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,8,5,11,4,6] [] [] t118572 = true := by
  decide +kernel
def t118571 : CertTree := (.conflictDup 3 5 5 8)
theorem t118571_ok : checkTreeNode 12 85 12 [1,2,0,11,9,7,8,5,0,4,6] [] [] t118571 = true := by
  decide +kernel
def t118570 : CertTree := (.conflictDup 1 3 6 8)
theorem t118570_ok : checkTreeNode 12 85 12 [1,2,11,0,9,7,8,5,0,4,6] [] [] t118570 = true := by
  decide +kernel
def t118569 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118569_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,8,5,0,4,6] [11] [] t118569 = true := by
  decide +kernel
def t118568 : CertTree := (.conflictDup 5 7 8 10)
theorem t118568_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,8,5,11,4,6] [] [] t118568 = true := by
  decide +kernel
def t118567 : CertTree := (.conflictDup 3 5 5 8)
theorem t118567_ok : checkTreeNode 12 85 12 [1,2,0,9,11,7,8,5,0,4,6] [] [] t118567 = true := by
  decide +kernel
def t118566 : CertTree := (.conflictDup 1 3 6 8)
theorem t118566_ok : checkTreeNode 12 85 12 [1,2,11,9,0,7,8,5,0,4,6] [] [] t118566 = true := by
  decide +kernel
def t118565 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118565_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,8,5,0,4,6] [11] [] t118565 = true := by
  decide +kernel
def t118564 : CertTree := (.conflictDup 5 8 8 11)
theorem t118564_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,9,5,11,4,6] [] [] t118564 = true := by
  decide +kernel
def t118563 : CertTree := (.branch false t158140 [(2,t158141),(8,t158142)])
theorem t118563_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,9,5,0,4,6] [] [] t118563 = true := by
  dsimp only [t118563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158140_ok,t158141_ok,t158142_ok]
  decide +kernel
def t118562 : CertTree := (.conflictDup 0 3 6 8)
theorem t118562_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,9,5,0,4,6] [] [] t118562 = true := by
  decide +kernel
def t118561 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118561_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,9,5,0,4,6] [11] [] t118561 = true := by
  decide +kernel
def t118560 : CertTree := (.conflictDup 4 6 8 10)
theorem t118560_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,0,5,11,4,6] [] [] t118560 = true := by
  decide +kernel
def t118559 : CertTree := (.branch false t158137 [(2,t158138),(8,t158139)])
theorem t118559_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,11,5,0,4,6] [] [] t118559 = true := by
  dsimp only [t118559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158137_ok,t158138_ok,t158139_ok]
  decide +kernel
def t118558 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t118558_ok : checkTreeNode 12 85 12 [1,2,11,9,8,7,0,5,0,4,6] [] [] t118558 = true := by
  decide +kernel
def t118557 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118557_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,0,5,0,4,6] [11] [] t118557 = true := by
  decide +kernel
def t118556 : CertTree := (.conflictDup 5 8 8 11)
theorem t118556_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,9,5,11,4,6] [] [] t118556 = true := by
  decide +kernel
def t118555 : CertTree := (.branch false t158134 [(2,t158135),(8,t158136)])
theorem t118555_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,9,5,0,4,6] [] [] t118555 = true := by
  dsimp only [t118555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158134_ok,t158135_ok,t158136_ok]
  decide +kernel
def t118554 : CertTree := (.conflictDup 0 3 6 8)
theorem t118554_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,9,5,0,4,6] [] [] t118554 = true := by
  decide +kernel
def t118553 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118553_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,9,5,0,4,6] [11] [] t118553 = true := by
  decide +kernel
def t118552 : CertTree := (.conflictDup 4 6 7 9)
theorem t118552_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,0,5,11,4,6] [] [] t118552 = true := by
  decide +kernel
def t118551 : CertTree := (.conflictDup 4 6 6 8)
theorem t118551_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,11,5,0,4,6] [] [] t118551 = true := by
  decide +kernel
def t118550 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t118550_ok : checkTreeNode 12 85 12 [1,2,11,8,9,7,0,5,0,4,6] [] [] t118550 = true := by
  decide +kernel
def t118549 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118549_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,0,5,0,4,6] [11] [] t118549 = true := by
  decide +kernel
def t118548 : CertTree := (.conflictDup 4 6 7 9)
theorem t118548_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,8,5,11,4,6] [] [] t118548 = true := by
  decide +kernel
def t118547 : CertTree := (.branch false t158131 [(2,t158132),(8,t158133)])
theorem t118547_ok : checkTreeNode 12 85 12 [1,2,0,11,7,9,8,5,0,4,6] [] [] t118547 = true := by
  dsimp only [t118547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158131_ok,t158132_ok,t158133_ok]
  decide +kernel
def t118546 : CertTree := (.conflictDup 1 3 6 8)
theorem t118546_ok : checkTreeNode 12 85 12 [1,2,11,0,7,9,8,5,0,4,6] [] [] t118546 = true := by
  decide +kernel
def t118545 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118545_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,8,5,0,4,6] [11] [] t118545 = true := by
  decide +kernel
def t118544 : CertTree := (.conflictDup 4 6 8 10)
theorem t118544_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,9,5,11,4,6] [] [] t118544 = true := by
  decide +kernel
def t118543 : CertTree := (.branch false t158128 [(2,t158129),(8,t158130)])
theorem t118543_ok : checkTreeNode 12 85 12 [1,2,0,11,7,8,9,5,0,4,6] [] [] t118543 = true := by
  dsimp only [t118543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158128_ok,t158129_ok,t158130_ok]
  decide +kernel
def t118542 : CertTree := (.conflictDup 0 3 6 8)
theorem t118542_ok : checkTreeNode 12 85 12 [1,2,11,0,7,8,9,5,0,4,6] [] [] t118542 = true := by
  decide +kernel
def t118541 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118541_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,9,5,0,4,6] [11] [] t118541 = true := by
  decide +kernel
def t118540 : CertTree := (.conflictDup 4 6 8 10)
theorem t118540_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,0,5,11,4,6] [] [] t118540 = true := by
  decide +kernel
def t118539 : CertTree := (.conflictDup 3 5 6 8)
theorem t118539_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,11,5,0,4,6] [] [] t118539 = true := by
  decide +kernel
def t118538 : CertTree := (.dual 10002 [(1429,p 0x5cb4a0890730739439c8),(1428,p 0x94a439ce)] [])
theorem t118538_ok : checkTreeNode 12 85 12 [1,2,11,9,7,8,0,5,0,4,6] [] [] t118538 = true := by
  decide +kernel
def t118537 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118537_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,0,5,0,4,6] [11] [] t118537 = true := by
  decide +kernel
def t118536 : CertTree := (.dual 10003 [(357,p 0x4c831431882c418820c2),(1072,p 0x44731431882c418820c2),(357,p 0x1a318a)] [])
theorem t118536_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,11,5,9,4,6] [] [] t118536 = true := by
  decide +kernel
def t118535 : CertTree := (.conflictDup 4 6 7 10)
theorem t118535_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,0,5,9,4,6] [] [] t118535 = true := by
  decide +kernel
def t118534 : CertTree := (.conflictDup 2 4 8 11)
theorem t118534_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,0,5,9,4,6] [] [] t118534 = true := by
  decide +kernel
def t118533 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t118533_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,0,5,9,4,6] [11] [] t118533 = true := by
  decide +kernel
def t118532 : CertTree := (.conflictDup 3 5 8 10)
theorem t118532_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,0,5,11,4,6] [] [] t118532 = true := by
  decide +kernel
def t118531 : CertTree := (.conflictDup 4 6 6 8)
theorem t118531_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,11,5,0,4,6] [] [] t118531 = true := by
  decide +kernel
def t118530 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t118530_ok : checkTreeNode 12 85 12 [1,2,11,8,7,9,0,5,0,4,6] [] [] t118530 = true := by
  decide +kernel
def t118529 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118529_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,0,5,0,4,6] [11] [] t118529 = true := by
  decide +kernel
def t118528 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118528_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,8,5,11,4,6] [] [] t118528 = true := by
  decide +kernel
def t118527 : CertTree := (.branch false t158125 [(2,t158126),(8,t158127)])
theorem t118527_ok : checkTreeNode 12 85 12 [1,2,0,7,11,9,8,5,0,4,6] [] [] t118527 = true := by
  dsimp only [t118527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158125_ok,t158126_ok,t158127_ok]
  decide +kernel
def t118526 : CertTree := (.conflictDup 1 3 6 8)
theorem t118526_ok : checkTreeNode 12 85 12 [1,2,11,7,0,9,8,5,0,4,6] [] [] t118526 = true := by
  decide +kernel
def t118525 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118525_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,8,5,0,4,6] [11] [] t118525 = true := by
  decide +kernel
def t118524 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t118524_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,9,5,11,4,6] [] [] t118524 = true := by
  decide +kernel
def t118523 : CertTree := (.branch false t158122 [(2,t158123),(8,t158124)])
theorem t118523_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,9,5,0,4,6] [] [] t118523 = true := by
  dsimp only [t118523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158122_ok,t158123_ok,t158124_ok]
  decide +kernel
def t118522 : CertTree := (.conflictDup 0 3 6 8)
theorem t118522_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,9,5,0,4,6] [] [] t118522 = true := by
  decide +kernel
def t118521 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118521_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,9,5,0,4,6] [11] [] t118521 = true := by
  decide +kernel
def t118520 : CertTree := (.conflictDup 3 5 7 9)
theorem t118520_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,0,5,11,4,6] [] [] t118520 = true := by
  decide +kernel
def t118519 : CertTree := (.conflictDup 3 5 6 8)
theorem t118519_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,11,5,0,4,6] [] [] t118519 = true := by
  decide +kernel
def t118518 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t118518_ok : checkTreeNode 12 85 12 [1,2,11,7,9,8,0,5,0,4,6] [] [] t118518 = true := by
  decide +kernel
def t118517 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118517_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,0,5,0,4,6] [11] [] t118517 = true := by
  decide +kernel
def t118516 : CertTree := (.conflictDup 3 5 8 10)
theorem t118516_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,0,5,11,4,6] [] [] t118516 = true := by
  decide +kernel
def t118515 : CertTree := (.branch false t158119 [(2,t158120),(8,t158121)])
theorem t118515_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,11,5,0,4,6] [] [] t118515 = true := by
  dsimp only [t118515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158119_ok,t158120_ok,t158121_ok]
  decide +kernel
def t118514 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t118514_ok : checkTreeNode 12 85 12 [1,2,11,7,8,9,0,5,0,4,6] [] [] t118514 = true := by
  decide +kernel
def t118513 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118513_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,0,5,0,4,6] [11] [] t118513 = true := by
  decide +kernel
def t80861 : CertTree := (.branch false t118585 [(2,t118586),(3,t118587),(8,t118588)])
theorem t80861_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,7,5,0,4,6] [] [] t80861 = true := by
  dsimp only [t80861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118585_ok,t118586_ok,t118587_ok,t118588_ok]
  decide +kernel
def t80860 : CertTree := (.branch false t118581 [(2,t118582),(4,t118583),(8,t118584)])
theorem t80860_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,7,5,0,4,6] [] [] t80860 = true := by
  dsimp only [t80860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118581_ok,t118582_ok,t118583_ok,t118584_ok]
  decide +kernel
def t80859 : CertTree := (.branch false t118577 [(2,t118578),(3,t118579),(8,t118580)])
theorem t80859_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,7,5,0,4,6] [] [] t80859 = true := by
  dsimp only [t80859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118577_ok,t118578_ok,t118579_ok,t118580_ok]
  decide +kernel
def t80858 : CertTree := (.branch false t118573 [(2,t118574),(4,t118575),(8,t118576)])
theorem t80858_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,7,5,0,4,6] [] [] t80858 = true := by
  dsimp only [t80858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118573_ok,t118574_ok,t118575_ok,t118576_ok]
  decide +kernel
def t80857 : CertTree := (.branch false t118569 [(2,t118570),(3,t118571),(8,t118572)])
theorem t80857_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,8,5,0,4,6] [] [] t80857 = true := by
  dsimp only [t80857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118569_ok,t118570_ok,t118571_ok,t118572_ok]
  decide +kernel
def t80856 : CertTree := (.branch false t118565 [(2,t118566),(4,t118567),(8,t118568)])
theorem t80856_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,8,5,0,4,6] [] [] t80856 = true := by
  dsimp only [t80856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118565_ok,t118566_ok,t118567_ok,t118568_ok]
  decide +kernel
def t80855 : CertTree := (.branch false t118561 [(2,t118562),(3,t118563),(8,t118564)])
theorem t80855_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,9,5,0,4,6] [] [] t80855 = true := by
  dsimp only [t80855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118561_ok,t118562_ok,t118563_ok,t118564_ok]
  decide +kernel
def t80854 : CertTree := (.branch false t118557 [(2,t118558),(6,t118559),(8,t118560)])
theorem t80854_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,5,0,4,6] [] [] t80854 = true := by
  dsimp only [t80854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118557_ok,t118558_ok,t118559_ok,t118560_ok]
  decide +kernel
def t80853 : CertTree := (.branch false t118553 [(2,t118554),(4,t118555),(8,t118556)])
theorem t80853_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,9,5,0,4,6] [] [] t80853 = true := by
  dsimp only [t80853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118553_ok,t118554_ok,t118555_ok,t118556_ok]
  decide +kernel
def t80852 : CertTree := (.branch false t118549 [(2,t118550),(6,t118551),(8,t118552)])
theorem t80852_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,5,0,4,6] [] [] t80852 = true := by
  dsimp only [t80852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118549_ok,t118550_ok,t118551_ok,t118552_ok]
  decide +kernel
def t80851 : CertTree := (.branch false t118545 [(2,t118546),(3,t118547),(8,t118548)])
theorem t80851_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,8,5,0,4,6] [] [] t80851 = true := by
  dsimp only [t80851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118545_ok,t118546_ok,t118547_ok,t118548_ok]
  decide +kernel
def t80850 : CertTree := (.branch false t118541 [(2,t118542),(3,t118543),(8,t118544)])
theorem t80850_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,9,5,0,4,6] [] [] t80850 = true := by
  dsimp only [t80850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118541_ok,t118542_ok,t118543_ok,t118544_ok]
  decide +kernel
def t80849 : CertTree := (.branch false t118537 [(2,t118538),(6,t118539),(8,t118540)])
theorem t80849_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,5,0,4,6] [] [] t80849 = true := by
  dsimp only [t80849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118537_ok,t118538_ok,t118539_ok,t118540_ok]
  decide +kernel
def t80848 : CertTree := (.branch false t118533 [(2,t118534),(5,t118535),(6,t118536)])
theorem t80848_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,0,5,9,4,6] [] [] t80848 = true := by
  dsimp only [t80848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118533_ok,t118534_ok,t118535_ok,t118536_ok]
  decide +kernel
def t80847 : CertTree := (.branch false t118529 [(2,t118530),(6,t118531),(8,t118532)])
theorem t80847_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,5,0,4,6] [] [] t80847 = true := by
  dsimp only [t80847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118529_ok,t118530_ok,t118531_ok,t118532_ok]
  decide +kernel
def t80846 : CertTree := (.branch false t118525 [(2,t118526),(4,t118527),(8,t118528)])
theorem t80846_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,8,5,0,4,6] [] [] t80846 = true := by
  dsimp only [t80846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118525_ok,t118526_ok,t118527_ok,t118528_ok]
  decide +kernel
def t80845 : CertTree := (.branch false t118521 [(2,t118522),(4,t118523),(8,t118524)])
theorem t80845_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,9,5,0,4,6] [] [] t80845 = true := by
  dsimp only [t80845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118521_ok,t118522_ok,t118523_ok,t118524_ok]
  decide +kernel
def t80844 : CertTree := (.branch false t118517 [(2,t118518),(6,t118519),(8,t118520)])
theorem t80844_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,5,0,4,6] [] [] t80844 = true := by
  dsimp only [t80844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118517_ok,t118518_ok,t118519_ok,t118520_ok]
  decide +kernel
def t80843 : CertTree := (.branch false t118513 [(2,t118514),(6,t118515),(8,t118516)])
theorem t80843_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,5,0,4,6] [] [] t80843 = true := by
  dsimp only [t80843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118513_ok,t118514_ok,t118515_ok,t118516_ok]
  decide +kernel
def t45367 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t45367_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,7,5,9,4,6] [] [] t45367 = true := by
  decide +kernel
def t45366 : CertTree := (.advance 9 11 t80861)
theorem t45366_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,7,5,0,4,6] [] [] t45366 = true := by
  dsimp only [t45366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80861_ok]
  decide +kernel
def t45365 : CertTree := (.advance 9 11 t80860)
theorem t45365_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,7,5,0,4,6] [] [] t45365 = true := by
  dsimp only [t45365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80860_ok]
  decide +kernel
def t45364 : CertTree := (.conflictDup 0 3 6 8)
theorem t45364_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,7,5,0,4,6] [] [] t45364 = true := by
  decide +kernel
def t45363 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t45363_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,7,5,0,4,6] [9] [] t45363 = true := by
  decide +kernel
def t45362 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45362_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,5,9,4,6] [] [] t45362 = true := by
  decide +kernel
def t45361 : CertTree := (.advance 9 11 t80859)
theorem t45361_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,7,5,0,4,6] [] [] t45361 = true := by
  dsimp only [t45361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80859_ok]
  decide +kernel
def t45360 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45360_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,7,5,0,4,6] [] [] t45360 = true := by
  decide +kernel
def t45359 : CertTree := (.conflictDup 0 3 6 8)
theorem t45359_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,7,5,0,4,6] [] [] t45359 = true := by
  decide +kernel
def t45358 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45358_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,5,0,4,6] [9] [] t45358 = true := by
  decide +kernel
def t45357 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45357_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,5,9,4,6] [] [] t45357 = true := by
  decide +kernel
def t45356 : CertTree := (.advance 9 11 t80858)
theorem t45356_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,7,5,0,4,6] [] [] t45356 = true := by
  dsimp only [t45356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80858_ok]
  decide +kernel
def t45355 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45355_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,7,5,0,4,6] [] [] t45355 = true := by
  decide +kernel
def t45354 : CertTree := (.conflictDup 0 3 6 8)
theorem t45354_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,7,5,0,4,6] [] [] t45354 = true := by
  decide +kernel
def t45353 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45353_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,5,0,4,6] [9] [] t45353 = true := by
  decide +kernel
def t45352 : CertTree := (.conflictDup 6 8 8 10)
theorem t45352_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,5,9,4,6] [] [] t45352 = true := by
  decide +kernel
def t45351 : CertTree := (.advance 9 11 t80857)
theorem t45351_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,8,5,0,4,6] [] [] t45351 = true := by
  dsimp only [t45351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80857_ok]
  decide +kernel
def t45350 : CertTree := (.advance 9 11 t80856)
theorem t45350_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,8,5,0,4,6] [] [] t45350 = true := by
  dsimp only [t45350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80856_ok]
  decide +kernel
def t45349 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t45349_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,8,5,0,4,6] [] [] t45349 = true := by
  decide +kernel
def t45348 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t45348_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,5,0,4,6] [9] [] t45348 = true := by
  decide +kernel
def t45347 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t45347_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,5,9,4,6] [] [] t45347 = true := by
  decide +kernel
def t45346 : CertTree := (.advance 9 11 t80855)
theorem t45346_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,9,5,0,4,6] [] [] t45346 = true := by
  dsimp only [t45346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80855_ok]
  decide +kernel
def t45345 : CertTree := (.advance 9 11 t80854)
theorem t45345_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,0,5,0,4,6] [] [] t45345 = true := by
  dsimp only [t45345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80854_ok]
  decide +kernel
def t45344 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t45344_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,0,5,0,4,6] [] [] t45344 = true := by
  decide +kernel
def t45343 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45343_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,5,0,4,6] [9] [] t45343 = true := by
  decide +kernel
def t45342 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t45342_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,5,9,4,6] [] [] t45342 = true := by
  decide +kernel
def t45341 : CertTree := (.advance 9 11 t80853)
theorem t45341_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,9,5,0,4,6] [] [] t45341 = true := by
  dsimp only [t45341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80853_ok]
  decide +kernel
def t45340 : CertTree := (.advance 9 11 t80852)
theorem t45340_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,0,5,0,4,6] [] [] t45340 = true := by
  dsimp only [t45340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80852_ok]
  decide +kernel
def t45339 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t45339_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,0,5,0,4,6] [] [] t45339 = true := by
  decide +kernel
def t45338 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45338_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,5,0,4,6] [9] [] t45338 = true := by
  decide +kernel
def t45337 : CertTree := (.conflictDup 6 8 8 10)
theorem t45337_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,5,9,4,6] [] [] t45337 = true := by
  decide +kernel
def t45336 : CertTree := (.advance 9 11 t80851)
theorem t45336_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,8,5,0,4,6] [] [] t45336 = true := by
  dsimp only [t45336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80851_ok]
  decide +kernel
def t45335 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45335_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,8,5,0,4,6] [] [] t45335 = true := by
  decide +kernel
def t45334 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t45334_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,8,5,0,4,6] [] [] t45334 = true := by
  decide +kernel
def t45333 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45333_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,5,0,4,6] [9] [] t45333 = true := by
  decide +kernel
def t45332 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t45332_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,5,9,4,6] [] [] t45332 = true := by
  decide +kernel
def t45331 : CertTree := (.advance 9 11 t80850)
theorem t45331_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,9,5,0,4,6] [] [] t45331 = true := by
  dsimp only [t45331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80850_ok]
  decide +kernel
def t45330 : CertTree := (.advance 9 11 t80849)
theorem t45330_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,0,5,0,4,6] [] [] t45330 = true := by
  dsimp only [t45330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80849_ok]
  decide +kernel
def t45329 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t45329_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,0,5,0,4,6] [] [] t45329 = true := by
  decide +kernel
def t45328 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45328_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,5,0,4,6] [9] [] t45328 = true := by
  decide +kernel
def t45327 : CertTree := (.advance 9 11 t80848)
theorem t45327_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,5,9,4,6] [] [] t45327 = true := by
  dsimp only [t45327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80848_ok]
  decide +kernel
def t45326 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45326_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,9,5,0,4,6] [] [] t45326 = true := by
  decide +kernel
def t45325 : CertTree := (.advance 9 11 t80847)
theorem t45325_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,0,5,0,4,6] [] [] t45325 = true := by
  dsimp only [t45325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80847_ok]
  decide +kernel
def t45324 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t45324_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,0,5,0,4,6] [] [] t45324 = true := by
  decide +kernel
def t45323 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t45323_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,5,0,4,6] [9] [] t45323 = true := by
  decide +kernel
def t45322 : CertTree := (.conflictDup 6 8 8 10)
theorem t45322_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,5,9,4,6] [] [] t45322 = true := by
  decide +kernel
def t45321 : CertTree := (.advance 9 11 t80846)
theorem t45321_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,8,5,0,4,6] [] [] t45321 = true := by
  dsimp only [t45321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80846_ok]
  decide +kernel
def t45320 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45320_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,8,5,0,4,6] [] [] t45320 = true := by
  decide +kernel
def t45319 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e45118a40a51852882942),(417,p 0xb96940a49c8a23148),(1250,p 0x318c)] [])
theorem t45319_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,8,5,0,4,6] [] [] t45319 = true := by
  decide +kernel
def t45318 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45318_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,5,0,4,6] [9] [] t45318 = true := by
  decide +kernel
def t45317 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t45317_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,5,9,4,6] [] [] t45317 = true := by
  decide +kernel
def t45316 : CertTree := (.advance 9 11 t80845)
theorem t45316_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,9,5,0,4,6] [] [] t45316 = true := by
  dsimp only [t45316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80845_ok]
  decide +kernel
def t45315 : CertTree := (.advance 9 11 t80844)
theorem t45315_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,0,5,0,4,6] [] [] t45315 = true := by
  dsimp only [t45315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80844_ok]
  decide +kernel
def t45314 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t45314_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,0,5,0,4,6] [] [] t45314 = true := by
  decide +kernel
def t45313 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45313_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,5,0,4,6] [9] [] t45313 = true := by
  decide +kernel
def t45312 : CertTree := (.dual 10002 [(833,p 0x15447314318824418820c2),(834,p 0x13446314318824418820c2),(833,p 0x318c)] [])
theorem t45312_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,5,9,4,6] [] [] t45312 = true := by
  decide +kernel
def t45311 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45311_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,9,5,0,4,6] [] [] t45311 = true := by
  decide +kernel
def t45310 : CertTree := (.advance 9 11 t80843)
theorem t45310_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,0,5,0,4,6] [] [] t45310 = true := by
  dsimp only [t45310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80843_ok]
  decide +kernel
def t45309 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t45309_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,0,5,0,4,6] [] [] t45309 = true := by
  decide +kernel
def t45308 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t45308_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,5,0,4,6] [9] [] t45308 = true := by
  decide +kernel
def t22976 : CertTree := (.conflictDup 6 8 8 10)
theorem t22976_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,5,8,4,6] [] [] t22976 = true := by
  decide +kernel
def t22975 : CertTree := (.branch false t45363 [(2,t45364),(3,t45365),(4,t45366),(8,t45367)])
theorem t22975_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,5,0,4,6] [] [] t22975 = true := by
  dsimp only [t22975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45363_ok,t45364_ok,t45365_ok,t45366_ok,t45367_ok]
  decide +kernel
def t22974 : CertTree := (.branch false t45358 [(2,t45359),(3,t45360),(5,t45361),(8,t45362)])
theorem t22974_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,5,0,4,6] [] [] t22974 = true := by
  dsimp only [t22974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45358_ok,t45359_ok,t45360_ok,t45361_ok,t45362_ok]
  decide +kernel
def t22973 : CertTree := (.branch false t45353 [(2,t45354),(4,t45355),(5,t45356),(8,t45357)])
theorem t22973_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,5,0,4,6] [] [] t22973 = true := by
  dsimp only [t22973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45353_ok,t45354_ok,t45355_ok,t45356_ok,t45357_ok]
  decide +kernel
def t22972 : CertTree := (.conflictDup 1 3 9 11)
theorem t22972_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,5,0,4,6] [] [] t22972 = true := by
  decide +kernel
def t22971 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t22971_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,5,0,4,6] [8] [] t22971 = true := by
  decide +kernel
def t22970 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22970_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,5,8,4,6] [] [] t22970 = true := by
  decide +kernel
def t22969 : CertTree := (.branch false t45348 [(2,t45349),(3,t45350),(4,t45351),(8,t45352)])
theorem t22969_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,5,0,4,6] [] [] t22969 = true := by
  dsimp only [t22969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45348_ok,t45349_ok,t45350_ok,t45351_ok,t45352_ok]
  decide +kernel
def t22968 : CertTree := (.branch false t45343 [(2,t45344),(3,t45345),(6,t45346),(8,t45347)])
theorem t22968_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,5,0,4,6] [] [] t22968 = true := by
  dsimp only [t22968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45343_ok,t45344_ok,t45345_ok,t45346_ok,t45347_ok]
  decide +kernel
def t22967 : CertTree := (.branch false t45338 [(2,t45339),(4,t45340),(6,t45341),(8,t45342)])
theorem t22967_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,5,0,4,6] [] [] t22967 = true := by
  dsimp only [t22967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45338_ok,t45339_ok,t45340_ok,t45341_ok,t45342_ok]
  decide +kernel
def t22966 : CertTree := (.conflictDup 1 3 9 11)
theorem t22966_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,5,0,4,6] [] [] t22966 = true := by
  decide +kernel
def t22965 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22965_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,5,0,4,6] [8] [] t22965 = true := by
  decide +kernel
def t22964 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t22964_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,5,8,4,6] [] [] t22964 = true := by
  decide +kernel
def t22963 : CertTree := (.branch false t45333 [(2,t45334),(3,t45335),(5,t45336),(8,t45337)])
theorem t22963_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,5,0,4,6] [] [] t22963 = true := by
  dsimp only [t22963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45333_ok,t45334_ok,t45335_ok,t45336_ok,t45337_ok]
  decide +kernel
def t22962 : CertTree := (.branch false t45328 [(2,t45329),(3,t45330),(6,t45331),(8,t45332)])
theorem t22962_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,5,0,4,6] [] [] t22962 = true := by
  dsimp only [t22962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45328_ok,t45329_ok,t45330_ok,t45331_ok,t45332_ok]
  decide +kernel
def t22961 : CertTree := (.branch false t45323 [(2,t45324),(5,t45325),(6,t45326),(8,t45327)])
theorem t22961_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,5,0,4,6] [] [] t22961 = true := by
  dsimp only [t22961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45323_ok,t45324_ok,t45325_ok,t45326_ok,t45327_ok]
  decide +kernel
def t22960 : CertTree := (.conflictDup 1 3 9 11)
theorem t22960_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,5,0,4,6] [] [] t22960 = true := by
  decide +kernel
def t22959 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22959_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,5,0,4,6] [8] [] t22959 = true := by
  decide +kernel
def t22958 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t22958_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,5,8,4,6] [] [] t22958 = true := by
  decide +kernel
def t22957 : CertTree := (.branch false t45318 [(2,t45319),(4,t45320),(5,t45321),(8,t45322)])
theorem t22957_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,5,0,4,6] [] [] t22957 = true := by
  dsimp only [t22957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45318_ok,t45319_ok,t45320_ok,t45321_ok,t45322_ok]
  decide +kernel
def t22956 : CertTree := (.branch false t45313 [(2,t45314),(4,t45315),(6,t45316),(8,t45317)])
theorem t22956_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,5,0,4,6] [] [] t22956 = true := by
  dsimp only [t22956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45313_ok,t45314_ok,t45315_ok,t45316_ok,t45317_ok]
  decide +kernel
def t22955 : CertTree := (.branch false t45308 [(2,t45309),(5,t45310),(6,t45311),(8,t45312)])
theorem t22955_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,5,0,4,6] [] [] t22955 = true := by
  dsimp only [t22955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45308_ok,t45309_ok,t45310_ok,t45311_ok,t45312_ok]
  decide +kernel
def t22954 : CertTree := (.conflictDup 1 3 9 11)
theorem t22954_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,5,0,4,6] [] [] t22954 = true := by
  decide +kernel
def t22953 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t22953_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,5,0,4,6] [8] [] t22953 = true := by
  decide +kernel
def t11147 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t11147_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,5,7,4,6] [] [] t11147 = true := by
  decide +kernel
def t11146 : CertTree := (.branch false t22971 [(2,t22972),(3,t22973),(4,t22974),(5,t22975),(8,t22976)])
theorem t11146_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,5,0,4,6] [] [] t11146 = true := by
  dsimp only [t11146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22971_ok,t22972_ok,t22973_ok,t22974_ok,t22975_ok,t22976_ok]
  decide +kernel
def t11145 : CertTree := (.branch false t22965 [(2,t22966),(3,t22967),(4,t22968),(6,t22969),(8,t22970)])
theorem t11145_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,5,0,4,6] [] [] t11145 = true := by
  dsimp only [t11145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22965_ok,t22966_ok,t22967_ok,t22968_ok,t22969_ok,t22970_ok]
  decide +kernel
def t11144 : CertTree := (.branch false t22959 [(2,t22960),(3,t22961),(5,t22962),(6,t22963),(8,t22964)])
theorem t11144_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,5,0,4,6] [] [] t11144 = true := by
  dsimp only [t11144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22959_ok,t22960_ok,t22961_ok,t22962_ok,t22963_ok,t22964_ok]
  decide +kernel
def t11143 : CertTree := (.branch false t22953 [(2,t22954),(4,t22955),(5,t22956),(6,t22957),(8,t22958)])
theorem t11143_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,5,0,4,6] [] [] t11143 = true := by
  dsimp only [t11143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22953_ok,t22954_ok,t22955_ok,t22956_ok,t22957_ok,t22958_ok]
  decide +kernel
def t11142 : CertTree := (.conflictDup 0 3 9 11)
theorem t11142_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,5,0,4,6] [] [] t11142 = true := by
  decide +kernel
def t11141 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t11141_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,5,0,4,6] [7] [] t11141 = true := by
  decide +kernel
def t4541 : CertTree := (.conflictDup 0 3 9 11)
theorem t4541_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,0,0,4,5] [] [] t4541 = true := by
  decide +kernel
def t4540 : CertTree := (.dual 48 [(2,p 0x5d75d344f34518828c2),(1,p 0x5d74d13cd2c418820c2),(2,p 0x5d74513cd24418820c2),(3,p 0x5d144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t4540_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,0,4,5] [6] [] t4540 = true := by
  decide +kernel
def t4531 : CertTree := (.branch false t11141 [(2,t11142),(3,t11143),(4,t11144),(5,t11145),(6,t11146),(8,t11147)])
theorem t4531_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,5,0,4,6] [] [] t4531 = true := by
  dsimp only [t4531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11141_ok,t11142_ok,t11143_ok,t11144_ok,t11145_ok,t11146_ok,t11147_ok]
  decide +kernel
end Pure12L85
