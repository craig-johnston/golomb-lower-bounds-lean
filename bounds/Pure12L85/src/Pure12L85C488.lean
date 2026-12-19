import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187613 : CertTree := (.conflictDup 5 7 8 10)
theorem t187613_ok : checkTreeNode 12 85 14 [1,4,0,2,9,8,12,6,13,7,3] [] [] t187613 = true := by
  decide +kernel
def t187612 : CertTree := (.conflictDup 0 3 6 8)
theorem t187612_ok : checkTreeNode 12 85 14 [1,4,13,2,9,8,12,6,0,7,3] [] [] t187612 = true := by
  decide +kernel
def t187611 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187611_ok : checkTreeNode 12 85 14 [1,4,0,2,9,8,12,6,0,7,3] [13] [] t187611 = true := by
  decide +kernel
def t160132 : CertTree := (.conflictDup 4 6 7 10)
theorem t160132_ok : checkTreeNode 12 85 13 [1,4,0,2,12,9,11,6,8,7,3] [] [] t160132 = true := by
  decide +kernel
def t160131 : CertTree := (.conflictDup 1 4 8 11)
theorem t160131_ok : checkTreeNode 12 85 13 [1,4,12,2,0,9,11,6,8,7,3] [] [] t160131 = true := by
  decide +kernel
def t160130 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160130_ok : checkTreeNode 12 85 13 [1,4,0,2,0,9,11,6,8,7,3] [12] [] t160130 = true := by
  decide +kernel
def t160129 : CertTree := (.conflictDup 6 8 8 11)
theorem t160129_ok : checkTreeNode 12 85 13 [1,4,0,2,11,9,12,6,8,7,3] [] [] t160129 = true := by
  decide +kernel
def t160128 : CertTree := (.conflictDup 1 4 8 11)
theorem t160128_ok : checkTreeNode 12 85 13 [1,4,12,2,11,9,0,6,8,7,3] [] [] t160128 = true := by
  decide +kernel
def t160127 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160127_ok : checkTreeNode 12 85 13 [1,4,0,2,11,9,0,6,8,7,3] [12] [] t160127 = true := by
  decide +kernel
def t160126 : CertTree := (.conflictDup 6 8 8 11)
theorem t160126_ok : checkTreeNode 12 85 13 [1,4,0,2,9,0,12,6,8,7,3] [] [] t160126 = true := by
  decide +kernel
def t160125 : CertTree := (.conflictDup 4 6 7 10)
theorem t160125_ok : checkTreeNode 12 85 13 [1,4,0,2,9,12,0,6,8,7,3] [] [] t160125 = true := by
  decide +kernel
def t160124 : CertTree := (.conflictDup 1 4 8 11)
theorem t160124_ok : checkTreeNode 12 85 13 [1,4,12,2,9,0,0,6,8,7,3] [] [] t160124 = true := by
  decide +kernel
def t160123 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160123_ok : checkTreeNode 12 85 13 [1,4,0,2,9,0,0,6,8,7,3] [12] [] t160123 = true := by
  decide +kernel
def t160122 : CertTree := (.conflictDup 3 6 8 11)
theorem t160122_ok : checkTreeNode 12 85 13 [1,4,0,2,11,9,8,6,12,7,3] [] [] t160122 = true := by
  decide +kernel
def t160121 : CertTree := (.conflictDup 2 4 6 8)
theorem t160121_ok : checkTreeNode 12 85 13 [1,4,12,2,11,9,8,6,0,7,3] [] [] t160121 = true := by
  decide +kernel
def t160120 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160120_ok : checkTreeNode 12 85 13 [1,4,0,2,11,9,8,6,0,7,3] [12] [] t160120 = true := by
  decide +kernel
def t160119 : CertTree := (.conflictDup 4 6 8 10)
theorem t160119_ok : checkTreeNode 12 85 13 [1,4,0,2,11,8,9,6,12,7,3] [] [] t160119 = true := by
  decide +kernel
def t160118 : CertTree := (.conflictDup 0 3 5 7)
theorem t160118_ok : checkTreeNode 12 85 13 [1,4,12,2,11,8,9,6,0,7,3] [] [] t160118 = true := by
  decide +kernel
def t160117 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160117_ok : checkTreeNode 12 85 13 [1,4,0,2,11,8,9,6,0,7,3] [12] [] t160117 = true := by
  decide +kernel
def t160116 : CertTree := (.conflictDup 3 6 8 10)
theorem t160116_ok : checkTreeNode 12 85 13 [1,4,0,2,9,8,0,6,12,7,3] [] [] t160116 = true := by
  decide +kernel
def t160115 : CertTree := (.branch false t187611 [(2,t187612),(8,t187613)])
theorem t160115_ok : checkTreeNode 12 85 13 [1,4,0,2,9,8,12,6,0,7,3] [] [] t160115 = true := by
  dsimp only [t160115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187611_ok,t187612_ok,t187613_ok]
  decide +kernel
def t160114 : CertTree := (.conflictDup 0 3 4 6)
theorem t160114_ok : checkTreeNode 12 85 13 [1,4,12,2,9,8,0,6,0,7,3] [] [] t160114 = true := by
  decide +kernel
def t160113 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160113_ok : checkTreeNode 12 85 13 [1,4,0,2,9,8,0,6,0,7,3] [12] [] t160113 = true := by
  decide +kernel
def t121574 : CertTree := (.branch false t160130 [(2,t160131),(4,t160132)])
theorem t121574_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,11,6,8,7,3] [] [] t121574 = true := by
  dsimp only [t121574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160130_ok,t160131_ok,t160132_ok]
  decide +kernel
def t121573 : CertTree := (.branch false t160127 [(2,t160128),(6,t160129)])
theorem t121573_ok : checkTreeNode 12 85 12 [1,4,0,2,11,9,0,6,8,7,3] [] [] t121573 = true := by
  dsimp only [t121573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160127_ok,t160128_ok,t160129_ok]
  decide +kernel
def t121572 : CertTree := (.conflictDup 0 4 8 11)
theorem t121572_ok : checkTreeNode 12 85 12 [1,4,11,2,0,9,0,6,8,7,3] [] [] t121572 = true := by
  decide +kernel
def t121571 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121571_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,0,6,8,7,3] [11] [] t121571 = true := by
  decide +kernel
def t121570 : CertTree := (.branch false t160123 [(2,t160124),(5,t160125),(6,t160126)])
theorem t121570_ok : checkTreeNode 12 85 12 [1,4,0,2,9,0,0,6,8,7,3] [] [] t121570 = true := by
  dsimp only [t121570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160123_ok,t160124_ok,t160125_ok,t160126_ok]
  decide +kernel
def t121569 : CertTree := (.conflictDup 5 7 8 11)
theorem t121569_ok : checkTreeNode 12 85 12 [1,4,0,2,0,11,8,6,9,7,3] [] [] t121569 = true := by
  decide +kernel
def t121568 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t121568_ok : checkTreeNode 12 85 12 [1,4,0,2,11,0,8,6,9,7,3] [] [] t121568 = true := by
  decide +kernel
def t121567 : CertTree := (.conflictDup 0 3 8 10)
theorem t121567_ok : checkTreeNode 12 85 12 [1,4,11,2,0,0,8,6,9,7,3] [] [] t121567 = true := by
  decide +kernel
def t121566 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121566_ok : checkTreeNode 12 85 12 [1,4,0,2,0,0,8,6,9,7,3] [11] [] t121566 = true := by
  decide +kernel
def t121565 : CertTree := (.conflictDup 5 7 7 9)
theorem t121565_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,8,6,11,7,3] [] [] t121565 = true := by
  decide +kernel
def t121564 : CertTree := (.branch false t160120 [(2,t160121),(8,t160122)])
theorem t121564_ok : checkTreeNode 12 85 12 [1,4,0,2,11,9,8,6,0,7,3] [] [] t121564 = true := by
  dsimp only [t121564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160120_ok,t160121_ok,t160122_ok]
  decide +kernel
def t121563 : CertTree := (.conflictDup 1 4 5 7)
theorem t121563_ok : checkTreeNode 12 85 12 [1,4,11,2,0,9,8,6,0,7,3] [] [] t121563 = true := by
  decide +kernel
def t121562 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121562_ok : checkTreeNode 12 85 12 [1,4,0,2,0,9,8,6,0,7,3] [11] [] t121562 = true := by
  decide +kernel
def t121561 : CertTree := (.conflictDup 5 7 8 11)
theorem t121561_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,11,6,9,7,3] [] [] t121561 = true := by
  decide +kernel
def t121560 : CertTree := (.conflictDup 4 6 8 11)
theorem t121560_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,0,6,9,7,3] [] [] t121560 = true := by
  decide +kernel
def t121559 : CertTree := (.conflictDup 0 3 8 10)
theorem t121559_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,0,6,9,7,3] [] [] t121559 = true := by
  decide +kernel
def t121558 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121558_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,0,6,9,7,3] [11] [] t121558 = true := by
  decide +kernel
def t121557 : CertTree := (.conflictDup 5 7 7 9)
theorem t121557_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,9,6,11,7,3] [] [] t121557 = true := by
  decide +kernel
def t121556 : CertTree := (.branch false t160117 [(2,t160118),(8,t160119)])
theorem t121556_ok : checkTreeNode 12 85 12 [1,4,0,2,11,8,9,6,0,7,3] [] [] t121556 = true := by
  dsimp only [t121556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160117_ok,t160118_ok,t160119_ok]
  decide +kernel
def t121555 : CertTree := (.conflictDup 1 3 6 8)
theorem t121555_ok : checkTreeNode 12 85 12 [1,4,11,2,0,8,9,6,0,7,3] [] [] t121555 = true := by
  decide +kernel
def t121554 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121554_ok : checkTreeNode 12 85 12 [1,4,0,2,0,8,9,6,0,7,3] [11] [] t121554 = true := by
  decide +kernel
def t121553 : CertTree := (.branch false t160113 [(2,t160114),(6,t160115),(8,t160116)])
theorem t121553_ok : checkTreeNode 12 85 12 [1,4,0,2,9,8,0,6,0,7,3] [] [] t121553 = true := by
  dsimp only [t121553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160113_ok,t160114_ok,t160115_ok,t160116_ok]
  decide +kernel
def t121552 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t121552_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,11,6,7,9,3] [] [] t121552 = true := by
  decide +kernel
def t121551 : CertTree := (.conflictDup 4 6 8 11)
theorem t121551_ok : checkTreeNode 12 85 12 [1,4,0,2,8,11,0,6,7,9,3] [] [] t121551 = true := by
  decide +kernel
def t121550 : CertTree := (.conflictDup 0 3 8 10)
theorem t121550_ok : checkTreeNode 12 85 12 [1,4,11,2,8,0,0,6,7,9,3] [] [] t121550 = true := by
  decide +kernel
def t121549 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121549_ok : checkTreeNode 12 85 12 [1,4,0,2,8,0,0,6,7,9,3] [11] [] t121549 = true := by
  decide +kernel
def t84627 : CertTree := (.branch false t121571 [(2,t121572),(4,t121573),(6,t121574)])
theorem t84627_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,0,6,8,7,3] [] [] t84627 = true := by
  dsimp only [t84627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121571_ok,t121572_ok,t121573_ok,t121574_ok]
  decide +kernel
def t84626 : CertTree := (.advance 3 5 t121570)
theorem t84626_ok : checkTreeNode 12 85 11 [1,4,0,2,9,0,0,6,8,7,3] [] [] t84626 = true := by
  dsimp only [t84626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121570_ok]
  decide +kernel
def t84625 : CertTree := (.branch false t121566 [(2,t121567),(4,t121568),(5,t121569)])
theorem t84625_ok : checkTreeNode 12 85 11 [1,4,0,2,0,0,8,6,9,7,3] [] [] t84625 = true := by
  dsimp only [t84625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121566_ok,t121567_ok,t121568_ok,t121569_ok]
  decide +kernel
def t84624 : CertTree := (.branch false t121562 [(2,t121563),(4,t121564),(8,t121565)])
theorem t84624_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,8,6,0,7,3] [] [] t84624 = true := by
  dsimp only [t84624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121562_ok,t121563_ok,t121564_ok,t121565_ok]
  decide +kernel
def t84623 : CertTree := (.branch false t121558 [(2,t121559),(4,t121560),(6,t121561)])
theorem t84623_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,6,9,7,3] [] [] t84623 = true := by
  dsimp only [t84623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121558_ok,t121559_ok,t121560_ok,t121561_ok]
  decide +kernel
def t84622 : CertTree := (.branch false t121554 [(2,t121555),(4,t121556),(8,t121557)])
theorem t84622_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,9,6,0,7,3] [] [] t84622 = true := by
  dsimp only [t84622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121554_ok,t121555_ok,t121556_ok,t121557_ok]
  decide +kernel
def t84621 : CertTree := (.advance 3 5 t121553)
theorem t84621_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,0,6,0,7,3] [] [] t84621 = true := by
  dsimp only [t84621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121553_ok]
  decide +kernel
def t84620 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t84620_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,10,6,7,8,3] [] [] t84620 = true := by
  decide +kernel
def t84619 : CertTree := (.conflictDup 3 6 7 10)
theorem t84619_ok : checkTreeNode 12 85 11 [1,4,0,2,10,9,0,6,7,8,3] [] [] t84619 = true := by
  decide +kernel
def t84618 : CertTree := (.conflictDup 0 3 8 10)
theorem t84618_ok : checkTreeNode 12 85 11 [1,4,10,2,0,9,0,6,7,8,3] [] [] t84618 = true := by
  decide +kernel
def t84617 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84617_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,0,6,7,8,3] [10] [] t84617 = true := by
  decide +kernel
def t84616 : CertTree := (.conflictDup 6 8 8 10)
theorem t84616_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,10,6,7,9,3] [] [] t84616 = true := by
  decide +kernel
def t84615 : CertTree := (.conflictDup 3 5 9 11)
theorem t84615_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,0,6,7,9,3] [] [] t84615 = true := by
  decide +kernel
def t84614 : CertTree := (.conflictDup 2 4 9 11)
theorem t84614_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,0,6,7,9,3] [] [] t84614 = true := by
  decide +kernel
def t84613 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84613_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,0,6,7,9,3] [10] [] t84613 = true := by
  decide +kernel
def t84612 : CertTree := (.conflictDup 7 9 9 11)
theorem t84612_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,0,6,7,10,3] [] [] t84612 = true := by
  decide +kernel
def t84611 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t84611_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,10,6,7,0,3] [] [] t84611 = true := by
  decide +kernel
def t84610 : CertTree := (.conflictDup 0 4 4 6)
theorem t84610_ok : checkTreeNode 12 85 11 [1,4,10,2,9,8,0,6,7,0,3] [] [] t84610 = true := by
  decide +kernel
def t84609 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t84609_ok : checkTreeNode 12 85 11 [1,4,0,2,9,8,0,6,7,0,3] [10] [] t84609 = true := by
  decide +kernel
def t84608 : CertTree := (.branch false t121549 [(2,t121550),(5,t121551),(6,t121552)])
theorem t84608_ok : checkTreeNode 12 85 11 [1,4,0,2,8,0,0,6,7,9,3] [] [] t84608 = true := by
  dsimp only [t84608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121549_ok,t121550_ok,t121551_ok,t121552_ok]
  decide +kernel
def t84607 : CertTree := (.conflictDup 5 7 7 9)
theorem t84607_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,7,6,10,8,3] [] [] t84607 = true := by
  decide +kernel
def t84606 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t84606_ok : checkTreeNode 12 85 11 [1,4,0,2,10,9,7,6,0,8,3] [] [] t84606 = true := by
  decide +kernel
def t84605 : CertTree := (.conflictDup 1 4 5 7)
theorem t84605_ok : checkTreeNode 12 85 11 [1,4,10,2,0,9,7,6,0,8,3] [] [] t84605 = true := by
  decide +kernel
def t84604 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84604_ok : checkTreeNode 12 85 11 [1,4,0,2,0,9,7,6,0,8,3] [10] [] t84604 = true := by
  decide +kernel
def t84603 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84603_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,7,6,10,9,3] [] [] t84603 = true := by
  decide +kernel
def t84602 : CertTree := (.conflictDup 3 5 9 11)
theorem t84602_ok : checkTreeNode 12 85 11 [1,4,0,2,10,8,7,6,0,9,3] [] [] t84602 = true := by
  decide +kernel
def t84601 : CertTree := (.conflictDup 2 4 9 11)
theorem t84601_ok : checkTreeNode 12 85 11 [1,4,10,2,0,8,7,6,0,9,3] [] [] t84601 = true := by
  decide +kernel
def t84600 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84600_ok : checkTreeNode 12 85 11 [1,4,0,2,0,8,7,6,0,9,3] [10] [] t84600 = true := by
  decide +kernel
def t84599 : CertTree := (.conflictDup 5 7 8 10)
theorem t84599_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,10,6,9,8,3] [] [] t84599 = true := by
  decide +kernel
def t84598 : CertTree := (.conflictDup 4 6 8 10)
theorem t84598_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,0,6,9,8,3] [] [] t84598 = true := by
  decide +kernel
def t84597 : CertTree := (.conflictDup 0 4 8 10)
theorem t84597_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,0,6,9,8,3] [] [] t84597 = true := by
  decide +kernel
def t84596 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84596_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,6,9,8,3] [10] [] t84596 = true := by
  decide +kernel
def t84595 : CertTree := (.conflictDup 5 7 7 9)
theorem t84595_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,9,6,10,8,3] [] [] t84595 = true := by
  decide +kernel
def t84594 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t84594_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,9,6,0,8,3] [] [] t84594 = true := by
  decide +kernel
def t84593 : CertTree := (.conflictDup 0 3 6 8)
theorem t84593_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,9,6,0,8,3] [] [] t84593 = true := by
  decide +kernel
def t84592 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84592_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,9,6,0,8,3] [10] [] t84592 = true := by
  decide +kernel
def t84591 : CertTree := (.conflictDup 5 7 8 10)
theorem t84591_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,10,6,8,9,3] [] [] t84591 = true := by
  decide +kernel
def t84590 : CertTree := (.conflictDup 3 5 9 11)
theorem t84590_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,0,6,8,9,3] [] [] t84590 = true := by
  decide +kernel
def t84589 : CertTree := (.conflictDup 2 4 9 11)
theorem t84589_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,0,6,8,9,3] [] [] t84589 = true := by
  decide +kernel
def t84588 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84588_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,0,6,8,9,3] [10] [] t84588 = true := by
  decide +kernel
def t84587 : CertTree := (.conflictDup 3 6 8 10)
theorem t84587_ok : checkTreeNode 12 85 11 [1,4,0,2,9,7,0,6,8,10,3] [] [] t84587 = true := by
  decide +kernel
def t84586 : CertTree := (.conflictDup 4 6 6 8)
theorem t84586_ok : checkTreeNode 12 85 11 [1,4,0,2,9,7,10,6,8,0,3] [] [] t84586 = true := by
  decide +kernel
def t84585 : CertTree := (.conflictDup 1 3 7 9)
theorem t84585_ok : checkTreeNode 12 85 11 [1,4,10,2,9,7,0,6,8,0,3] [] [] t84585 = true := by
  decide +kernel
def t84584 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t84584_ok : checkTreeNode 12 85 11 [1,4,0,2,9,7,0,6,8,0,3] [10] [] t84584 = true := by
  decide +kernel
def t84583 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t84583_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,8,6,10,9,3] [] [] t84583 = true := by
  decide +kernel
def t84582 : CertTree := (.conflictDup 3 5 9 11)
theorem t84582_ok : checkTreeNode 12 85 11 [1,4,0,2,10,7,8,6,0,9,3] [] [] t84582 = true := by
  decide +kernel
def t84581 : CertTree := (.conflictDup 2 4 9 11)
theorem t84581_ok : checkTreeNode 12 85 11 [1,4,10,2,0,7,8,6,0,9,3] [] [] t84581 = true := by
  decide +kernel
def t84580 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t84580_ok : checkTreeNode 12 85 11 [1,4,0,2,0,7,8,6,0,9,3] [10] [] t84580 = true := by
  decide +kernel
def t48654 : CertTree := (.conflictDup 6 8 8 10)
theorem t48654_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,9,6,8,7,3] [] [] t48654 = true := by
  decide +kernel
def t48653 : CertTree := (.advance 9 11 t84627)
theorem t48653_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,0,6,8,7,3] [] [] t48653 = true := by
  dsimp only [t48653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84627_ok]
  decide +kernel
def t48652 : CertTree := (.advance 9 11 t84626)
theorem t48652_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,0,6,8,7,3] [] [] t48652 = true := by
  dsimp only [t48652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84626_ok]
  decide +kernel
def t48651 : CertTree := (.conflictDup 1 4 8 10)
theorem t48651_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,0,6,8,7,3] [] [] t48651 = true := by
  decide +kernel
def t48650 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t48650_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,0,6,8,7,3] [9] [] t48650 = true := by
  decide +kernel
def t48649 : CertTree := (.advance 9 11 t84625)
theorem t48649_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,8,6,9,7,3] [] [] t48649 = true := by
  dsimp only [t48649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84625_ok]
  decide +kernel
def t48648 : CertTree := (.advance 9 11 t84624)
theorem t48648_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,8,6,0,7,3] [] [] t48648 = true := by
  dsimp only [t48648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84624_ok]
  decide +kernel
def t48647 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t48647_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,8,6,0,7,3] [] [] t48647 = true := by
  decide +kernel
def t48646 : CertTree := (.conflictDup 0 3 6 8)
theorem t48646_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,8,6,0,7,3] [] [] t48646 = true := by
  decide +kernel
def t48645 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48645_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,8,6,0,7,3] [9] [] t48645 = true := by
  decide +kernel
def t48644 : CertTree := (.advance 9 11 t84623)
theorem t48644_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,6,9,7,3] [] [] t48644 = true := by
  dsimp only [t48644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84623_ok]
  decide +kernel
def t48643 : CertTree := (.advance 9 11 t84622)
theorem t48643_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,9,6,0,7,3] [] [] t48643 = true := by
  dsimp only [t48643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84622_ok]
  decide +kernel
def t48642 : CertTree := (.advance 9 11 t84621)
theorem t48642_ok : checkTreeNode 12 85 10 [1,4,0,2,9,8,0,6,0,7,3] [] [] t48642 = true := by
  dsimp only [t48642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84621_ok]
  decide +kernel
def t48641 : CertTree := (.dual 8 [(1,p 0xb92941120e61a3148),(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t48641_ok : checkTreeNode 12 85 10 [1,4,9,2,0,8,0,6,0,7,3] [] [] t48641 = true := by
  decide +kernel
def t48640 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48640_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,6,0,7,3] [9] [] t48640 = true := by
  decide +kernel
def t48639 : CertTree := (.conflictDup 6 8 8 10)
theorem t48639_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,9,6,7,8,3] [] [] t48639 = true := by
  decide +kernel
def t48638 : CertTree := (.branch false t84617 [(2,t84618),(4,t84619),(6,t84620)])
theorem t48638_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,0,6,7,8,3] [] [] t48638 = true := by
  dsimp only [t48638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84617_ok,t84618_ok,t84619_ok,t84620_ok]
  decide +kernel
def t48637 : CertTree := (.conflictDup 3 5 9 11)
theorem t48637_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,0,6,7,8,3] [] [] t48637 = true := by
  decide +kernel
def t48636 : CertTree := (.conflictDup 2 4 9 11)
theorem t48636_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,0,6,7,8,3] [] [] t48636 = true := by
  decide +kernel
def t48635 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t48635_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,0,6,7,8,3] [9] [] t48635 = true := by
  decide +kernel
def t48634 : CertTree := (.branch false t84613 [(2,t84614),(4,t84615),(6,t84616)])
theorem t48634_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,6,7,9,3] [] [] t48634 = true := by
  dsimp only [t48634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84613_ok,t84614_ok,t84615_ok,t84616_ok]
  decide +kernel
def t48633 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48633_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,9,6,7,0,3] [] [] t48633 = true := by
  decide +kernel
def t48632 : CertTree := (.branch false t84609 [(2,t84610),(6,t84611),(9,t84612)])
theorem t48632_ok : checkTreeNode 12 85 10 [1,4,0,2,9,8,0,6,7,0,3] [] [] t48632 = true := by
  dsimp only [t48632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84609_ok,t84610_ok,t84611_ok,t84612_ok]
  decide +kernel
def t48631 : CertTree := (.conflictDup 1 3 7 9)
theorem t48631_ok : checkTreeNode 12 85 10 [1,4,9,2,0,8,0,6,7,0,3] [] [] t48631 = true := by
  decide +kernel
def t48630 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48630_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,0,6,7,0,3] [9] [] t48630 = true := by
  decide +kernel
def t48629 : CertTree := (.advance 3 5 t84608)
theorem t48629_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,0,6,7,9,3] [] [] t48629 = true := by
  dsimp only [t48629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84608_ok]
  decide +kernel
def t48628 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t48628_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,9,6,7,0,3] [] [] t48628 = true := by
  decide +kernel
def t48627 : CertTree := (.dual 9998 [(833,p 0xb96a48b520b92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t48627_ok : checkTreeNode 12 85 10 [1,4,0,2,8,9,0,6,7,0,3] [] [] t48627 = true := by
  decide +kernel
def t48626 : CertTree := (.conflictDup 1 3 7 9)
theorem t48626_ok : checkTreeNode 12 85 10 [1,4,9,2,8,0,0,6,7,0,3] [] [] t48626 = true := by
  decide +kernel
def t48625 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t48625_ok : checkTreeNode 12 85 10 [1,4,0,2,8,0,0,6,7,0,3] [9] [] t48625 = true := by
  decide +kernel
def t48624 : CertTree := (.dual 9999 [(435,p 0x9a239482c518828c2),(435,p 0x99e39482c418820c2),(434,p 0x89e31482c418820c2)] [])
theorem t48624_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,7,6,9,8,3] [] [] t48624 = true := by
  decide +kernel
def t48623 : CertTree := (.branch false t84604 [(2,t84605),(4,t84606),(8,t84607)])
theorem t48623_ok : checkTreeNode 12 85 10 [1,4,0,2,0,9,7,6,0,8,3] [] [] t48623 = true := by
  dsimp only [t48623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84604_ok,t84605_ok,t84606_ok,t84607_ok]
  decide +kernel
def t48622 : CertTree := (.conflictDup 3 5 9 11)
theorem t48622_ok : checkTreeNode 12 85 10 [1,4,0,2,9,0,7,6,0,8,3] [] [] t48622 = true := by
  decide +kernel
def t48621 : CertTree := (.conflictDup 2 4 9 11)
theorem t48621_ok : checkTreeNode 12 85 10 [1,4,9,2,0,0,7,6,0,8,3] [] [] t48621 = true := by
  decide +kernel
def t48620 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48620_ok : checkTreeNode 12 85 10 [1,4,0,2,0,0,7,6,0,8,3] [9] [] t48620 = true := by
  decide +kernel
def t48619 : CertTree := (.branch false t84600 [(2,t84601),(4,t84602),(8,t84603)])
theorem t48619_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,7,6,0,9,3] [] [] t48619 = true := by
  dsimp only [t48619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84600_ok,t84601_ok,t84602_ok,t84603_ok]
  decide +kernel
def t48618 : CertTree := (.conflictDup 5 7 7 9)
theorem t48618_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,7,6,9,0,3] [] [] t48618 = true := by
  decide +kernel
def t48617 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t48617_ok : checkTreeNode 12 85 10 [1,4,0,2,9,8,7,6,0,0,3] [] [] t48617 = true := by
  decide +kernel
def t48616 : CertTree := (.conflictDup 1 3 6 8)
theorem t48616_ok : checkTreeNode 12 85 10 [1,4,9,2,0,8,7,6,0,0,3] [] [] t48616 = true := by
  decide +kernel
def t48615 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48615_ok : checkTreeNode 12 85 10 [1,4,0,2,0,8,7,6,0,0,3] [9] [] t48615 = true := by
  decide +kernel
def t48614 : CertTree := (.branch false t84596 [(2,t84597),(4,t84598),(6,t84599)])
theorem t48614_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,6,9,8,3] [] [] t48614 = true := by
  dsimp only [t48614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84596_ok,t84597_ok,t84598_ok,t84599_ok]
  decide +kernel
def t48613 : CertTree := (.branch false t84592 [(2,t84593),(4,t84594),(8,t84595)])
theorem t48613_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,9,6,0,8,3] [] [] t48613 = true := by
  dsimp only [t48613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84592_ok,t84593_ok,t84594_ok,t84595_ok]
  decide +kernel
def t48612 : CertTree := (.conflictDup 3 5 9 11)
theorem t48612_ok : checkTreeNode 12 85 10 [1,4,0,2,9,7,0,6,0,8,3] [] [] t48612 = true := by
  decide +kernel
def t48611 : CertTree := (.conflictDup 2 4 9 11)
theorem t48611_ok : checkTreeNode 12 85 10 [1,4,9,2,0,7,0,6,0,8,3] [] [] t48611 = true := by
  decide +kernel
def t48610 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t48610_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,6,0,8,3] [9] [] t48610 = true := by
  decide +kernel
def t48609 : CertTree := (.branch false t84588 [(2,t84589),(4,t84590),(6,t84591)])
theorem t48609_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,6,8,9,3] [] [] t48609 = true := by
  dsimp only [t48609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84588_ok,t84589_ok,t84590_ok,t84591_ok]
  decide +kernel
def t48608 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t48608_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,9,6,8,0,3] [] [] t48608 = true := by
  decide +kernel
def t48607 : CertTree := (.branch false t84584 [(2,t84585),(6,t84586),(9,t84587)])
theorem t48607_ok : checkTreeNode 12 85 10 [1,4,0,2,9,7,0,6,8,0,3] [] [] t48607 = true := by
  dsimp only [t48607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84584_ok,t84585_ok,t84586_ok,t84587_ok]
  decide +kernel
def t48606 : CertTree := (.conflictDup 0 3 7 9)
theorem t48606_ok : checkTreeNode 12 85 10 [1,4,9,2,0,7,0,6,8,0,3] [] [] t48606 = true := by
  decide +kernel
def t48605 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48605_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,0,6,8,0,3] [9] [] t48605 = true := by
  decide +kernel
def t48604 : CertTree := (.branch false t84580 [(2,t84581),(4,t84582),(8,t84583)])
theorem t48604_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,8,6,0,9,3] [] [] t48604 = true := by
  dsimp only [t48604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84580_ok,t84581_ok,t84582_ok,t84583_ok]
  decide +kernel
def t48603 : CertTree := (.conflictDup 5 7 7 9)
theorem t48603_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,8,6,9,0,3] [] [] t48603 = true := by
  decide +kernel
def t48602 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t48602_ok : checkTreeNode 12 85 10 [1,4,0,2,9,7,8,6,0,0,3] [] [] t48602 = true := by
  decide +kernel
def t48601 : CertTree := (.conflictDup 0 3 6 8)
theorem t48601_ok : checkTreeNode 12 85 10 [1,4,9,2,0,7,8,6,0,0,3] [] [] t48601 = true := by
  decide +kernel
def t48600 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t48600_ok : checkTreeNode 12 85 10 [1,4,0,2,0,7,8,6,0,0,3] [9] [] t48600 = true := by
  decide +kernel
def t24989 : CertTree := (.branch false t48650 [(2,t48651),(4,t48652),(5,t48653),(6,t48654)])
theorem t24989_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,6,8,7,3] [] [] t24989 = true := by
  dsimp only [t24989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48650_ok,t48651_ok,t48652_ok,t48653_ok,t48654_ok]
  decide +kernel
def t24988 : CertTree := (.branch false t48645 [(2,t48646),(4,t48647),(5,t48648),(8,t48649)])
theorem t24988_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,8,6,0,7,3] [] [] t24988 = true := by
  dsimp only [t24988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48645_ok,t48646_ok,t48647_ok,t48648_ok,t48649_ok]
  decide +kernel
def t24987 : CertTree := (.branch false t48640 [(2,t48641),(4,t48642),(6,t48643),(8,t48644)])
theorem t24987_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,0,6,0,7,3] [] [] t24987 = true := by
  dsimp only [t24987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48640_ok,t48641_ok,t48642_ok,t48643_ok,t48644_ok]
  decide +kernel
def t24986 : CertTree := (.conflictDup 3 5 9 11)
theorem t24986_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,0,6,0,7,3] [] [] t24986 = true := by
  decide +kernel
def t24985 : CertTree := (.conflictDup 2 4 9 11)
theorem t24985_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,0,6,0,7,3] [] [] t24985 = true := by
  decide +kernel
def t24984 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t24984_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,6,0,7,3] [8] [] t24984 = true := by
  decide +kernel
def t24983 : CertTree := (.branch false t48635 [(2,t48636),(4,t48637),(5,t48638),(6,t48639)])
theorem t24983_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,6,7,8,3] [] [] t24983 = true := by
  dsimp only [t24983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48635_ok,t48636_ok,t48637_ok,t48638_ok,t48639_ok]
  decide +kernel
def t24982 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24982_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,8,6,7,0,3] [] [] t24982 = true := by
  decide +kernel
def t24981 : CertTree := (.branch false t48630 [(2,t48631),(4,t48632),(6,t48633),(9,t48634)])
theorem t24981_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,0,6,7,0,3] [] [] t24981 = true := by
  dsimp only [t24981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48630_ok,t48631_ok,t48632_ok,t48633_ok,t48634_ok]
  decide +kernel
def t24980 : CertTree := (.branch false t48625 [(2,t48626),(5,t48627),(6,t48628),(9,t48629)])
theorem t24980_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,0,6,7,0,3] [] [] t24980 = true := by
  dsimp only [t24980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48625_ok,t48626_ok,t48627_ok,t48628_ok,t48629_ok]
  decide +kernel
def t24979 : CertTree := (.conflictDup 0 3 7 9)
theorem t24979_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,0,6,7,0,3] [] [] t24979 = true := by
  decide +kernel
def t24978 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t24978_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,0,6,7,0,3] [8] [] t24978 = true := by
  decide +kernel
def t24977 : CertTree := (.branch false t48620 [(2,t48621),(4,t48622),(5,t48623),(8,t48624)])
theorem t24977_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,6,0,8,3] [] [] t24977 = true := by
  dsimp only [t24977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48620_ok,t48621_ok,t48622_ok,t48623_ok,t48624_ok]
  decide +kernel
def t24976 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24976_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,6,8,0,3] [] [] t24976 = true := by
  decide +kernel
def t24975 : CertTree := (.branch false t48615 [(2,t48616),(4,t48617),(8,t48618),(9,t48619)])
theorem t24975_ok : checkTreeNode 12 85 9 [1,4,0,2,0,8,7,6,0,0,3] [] [] t24975 = true := by
  dsimp only [t24975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48615_ok,t48616_ok,t48617_ok,t48618_ok,t48619_ok]
  decide +kernel
def t24974 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t24974_ok : checkTreeNode 12 85 9 [1,4,0,2,8,0,7,6,0,0,3] [] [] t24974 = true := by
  decide +kernel
def t24973 : CertTree := (.conflictDup 0 3 6 8)
theorem t24973_ok : checkTreeNode 12 85 9 [1,4,8,2,0,0,7,6,0,0,3] [] [] t24973 = true := by
  decide +kernel
def t24972 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t24972_ok : checkTreeNode 12 85 9 [1,4,0,2,0,0,7,6,0,0,3] [8] [] t24972 = true := by
  decide +kernel
def t24971 : CertTree := (.branch false t48610 [(2,t48611),(4,t48612),(6,t48613),(8,t48614)])
theorem t24971_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,6,0,8,3] [] [] t24971 = true := by
  dsimp only [t24971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48610_ok,t48611_ok,t48612_ok,t48613_ok,t48614_ok]
  decide +kernel
def t24970 : CertTree := (.branch false t48605 [(2,t48606),(4,t48607),(6,t48608),(9,t48609)])
theorem t24970_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,6,8,0,3] [] [] t24970 = true := by
  dsimp only [t24970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48605_ok,t48606_ok,t48607_ok,t48608_ok,t48609_ok]
  decide +kernel
def t24969 : CertTree := (.branch false t48600 [(2,t48601),(4,t48602),(8,t48603),(9,t48604)])
theorem t24969_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,8,6,0,0,3] [] [] t24969 = true := by
  dsimp only [t24969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48600_ok,t48601_ok,t48602_ok,t48603_ok,t48604_ok]
  decide +kernel
def t24968 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t24968_ok : checkTreeNode 12 85 9 [1,4,0,2,8,7,0,6,0,0,3] [] [] t24968 = true := by
  decide +kernel
def t24967 : CertTree := (.dual 16 [(2,p 0x5d72d282641cc3c62902946),(1,p 0x2e992941120e61a2948),(1,p 0xa528294a)] [])
theorem t24967_ok : checkTreeNode 12 85 9 [1,4,8,2,0,7,0,6,0,0,3] [] [] t24967 = true := by
  decide +kernel
def t24966 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t24966_ok : checkTreeNode 12 85 9 [1,4,0,2,0,7,0,6,0,0,3] [8] [] t24966 = true := by
  decide +kernel
def t24965 : CertTree := (.dual 9 [(1,p 0xb96941344731439882c518828c2),(2,p 0x25291e318c)] [])
theorem t24965_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,0,6,0,8,3] [] [] t24965 = true := by
  decide +kernel
def t24964 : CertTree := (.dual 10003 [(526,p 0x172d4916a4174c8314418834518828c2),(527,p 0x172d4916a41344731439882c518828c2),(526,p 0xa528318c),(2105,p 0x5294)] [])
theorem t24964_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,0,6,8,0,3] [] [] t24964 = true := by
  decide +kernel
def t24963 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t24963_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,8,6,0,0,3] [] [] t24963 = true := by
  decide +kernel
def t24962 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t24962_ok : checkTreeNode 12 85 9 [1,4,0,2,7,8,0,6,0,0,3] [] [] t24962 = true := by
  decide +kernel
def t24961 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t24961_ok : checkTreeNode 12 85 9 [1,4,8,2,7,0,0,6,0,0,3] [] [] t24961 = true := by
  decide +kernel
def t24960 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t24960_ok : checkTreeNode 12 85 9 [1,4,0,2,7,0,0,6,0,0,3] [8] [] t24960 = true := by
  decide +kernel
def t12146 : CertTree := (.branch false t24984 [(2,t24985),(4,t24986),(5,t24987),(6,t24988),(8,t24989)])
theorem t12146_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,6,0,7,3] [] [] t12146 = true := by
  dsimp only [t12146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24984_ok,t24985_ok,t24986_ok,t24987_ok,t24988_ok,t24989_ok]
  decide +kernel
def t12145 : CertTree := (.branch false t24978 [(2,t24979),(4,t24980),(5,t24981),(6,t24982),(9,t24983)])
theorem t12145_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,6,7,0,3] [] [] t12145 = true := by
  dsimp only [t12145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24978_ok,t24979_ok,t24980_ok,t24981_ok,t24982_ok,t24983_ok]
  decide +kernel
def t12144 : CertTree := (.branch false t24972 [(2,t24973),(4,t24974),(5,t24975),(8,t24976),(9,t24977)])
theorem t12144_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,7,6,0,0,3] [] [] t12144 = true := by
  dsimp only [t12144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24972_ok,t24973_ok,t24974_ok,t24975_ok,t24976_ok,t24977_ok]
  decide +kernel
def t12143 : CertTree := (.branch false t24966 [(2,t24967),(4,t24968),(6,t24969),(8,t24970),(9,t24971)])
theorem t12143_ok : checkTreeNode 12 85 8 [1,4,0,2,0,7,0,6,0,0,3] [] [] t12143 = true := by
  dsimp only [t12143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24966_ok,t24967_ok,t24968_ok,t24969_ok,t24970_ok,t24971_ok]
  decide +kernel
def t12142 : CertTree := (.branch false t24960 [(2,t24961),(5,t24962),(6,t24963),(8,t24964),(9,t24965)])
theorem t12142_ok : checkTreeNode 12 85 8 [1,4,0,2,7,0,0,6,0,0,3] [] [] t12142 = true := by
  dsimp only [t12142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24960_ok,t24961_ok,t24962_ok,t24963_ok,t24964_ok,t24965_ok]
  decide +kernel
def t12141 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t12141_ok : checkTreeNode 12 85 8 [1,4,7,2,0,0,0,6,0,0,3] [] [] t12141 = true := by
  decide +kernel
def t12140 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t12140_ok : checkTreeNode 12 85 8 [1,4,0,2,0,0,0,6,0,0,3] [7] [] t12140 = true := by
  decide +kernel
def t5106 : CertTree := (.branch false t12140 [(2,t12141),(4,t12142),(5,t12143),(6,t12144),(8,t12145),(9,t12146)])
theorem t5106_ok : checkTreeNode 12 85 7 [1,4,0,2,0,0,0,6,0,0,3] [] [] t5106 = true := by
  dsimp only [t5106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12140_ok,t12141_ok,t12142_ok,t12143_ok,t12144_ok,t12145_ok,t12146_ok]
  decide +kernel
end Pure12L85
