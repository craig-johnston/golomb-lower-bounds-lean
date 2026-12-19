import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211190 : CertTree := (.conflictDup 1 5 6 10)
theorem t211190_ok : checkTreeNode 12 85 19 [1,4,18,6,9,7,12,14,3,8,2] [] [] t211190 = true := by
  decide +kernel
def t211189 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211189_ok : checkTreeNode 12 85 19 [1,4,0,6,9,7,12,14,3,8,2] [18] [] t211189 = true := by
  decide +kernel
def t211068 : CertTree := (.branch false t211189 [(2,t211190)])
theorem t211068_ok : checkTreeNode 12 85 18 [1,4,0,6,9,7,12,14,3,8,2] [] [] t211068 = true := by
  dsimp only [t211068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211189_ok,t211190_ok]
  decide +kernel
def t211067 : CertTree := (.conflictDup 2 5 7 11)
theorem t211067_ok : checkTreeNode 12 85 18 [1,4,17,6,7,8,10,16,3,9,2] [] [] t211067 = true := by
  decide +kernel
def t211066 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211066_ok : checkTreeNode 12 85 18 [1,4,0,6,7,8,10,16,3,9,2] [17] [] t211066 = true := by
  decide +kernel
def t210712 : CertTree := (.advance 7 9 t211068)
theorem t210712_ok : checkTreeNode 12 85 17 [1,4,0,6,9,7,12,14,3,8,2] [] [] t210712 = true := by
  dsimp only [t210712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211068_ok]
  decide +kernel
def t210711 : CertTree := (.branch false t211066 [(2,t211067)])
theorem t210711_ok : checkTreeNode 12 85 17 [1,4,0,6,7,8,10,16,3,9,2] [] [] t210711 = true := by
  dsimp only [t210711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211066_ok,t211067_ok]
  decide +kernel
def t210710 : CertTree := (.conflictDup 0 3 3 6)
theorem t210710_ok : checkTreeNode 12 85 17 [1,4,16,6,7,8,10,0,3,9,2] [] [] t210710 = true := by
  decide +kernel
def t210709 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210709_ok : checkTreeNode 12 85 17 [1,4,0,6,7,8,10,0,3,9,2] [16] [] t210709 = true := by
  decide +kernel
def t209696 : CertTree := (.conflictDup 1 4 7 11)
theorem t209696_ok : checkTreeNode 12 85 16 [1,4,15,6,14,8,11,13,3,7,2] [] [] t209696 = true := by
  decide +kernel
def t209695 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209695_ok : checkTreeNode 12 85 16 [1,4,0,6,14,8,11,13,3,7,2] [15] [] t209695 = true := by
  decide +kernel
def t209694 : CertTree := (.advance 4 6 t210712)
theorem t209694_ok : checkTreeNode 12 85 16 [1,4,0,6,9,7,12,14,3,8,2] [] [] t209694 = true := by
  dsimp only [t209694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210712_ok]
  decide +kernel
def t209693 : CertTree := (.conflictDup 5 7 7 9)
theorem t209693_ok : checkTreeNode 12 85 16 [1,4,0,6,7,10,8,15,3,9,2] [] [] t209693 = true := by
  decide +kernel
def t209692 : CertTree := (.conflictDup 1 4 4 7)
theorem t209692_ok : checkTreeNode 12 85 16 [1,4,15,6,7,10,8,0,3,9,2] [] [] t209692 = true := by
  decide +kernel
def t209691 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209691_ok : checkTreeNode 12 85 16 [1,4,0,6,7,10,8,0,3,9,2] [15] [] t209691 = true := by
  decide +kernel
def t209690 : CertTree := (.branch false t210709 [(2,t210710),(7,t210711)])
theorem t209690_ok : checkTreeNode 12 85 16 [1,4,0,6,7,8,10,0,3,9,2] [] [] t209690 = true := by
  dsimp only [t209690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210709_ok,t210710_ok,t210711_ok]
  decide +kernel
def t206149 : CertTree := (.conflictDup 4 6 7 10)
theorem t206149_ok : checkTreeNode 12 85 15 [1,4,0,6,11,13,8,14,3,7,2] [] [] t206149 = true := by
  decide +kernel
def t206148 : CertTree := (.conflictDup 1 4 4 6)
theorem t206148_ok : checkTreeNode 12 85 15 [1,4,14,6,11,13,8,0,3,7,2] [] [] t206148 = true := by
  decide +kernel
def t206147 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206147_ok : checkTreeNode 12 85 15 [1,4,0,6,11,13,8,0,3,7,2] [14] [] t206147 = true := by
  decide +kernel
def t206146 : CertTree := (.branch false t209695 [(2,t209696)])
theorem t206146_ok : checkTreeNode 12 85 15 [1,4,0,6,14,8,11,13,3,7,2] [] [] t206146 = true := by
  dsimp only [t206146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209695_ok,t209696_ok]
  decide +kernel
def t206145 : CertTree := (.conflictDup 0 4 7 11)
theorem t206145_ok : checkTreeNode 12 85 15 [1,4,14,6,0,8,11,13,3,7,2] [] [] t206145 = true := by
  decide +kernel
def t206144 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206144_ok : checkTreeNode 12 85 15 [1,4,0,6,0,8,11,13,3,7,2] [14] [] t206144 = true := by
  decide +kernel
def t206143 : CertTree := (.conflictDup 3 5 7 9)
theorem t206143_ok : checkTreeNode 12 85 15 [1,4,0,6,11,8,13,14,3,7,2] [] [] t206143 = true := by
  decide +kernel
def t206142 : CertTree := (.conflictDup 0 3 4 6)
theorem t206142_ok : checkTreeNode 12 85 15 [1,4,14,6,11,8,13,0,3,7,2] [] [] t206142 = true := by
  decide +kernel
def t206141 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206141_ok : checkTreeNode 12 85 15 [1,4,0,6,11,8,13,0,3,7,2] [14] [] t206141 = true := by
  decide +kernel
def t206140 : CertTree := (.conflictDup 3 6 7 11)
theorem t206140_ok : checkTreeNode 12 85 15 [1,4,0,6,12,9,7,14,3,8,2] [] [] t206140 = true := by
  decide +kernel
def t206139 : CertTree := (.conflictDup 1 3 3 5)
theorem t206139_ok : checkTreeNode 12 85 15 [1,4,14,6,12,9,7,0,3,8,2] [] [] t206139 = true := by
  decide +kernel
def t206138 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206138_ok : checkTreeNode 12 85 15 [1,4,0,6,12,9,7,0,3,8,2] [14] [] t206138 = true := by
  decide +kernel
def t206137 : CertTree := (.conflictDup 3 6 7 11)
theorem t206137_ok : checkTreeNode 12 85 15 [1,4,0,6,9,12,7,14,3,8,2] [] [] t206137 = true := by
  decide +kernel
def t206136 : CertTree := (.conflictDup 0 3 5 7)
theorem t206136_ok : checkTreeNode 12 85 15 [1,4,14,6,9,12,7,0,3,8,2] [] [] t206136 = true := by
  decide +kernel
def t206135 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206135_ok : checkTreeNode 12 85 15 [1,4,0,6,9,12,7,0,3,8,2] [14] [] t206135 = true := by
  decide +kernel
def t206134 : CertTree := (.conflictDup 4 6 6 8)
theorem t206134_ok : checkTreeNode 12 85 15 [1,4,0,6,14,7,9,12,3,8,2] [] [] t206134 = true := by
  decide +kernel
def t206133 : CertTree := (.conflictDup 0 4 7 11)
theorem t206133_ok : checkTreeNode 12 85 15 [1,4,14,6,0,7,9,12,3,8,2] [] [] t206133 = true := by
  decide +kernel
def t206132 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206132_ok : checkTreeNode 12 85 15 [1,4,0,6,0,7,9,12,3,8,2] [14] [] t206132 = true := by
  decide +kernel
def t206131 : CertTree := (.conflictDup 3 6 7 10)
theorem t206131_ok : checkTreeNode 12 85 15 [1,4,0,6,12,7,9,14,3,8,2] [] [] t206131 = true := by
  decide +kernel
def t206130 : CertTree := (.conflictDup 0 3 4 6)
theorem t206130_ok : checkTreeNode 12 85 15 [1,4,14,6,12,7,9,0,3,8,2] [] [] t206130 = true := by
  decide +kernel
def t206129 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206129_ok : checkTreeNode 12 85 15 [1,4,0,6,12,7,9,0,3,8,2] [14] [] t206129 = true := by
  decide +kernel
def t206128 : CertTree := (.advance 3 5 t209694)
theorem t206128_ok : checkTreeNode 12 85 15 [1,4,0,6,9,7,12,14,3,8,2] [] [] t206128 = true := by
  dsimp only [t206128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209694_ok]
  decide +kernel
def t206127 : CertTree := (.conflictDup 0 3 5 7)
theorem t206127_ok : checkTreeNode 12 85 15 [1,4,14,6,9,7,12,0,3,8,2] [] [] t206127 = true := by
  decide +kernel
def t206126 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206126_ok : checkTreeNode 12 85 15 [1,4,0,6,9,7,12,0,3,8,2] [14] [] t206126 = true := by
  decide +kernel
def t206125 : CertTree := (.branch false t209691 [(2,t209692),(7,t209693)])
theorem t206125_ok : checkTreeNode 12 85 15 [1,4,0,6,7,10,8,0,3,9,2] [] [] t206125 = true := by
  dsimp only [t206125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209691_ok,t209692_ok,t209693_ok]
  decide +kernel
def t206124 : CertTree := (.advance 4 6 t209690)
theorem t206124_ok : checkTreeNode 12 85 15 [1,4,0,6,7,8,10,0,3,9,2] [] [] t206124 = true := by
  dsimp only [t206124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209690_ok]
  decide +kernel
def t196710 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t196710_ok : checkTreeNode 12 85 14 [1,4,0,6,0,11,8,13,3,7,2] [] [] t196710 = true := by
  decide +kernel
def t196709 : CertTree := (.conflictDup 3 5 5 7)
theorem t196709_ok : checkTreeNode 12 85 14 [1,4,0,6,13,11,8,0,3,7,2] [] [] t196709 = true := by
  decide +kernel
def t196708 : CertTree := (.conflictDup 2 4 5 7)
theorem t196708_ok : checkTreeNode 12 85 14 [1,4,13,6,0,11,8,0,3,7,2] [] [] t196708 = true := by
  decide +kernel
def t196707 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196707_ok : checkTreeNode 12 85 14 [1,4,0,6,0,11,8,0,3,7,2] [13] [] t196707 = true := by
  decide +kernel
def t196706 : CertTree := (.dual 6 [(1,p 0x1e318a24418820c2)] [])
theorem t196706_ok : checkTreeNode 12 85 14 [1,4,0,6,11,0,8,13,3,7,2] [] [] t196706 = true := by
  decide +kernel
def t196705 : CertTree := (.branch false t206147 [(2,t206148),(7,t206149)])
theorem t196705_ok : checkTreeNode 12 85 14 [1,4,0,6,11,13,8,0,3,7,2] [] [] t196705 = true := by
  dsimp only [t196705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206147_ok,t206148_ok,t206149_ok]
  decide +kernel
def t196704 : CertTree := (.conflictDup 1 3 3 5)
theorem t196704_ok : checkTreeNode 12 85 14 [1,4,13,6,11,0,8,0,3,7,2] [] [] t196704 = true := by
  decide +kernel
def t196703 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t196703_ok : checkTreeNode 12 85 14 [1,4,0,6,11,0,8,0,3,7,2] [13] [] t196703 = true := by
  decide +kernel
def t196702 : CertTree := (.branch false t206144 [(2,t206145),(4,t206146)])
theorem t196702_ok : checkTreeNode 12 85 14 [1,4,0,6,0,8,11,13,3,7,2] [] [] t196702 = true := by
  dsimp only [t196702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206144_ok,t206145_ok,t206146_ok]
  decide +kernel
def t196701 : CertTree := (.conflictDup 3 5 5 7)
theorem t196701_ok : checkTreeNode 12 85 14 [1,4,0,6,13,8,11,0,3,7,2] [] [] t196701 = true := by
  decide +kernel
def t196700 : CertTree := (.conflictDup 2 4 5 7)
theorem t196700_ok : checkTreeNode 12 85 14 [1,4,13,6,0,8,11,0,3,7,2] [] [] t196700 = true := by
  decide +kernel
def t196699 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196699_ok : checkTreeNode 12 85 14 [1,4,0,6,0,8,11,0,3,7,2] [13] [] t196699 = true := by
  decide +kernel
def t196698 : CertTree := (.conflictDup 3 6 7 11)
theorem t196698_ok : checkTreeNode 12 85 14 [1,4,0,6,11,8,0,13,3,7,2] [] [] t196698 = true := by
  decide +kernel
def t196697 : CertTree := (.branch false t206141 [(2,t206142),(7,t206143)])
theorem t196697_ok : checkTreeNode 12 85 14 [1,4,0,6,11,8,13,0,3,7,2] [] [] t196697 = true := by
  dsimp only [t196697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206141_ok,t206142_ok,t206143_ok]
  decide +kernel
def t196696 : CertTree := (.conflictDup 2 4 4 6)
theorem t196696_ok : checkTreeNode 12 85 14 [1,4,13,6,11,8,0,0,3,7,2] [] [] t196696 = true := by
  decide +kernel
def t196695 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t196695_ok : checkTreeNode 12 85 14 [1,4,0,6,11,8,0,0,3,7,2] [13] [] t196695 = true := by
  decide +kernel
def t196694 : CertTree := (.branch false t206138 [(2,t206139),(7,t206140)])
theorem t196694_ok : checkTreeNode 12 85 14 [1,4,0,6,12,9,7,0,3,8,2] [] [] t196694 = true := by
  dsimp only [t196694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206138_ok,t206139_ok,t206140_ok]
  decide +kernel
def t196693 : CertTree := (.branch false t206135 [(2,t206136),(7,t206137)])
theorem t196693_ok : checkTreeNode 12 85 14 [1,4,0,6,9,12,7,0,3,8,2] [] [] t196693 = true := by
  dsimp only [t196693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206135_ok,t206136_ok,t206137_ok]
  decide +kernel
def t196692 : CertTree := (.conflictDup 4 7 7 10)
theorem t196692_ok : checkTreeNode 12 85 14 [1,4,0,6,10,8,7,13,3,9,2] [] [] t196692 = true := by
  decide +kernel
def t196691 : CertTree := (.conflictDup 0 3 4 6)
theorem t196691_ok : checkTreeNode 12 85 14 [1,4,13,6,10,8,7,0,3,9,2] [] [] t196691 = true := by
  decide +kernel
def t196690 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t196690_ok : checkTreeNode 12 85 14 [1,4,0,6,10,8,7,0,3,9,2] [13] [] t196690 = true := by
  decide +kernel
def t196689 : CertTree := (.branch false t206132 [(2,t206133),(4,t206134)])
theorem t196689_ok : checkTreeNode 12 85 14 [1,4,0,6,0,7,9,12,3,8,2] [] [] t196689 = true := by
  dsimp only [t196689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206132_ok,t206133_ok,t206134_ok]
  decide +kernel
def t196688 : CertTree := (.branch false t206129 [(2,t206130),(7,t206131)])
theorem t196688_ok : checkTreeNode 12 85 14 [1,4,0,6,12,7,9,0,3,8,2] [] [] t196688 = true := by
  dsimp only [t196688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206129_ok,t206130_ok,t206131_ok]
  decide +kernel
def t196687 : CertTree := (.branch false t206126 [(2,t206127),(7,t206128)])
theorem t196687_ok : checkTreeNode 12 85 14 [1,4,0,6,9,7,12,0,3,8,2] [] [] t196687 = true := by
  dsimp only [t196687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206126_ok,t206127_ok,t206128_ok]
  decide +kernel
def t196686 : CertTree := (.conflictDup 4 7 7 10)
theorem t196686_ok : checkTreeNode 12 85 14 [1,4,0,6,10,7,8,13,3,9,2] [] [] t196686 = true := by
  decide +kernel
def t196685 : CertTree := (.conflictDup 1 3 4 6)
theorem t196685_ok : checkTreeNode 12 85 14 [1,4,13,6,10,7,8,0,3,9,2] [] [] t196685 = true := by
  decide +kernel
def t196684 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t196684_ok : checkTreeNode 12 85 14 [1,4,0,6,10,7,8,0,3,9,2] [13] [] t196684 = true := by
  decide +kernel
def t196683 : CertTree := (.advance 8 11 t206125)
theorem t196683_ok : checkTreeNode 12 85 14 [1,4,0,6,7,10,8,0,3,9,2] [] [] t196683 = true := by
  dsimp only [t196683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206125_ok]
  decide +kernel
def t196682 : CertTree := (.advance 8 11 t206124)
theorem t196682_ok : checkTreeNode 12 85 14 [1,4,0,6,7,8,10,0,3,9,2] [] [] t196682 = true := by
  dsimp only [t196682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206124_ok]
  decide +kernel
def t176639 : CertTree := (.branch false t196707 [(2,t196708),(4,t196709),(7,t196710)])
theorem t176639_ok : checkTreeNode 12 85 13 [1,4,0,6,0,11,8,0,3,7,2] [] [] t176639 = true := by
  dsimp only [t176639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196707_ok,t196708_ok,t196709_ok,t196710_ok]
  decide +kernel
def t176638 : CertTree := (.branch false t196703 [(2,t196704),(5,t196705),(7,t196706)])
theorem t176638_ok : checkTreeNode 12 85 13 [1,4,0,6,11,0,8,0,3,7,2] [] [] t176638 = true := by
  dsimp only [t176638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196703_ok,t196704_ok,t196705_ok,t196706_ok]
  decide +kernel
def t176637 : CertTree := (.branch false t196699 [(2,t196700),(4,t196701),(7,t196702)])
theorem t176637_ok : checkTreeNode 12 85 13 [1,4,0,6,0,8,11,0,3,7,2] [] [] t176637 = true := by
  dsimp only [t176637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196699_ok,t196700_ok,t196701_ok,t196702_ok]
  decide +kernel
def t176636 : CertTree := (.branch false t196695 [(2,t196696),(6,t196697),(7,t196698)])
theorem t176636_ok : checkTreeNode 12 85 13 [1,4,0,6,11,8,0,0,3,7,2] [] [] t176636 = true := by
  dsimp only [t176636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196695_ok,t196696_ok,t196697_ok,t196698_ok]
  decide +kernel
def t176635 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t176635_ok : checkTreeNode 12 85 13 [1,4,0,6,0,9,7,12,3,8,2] [] [] t176635 = true := by
  decide +kernel
def t176634 : CertTree := (.advance 8 11 t196694)
theorem t176634_ok : checkTreeNode 12 85 13 [1,4,0,6,12,9,7,0,3,8,2] [] [] t176634 = true := by
  dsimp only [t176634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196694_ok]
  decide +kernel
def t176633 : CertTree := (.conflictDup 1 3 5 7)
theorem t176633_ok : checkTreeNode 12 85 13 [1,4,12,6,0,9,7,0,3,8,2] [] [] t176633 = true := by
  decide +kernel
def t176632 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t176632_ok : checkTreeNode 12 85 13 [1,4,0,6,0,9,7,0,3,8,2] [12] [] t176632 = true := by
  decide +kernel
def t176631 : CertTree := (.conflictDup 3 5 7 9)
theorem t176631_ok : checkTreeNode 12 85 13 [1,4,0,6,9,0,7,12,3,8,2] [] [] t176631 = true := by
  decide +kernel
def t176630 : CertTree := (.advance 8 11 t196693)
theorem t176630_ok : checkTreeNode 12 85 13 [1,4,0,6,9,12,7,0,3,8,2] [] [] t176630 = true := by
  dsimp only [t176630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196693_ok]
  decide +kernel
def t176629 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t176629_ok : checkTreeNode 12 85 13 [1,4,12,6,9,0,7,0,3,8,2] [] [] t176629 = true := by
  decide +kernel
def t176628 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t176628_ok : checkTreeNode 12 85 13 [1,4,0,6,9,0,7,0,3,8,2] [12] [] t176628 = true := by
  decide +kernel
def t176627 : CertTree := (.branch false t196690 [(2,t196691),(7,t196692)])
theorem t176627_ok : checkTreeNode 12 85 13 [1,4,0,6,10,8,7,0,3,9,2] [] [] t176627 = true := by
  dsimp only [t176627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196690_ok,t196691_ok,t196692_ok]
  decide +kernel
def t176626 : CertTree := (.advance 8 11 t196689)
theorem t176626_ok : checkTreeNode 12 85 13 [1,4,0,6,0,7,9,12,3,8,2] [] [] t176626 = true := by
  dsimp only [t176626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196689_ok]
  decide +kernel
def t176625 : CertTree := (.advance 8 11 t196688)
theorem t176625_ok : checkTreeNode 12 85 13 [1,4,0,6,12,7,9,0,3,8,2] [] [] t176625 = true := by
  dsimp only [t176625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196688_ok]
  decide +kernel
def t176624 : CertTree := (.conflictDup 1 3 5 7)
theorem t176624_ok : checkTreeNode 12 85 13 [1,4,12,6,0,7,9,0,3,8,2] [] [] t176624 = true := by
  decide +kernel
def t176623 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t176623_ok : checkTreeNode 12 85 13 [1,4,0,6,0,7,9,0,3,8,2] [12] [] t176623 = true := by
  decide +kernel
def t176622 : CertTree := (.conflictDup 3 5 7 9)
theorem t176622_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,0,12,3,8,2] [] [] t176622 = true := by
  decide +kernel
def t176621 : CertTree := (.advance 8 11 t196687)
theorem t176621_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,12,0,3,8,2] [] [] t176621 = true := by
  dsimp only [t176621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196687_ok]
  decide +kernel
def t176620 : CertTree := (.conflictDup 1 3 4 6)
theorem t176620_ok : checkTreeNode 12 85 13 [1,4,12,6,9,7,0,0,3,8,2] [] [] t176620 = true := by
  decide +kernel
def t176619 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t176619_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,0,0,3,8,2] [12] [] t176619 = true := by
  decide +kernel
def t176618 : CertTree := (.branch false t196684 [(2,t196685),(7,t196686)])
theorem t176618_ok : checkTreeNode 12 85 13 [1,4,0,6,10,7,8,0,3,9,2] [] [] t176618 = true := by
  dsimp only [t176618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196684_ok,t196685_ok,t196686_ok]
  decide +kernel
def t176617 : CertTree := (.advance 3 5 t196683)
theorem t176617_ok : checkTreeNode 12 85 13 [1,4,0,6,7,10,8,0,3,9,2] [] [] t176617 = true := by
  dsimp only [t176617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196683_ok]
  decide +kernel
def t176616 : CertTree := (.advance 3 5 t196682)
theorem t176616_ok : checkTreeNode 12 85 13 [1,4,0,6,7,8,10,0,3,9,2] [] [] t176616 = true := by
  dsimp only [t176616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196682_ok]
  decide +kernel
def t143401 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t143401_ok : checkTreeNode 12 85 12 [1,4,0,6,0,0,8,11,3,7,2] [] [] t143401 = true := by
  decide +kernel
def t143400 : CertTree := (.advance 8 11 t176639)
theorem t143400_ok : checkTreeNode 12 85 12 [1,4,0,6,0,11,8,0,3,7,2] [] [] t143400 = true := by
  dsimp only [t143400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176639_ok]
  decide +kernel
def t143399 : CertTree := (.advance 8 11 t176638)
theorem t143399_ok : checkTreeNode 12 85 12 [1,4,0,6,11,0,8,0,3,7,2] [] [] t143399 = true := by
  dsimp only [t143399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176638_ok]
  decide +kernel
def t143398 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t143398_ok : checkTreeNode 12 85 12 [1,4,11,6,0,0,8,0,3,7,2] [] [] t143398 = true := by
  decide +kernel
def t143397 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t143397_ok : checkTreeNode 12 85 12 [1,4,0,6,0,0,8,0,3,7,2] [11] [] t143397 = true := by
  decide +kernel
def t143396 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t143396_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,0,11,3,7,2] [] [] t143396 = true := by
  decide +kernel
def t143395 : CertTree := (.advance 8 11 t176637)
theorem t143395_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,11,0,3,7,2] [] [] t143395 = true := by
  dsimp only [t143395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176637_ok]
  decide +kernel
def t143394 : CertTree := (.advance 8 11 t176636)
theorem t143394_ok : checkTreeNode 12 85 12 [1,4,0,6,11,8,0,0,3,7,2] [] [] t143394 = true := by
  dsimp only [t143394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176636_ok]
  decide +kernel
def t143393 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t143393_ok : checkTreeNode 12 85 12 [1,4,11,6,0,8,0,0,3,7,2] [] [] t143393 = true := by
  decide +kernel
def t143392 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t143392_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,0,0,3,7,2] [11] [] t143392 = true := by
  decide +kernel
def t143391 : CertTree := (.conflictDup 3 6 7 11)
theorem t143391_ok : checkTreeNode 12 85 12 [1,4,0,6,9,8,0,7,3,11,2] [] [] t143391 = true := by
  decide +kernel
def t143390 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c5a8c34518828c2)] [])
theorem t143390_ok : checkTreeNode 12 85 12 [1,4,0,6,9,8,11,7,3,0,2] [] [] t143390 = true := by
  decide +kernel
def t143389 : CertTree := (.conflictDup 2 4 4 6)
theorem t143389_ok : checkTreeNode 12 85 12 [1,4,11,6,9,8,0,7,3,0,2] [] [] t143389 = true := by
  decide +kernel
def t143388 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143388_ok : checkTreeNode 12 85 12 [1,4,0,6,9,8,0,7,3,0,2] [11] [] t143388 = true := by
  decide +kernel
def t143387 : CertTree := (.conflictDup 3 5 8 10)
theorem t143387_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,0,7,3,11,2] [] [] t143387 = true := by
  decide +kernel
def t143386 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t143386_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,11,7,3,0,2] [] [] t143386 = true := by
  decide +kernel
def t143385 : CertTree := (.conflictDup 2 4 4 6)
theorem t143385_ok : checkTreeNode 12 85 12 [1,4,11,6,8,9,0,7,3,0,2] [] [] t143385 = true := by
  decide +kernel
def t143384 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143384_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,0,7,3,0,2] [11] [] t143384 = true := by
  decide +kernel
def t143383 : CertTree := (.branch false t176632 [(2,t176633),(4,t176634),(7,t176635)])
theorem t143383_ok : checkTreeNode 12 85 12 [1,4,0,6,0,9,7,0,3,8,2] [] [] t143383 = true := by
  dsimp only [t143383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176632_ok,t176633_ok,t176634_ok,t176635_ok]
  decide +kernel
def t143382 : CertTree := (.branch false t176628 [(2,t176629),(5,t176630),(7,t176631)])
theorem t143382_ok : checkTreeNode 12 85 12 [1,4,0,6,9,0,7,0,3,8,2] [] [] t143382 = true := by
  dsimp only [t143382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176628_ok,t176629_ok,t176630_ok,t176631_ok]
  decide +kernel
def t143381 : CertTree := (.advance 8 10 t176627)
theorem t143381_ok : checkTreeNode 12 85 12 [1,4,0,6,10,8,7,0,3,9,2] [] [] t143381 = true := by
  dsimp only [t143381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176627_ok]
  decide +kernel
def t143380 : CertTree := (.conflictDup 4 7 7 10)
theorem t143380_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,7,11,3,10,2] [] [] t143380 = true := by
  decide +kernel
def t143379 : CertTree := (.conflictDup 1 3 8 11)
theorem t143379_ok : checkTreeNode 12 85 12 [1,4,11,6,8,9,7,0,3,10,2] [] [] t143379 = true := by
  decide +kernel
def t143378 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t143378_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,7,0,3,10,2] [11] [] t143378 = true := by
  decide +kernel
def t143377 : CertTree := (.branch false t176623 [(2,t176624),(4,t176625),(7,t176626)])
theorem t143377_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,9,0,3,8,2] [] [] t143377 = true := by
  dsimp only [t143377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176623_ok,t176624_ok,t176625_ok,t176626_ok]
  decide +kernel
def t143376 : CertTree := (.branch false t176619 [(2,t176620),(6,t176621),(7,t176622)])
theorem t143376_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,0,3,8,2] [] [] t143376 = true := by
  dsimp only [t143376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176619_ok,t176620_ok,t176621_ok,t176622_ok]
  decide +kernel
def t143375 : CertTree := (.advance 8 10 t176618)
theorem t143375_ok : checkTreeNode 12 85 12 [1,4,0,6,10,7,8,0,3,9,2] [] [] t143375 = true := by
  dsimp only [t143375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176618_ok]
  decide +kernel
def t143374 : CertTree := (.advance 8 10 t176617)
theorem t143374_ok : checkTreeNode 12 85 12 [1,4,0,6,7,10,8,0,3,9,2] [] [] t143374 = true := by
  dsimp only [t143374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176617_ok]
  decide +kernel
def t143373 : CertTree := (.advance 8 10 t176616)
theorem t143373_ok : checkTreeNode 12 85 12 [1,4,0,6,7,8,10,0,3,9,2] [] [] t143373 = true := by
  dsimp only [t143373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176616_ok]
  decide +kernel
def t104126 : CertTree := (.branch false t143397 [(2,t143398),(4,t143399),(5,t143400),(7,t143401)])
theorem t104126_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,8,0,3,7,2] [] [] t104126 = true := by
  dsimp only [t104126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143397_ok,t143398_ok,t143399_ok,t143400_ok,t143401_ok]
  decide +kernel
def t104125 : CertTree := (.branch false t143392 [(2,t143393),(4,t143394),(6,t143395),(7,t143396)])
theorem t104125_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,0,0,3,7,2] [] [] t104125 = true := by
  dsimp only [t104125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143392_ok,t143393_ok,t143394_ok,t143395_ok,t143396_ok]
  decide +kernel
def t104124 : CertTree := (.branch false t143388 [(2,t143389),(6,t143390),(9,t143391)])
theorem t104124_ok : checkTreeNode 12 85 11 [1,4,0,6,9,8,0,7,3,0,2] [] [] t104124 = true := by
  dsimp only [t104124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143388_ok,t143389_ok,t143390_ok,t143391_ok]
  decide +kernel
def t104123 : CertTree := (.branch false t143384 [(2,t143385),(6,t143386),(9,t143387)])
theorem t104123_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,0,7,3,0,2] [] [] t104123 = true := by
  dsimp only [t104123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143384_ok,t143385_ok,t143386_ok,t143387_ok]
  decide +kernel
def t104122 : CertTree := (.advance 8 10 t143383)
theorem t104122_ok : checkTreeNode 12 85 11 [1,4,0,6,0,9,7,0,3,8,2] [] [] t104122 = true := by
  dsimp only [t104122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143383_ok]
  decide +kernel
def t104121 : CertTree := (.advance 8 10 t143382)
theorem t104121_ok : checkTreeNode 12 85 11 [1,4,0,6,9,0,7,0,3,8,2] [] [] t104121 = true := by
  dsimp only [t104121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143382_ok]
  decide +kernel
def t104120 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t104120_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,7,10,3,9,2] [] [] t104120 = true := by
  decide +kernel
def t104119 : CertTree := (.advance 9 11 t143381)
theorem t104119_ok : checkTreeNode 12 85 11 [1,4,0,6,10,8,7,0,3,9,2] [] [] t104119 = true := by
  dsimp only [t104119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143381_ok]
  decide +kernel
def t104118 : CertTree := (.conflictDup 1 3 8 11)
theorem t104118_ok : checkTreeNode 12 85 11 [1,4,10,6,0,8,7,0,3,9,2] [] [] t104118 = true := by
  decide +kernel
def t104117 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t104117_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,7,0,3,9,2] [10] [] t104117 = true := by
  decide +kernel
def t104116 : CertTree := (.branch false t143378 [(2,t143379),(7,t143380)])
theorem t104116_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,7,0,3,10,2] [] [] t104116 = true := by
  dsimp only [t104116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143378_ok,t143379_ok,t143380_ok]
  decide +kernel
def t104115 : CertTree := (.conflictDup 4 6 6 8)
theorem t104115_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,7,10,3,0,2] [] [] t104115 = true := by
  decide +kernel
def t104114 : CertTree := (.conflictDup 2 4 5 7)
theorem t104114_ok : checkTreeNode 12 85 11 [1,4,10,6,8,9,7,0,3,0,2] [] [] t104114 = true := by
  decide +kernel
def t104113 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104113_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,7,0,3,0,2] [10] [] t104113 = true := by
  decide +kernel
def t104112 : CertTree := (.advance 8 10 t143377)
theorem t104112_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,9,0,3,8,2] [] [] t104112 = true := by
  dsimp only [t104112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143377_ok]
  decide +kernel
def t104111 : CertTree := (.advance 8 10 t143376)
theorem t104111_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,0,3,8,2] [] [] t104111 = true := by
  dsimp only [t104111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143376_ok]
  decide +kernel
def t104110 : CertTree := (.conflictDup 3 5 8 11)
theorem t104110_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,8,3,10,2] [] [] t104110 = true := by
  decide +kernel
def t104109 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104109_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,10,8,3,0,2] [] [] t104109 = true := by
  decide +kernel
def t104108 : CertTree := (.conflictDup 2 4 4 6)
theorem t104108_ok : checkTreeNode 12 85 11 [1,4,10,6,9,7,0,8,3,0,2] [] [] t104108 = true := by
  decide +kernel
def t104107 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104107_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,8,3,0,2] [10] [] t104107 = true := by
  decide +kernel
def t104106 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t104106_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,8,10,3,9,2] [] [] t104106 = true := by
  decide +kernel
def t104105 : CertTree := (.advance 9 11 t143375)
theorem t104105_ok : checkTreeNode 12 85 11 [1,4,0,6,10,7,8,0,3,9,2] [] [] t104105 = true := by
  dsimp only [t104105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143375_ok]
  decide +kernel
def t104104 : CertTree := (.conflictDup 1 3 8 11)
theorem t104104_ok : checkTreeNode 12 85 11 [1,4,10,6,0,7,8,0,3,9,2] [] [] t104104 = true := by
  decide +kernel
def t104103 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t104103_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,8,0,3,9,2] [10] [] t104103 = true := by
  decide +kernel
def t104102 : CertTree := (.conflictDup 7 9 9 11)
theorem t104102_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,9,3,10,2] [] [] t104102 = true := by
  decide +kernel
def t104101 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104101_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,10,9,3,0,2] [] [] t104101 = true := by
  decide +kernel
def t104100 : CertTree := (.conflictDup 0 3 4 6)
theorem t104100_ok : checkTreeNode 12 85 11 [1,4,10,6,8,7,0,9,3,0,2] [] [] t104100 = true := by
  decide +kernel
def t104099 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104099_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,9,3,0,2] [10] [] t104099 = true := by
  decide +kernel
def t104098 : CertTree := (.conflictDup 4 6 8 11)
theorem t104098_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,9,0,3,10,2] [] [] t104098 = true := by
  decide +kernel
def t104097 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104097_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,9,10,3,0,2] [] [] t104097 = true := by
  decide +kernel
def t104096 : CertTree := (.conflictDup 2 4 5 7)
theorem t104096_ok : checkTreeNode 12 85 11 [1,4,10,6,8,7,9,0,3,0,2] [] [] t104096 = true := by
  decide +kernel
def t104095 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104095_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,9,0,3,0,2] [10] [] t104095 = true := by
  decide +kernel
def t104094 : CertTree := (.conflictDup 3 5 8 10)
theorem t104094_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,0,8,3,10,2] [] [] t104094 = true := by
  decide +kernel
def t104093 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104093_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,10,8,3,0,2] [] [] t104093 = true := by
  decide +kernel
def t104092 : CertTree := (.conflictDup 2 4 4 6)
theorem t104092_ok : checkTreeNode 12 85 11 [1,4,10,6,7,9,0,8,3,0,2] [] [] t104092 = true := by
  decide +kernel
def t104091 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104091_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,0,8,3,0,2] [10] [] t104091 = true := by
  decide +kernel
def t104090 : CertTree := (.conflictDup 3 5 7 9)
theorem t104090_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,8,10,3,9,2] [] [] t104090 = true := by
  decide +kernel
def t104089 : CertTree := (.advance 9 11 t143374)
theorem t104089_ok : checkTreeNode 12 85 11 [1,4,0,6,7,10,8,0,3,9,2] [] [] t104089 = true := by
  dsimp only [t104089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143374_ok]
  decide +kernel
def t104088 : CertTree := (.conflictDup 1 3 8 11)
theorem t104088_ok : checkTreeNode 12 85 11 [1,4,10,6,7,0,8,0,3,9,2] [] [] t104088 = true := by
  decide +kernel
def t104087 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t104087_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,8,0,3,9,2] [10] [] t104087 = true := by
  decide +kernel
def t104086 : CertTree := (.conflictDup 3 5 8 10)
theorem t104086_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,8,0,3,10,2] [] [] t104086 = true := by
  decide +kernel
def t104085 : CertTree := (.conflictDup 3 5 7 9)
theorem t104085_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,8,10,3,0,2] [] [] t104085 = true := by
  decide +kernel
def t104084 : CertTree := (.conflictDup 2 4 4 6)
theorem t104084_ok : checkTreeNode 12 85 11 [1,4,10,6,7,9,8,0,3,0,2] [] [] t104084 = true := by
  decide +kernel
def t104083 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104083_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,8,0,3,0,2] [10] [] t104083 = true := by
  decide +kernel
def t104082 : CertTree := (.conflictDup 3 5 7 9)
theorem t104082_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,10,3,9,2] [] [] t104082 = true := by
  decide +kernel
def t104081 : CertTree := (.advance 9 11 t143373)
theorem t104081_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,10,0,3,9,2] [] [] t104081 = true := by
  dsimp only [t104081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143373_ok]
  decide +kernel
def t104080 : CertTree := (.conflictDup 1 3 8 11)
theorem t104080_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,0,0,3,9,2] [] [] t104080 = true := by
  decide +kernel
def t104079 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t104079_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,0,3,9,2] [10] [] t104079 = true := by
  decide +kernel
def t104078 : CertTree := (.conflictDup 7 9 9 11)
theorem t104078_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,9,3,10,2] [] [] t104078 = true := by
  decide +kernel
def t104077 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t104077_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,10,9,3,0,2] [] [] t104077 = true := by
  decide +kernel
def t104076 : CertTree := (.conflictDup 0 3 4 6)
theorem t104076_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,0,9,3,0,2] [] [] t104076 = true := by
  decide +kernel
def t104075 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104075_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,9,3,0,2] [10] [] t104075 = true := by
  decide +kernel
def t104074 : CertTree := (.conflictDup 4 6 8 11)
theorem t104074_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,9,0,3,10,2] [] [] t104074 = true := by
  decide +kernel
def t104073 : CertTree := (.conflictDup 3 5 7 9)
theorem t104073_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,9,10,3,0,2] [] [] t104073 = true := by
  decide +kernel
def t104072 : CertTree := (.conflictDup 0 3 4 6)
theorem t104072_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,9,0,3,0,2] [] [] t104072 = true := by
  decide +kernel
def t104071 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104071_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,9,0,3,0,2] [10] [] t104071 = true := by
  decide +kernel
def t66224 : CertTree := (.advance 8 10 t104126)
theorem t66224_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,8,0,3,7,2] [] [] t66224 = true := by
  dsimp only [t66224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104126_ok]
  decide +kernel
def t66223 : CertTree := (.advance 8 10 t104125)
theorem t66223_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,0,0,3,7,2] [] [] t66223 = true := by
  dsimp only [t66223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104125_ok]
  decide +kernel
def t66222 : CertTree := (.dual 20 [(3,p 0x1320e61a314824418820c2),(1,p 0x2641cc34629020c6),(4,p 0x294a)] [])
theorem t66222_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,0,7,3,9,2] [] [] t66222 = true := by
  decide +kernel
def t66221 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66221_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,9,7,3,0,2] [] [] t66221 = true := by
  decide +kernel
def t66220 : CertTree := (.advance 7 9 t104124)
theorem t66220_ok : checkTreeNode 12 85 10 [1,4,0,6,9,8,0,7,3,0,2] [] [] t66220 = true := by
  dsimp only [t66220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104124_ok]
  decide +kernel
def t66219 : CertTree := (.dual 9998 [(222,p 0xb96a48b520b9273111ca40c51852882942),(111,p 0x2e5a922d482641cc3c72902946),(889,p 0x2e5a922d482641cc3c62902946),(111,p 0x2e5a9229482639cc3c62902946),(389,p 0xb96a48f1ce6162948),(111,p 0xa52839ce)] [])
theorem t66219_ok : checkTreeNode 12 85 10 [1,4,9,6,0,8,0,7,3,0,2] [] [] t66219 = true := by
  decide +kernel
def t66218 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66218_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,0,7,3,0,2] [9] [] t66218 = true := by
  decide +kernel
def t66217 : CertTree := (.conflictDup 3 5 8 11)
theorem t66217_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,0,7,3,9,2] [] [] t66217 = true := by
  decide +kernel
def t66216 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66216_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,9,7,3,0,2] [] [] t66216 = true := by
  decide +kernel
def t66215 : CertTree := (.advance 7 9 t104123)
theorem t66215_ok : checkTreeNode 12 85 10 [1,4,0,6,8,9,0,7,3,0,2] [] [] t66215 = true := by
  dsimp only [t66215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104123_ok]
  decide +kernel
def t66214 : CertTree := (.conflictDup 0 3 3 5)
theorem t66214_ok : checkTreeNode 12 85 10 [1,4,9,6,8,0,0,7,3,0,2] [] [] t66214 = true := by
  decide +kernel
def t66213 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t66213_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,0,7,3,0,2] [9] [] t66213 = true := by
  decide +kernel
def t66212 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66212_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,7,9,3,8,2] [] [] t66212 = true := by
  decide +kernel
def t66211 : CertTree := (.advance 9 11 t104122)
theorem t66211_ok : checkTreeNode 12 85 10 [1,4,0,6,0,9,7,0,3,8,2] [] [] t66211 = true := by
  dsimp only [t66211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104122_ok]
  decide +kernel
def t66210 : CertTree := (.advance 9 11 t104121)
theorem t66210_ok : checkTreeNode 12 85 10 [1,4,0,6,9,0,7,0,3,8,2] [] [] t66210 = true := by
  dsimp only [t66210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104121_ok]
  decide +kernel
def t66209 : CertTree := (.conflictDup 1 3 8 11)
theorem t66209_ok : checkTreeNode 12 85 10 [1,4,9,6,0,0,7,0,3,8,2] [] [] t66209 = true := by
  decide +kernel
def t66208 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t66208_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,7,0,3,8,2] [9] [] t66208 = true := by
  decide +kernel
def t66207 : CertTree := (.branch false t104117 [(2,t104118),(4,t104119),(7,t104120)])
theorem t66207_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,0,3,9,2] [] [] t66207 = true := by
  dsimp only [t66207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104117_ok,t104118_ok,t104119_ok,t104120_ok]
  decide +kernel
def t66206 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66206_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,9,3,0,2] [] [] t66206 = true := by
  decide +kernel
def t66205 : CertTree := (.conflictDup 3 5 5 7)
theorem t66205_ok : checkTreeNode 12 85 10 [1,4,0,6,9,8,7,0,3,0,2] [] [] t66205 = true := by
  decide +kernel
def t66204 : CertTree := (.conflictDup 2 4 5 7)
theorem t66204_ok : checkTreeNode 12 85 10 [1,4,9,6,0,8,7,0,3,0,2] [] [] t66204 = true := by
  decide +kernel
def t66203 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66203_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,0,3,0,2] [9] [] t66203 = true := by
  decide +kernel
def t66202 : CertTree := (.conflictDup 3 5 8 11)
theorem t66202_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,7,0,3,9,2] [] [] t66202 = true := by
  decide +kernel
def t66201 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66201_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,7,9,3,0,2] [] [] t66201 = true := by
  decide +kernel
def t66200 : CertTree := (.branch false t104113 [(2,t104114),(7,t104115),(9,t104116)])
theorem t66200_ok : checkTreeNode 12 85 10 [1,4,0,6,8,9,7,0,3,0,2] [] [] t66200 = true := by
  dsimp only [t66200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104113_ok,t104114_ok,t104115_ok,t104116_ok]
  decide +kernel
def t66199 : CertTree := (.conflictDup 0 3 3 5)
theorem t66199_ok : checkTreeNode 12 85 10 [1,4,9,6,8,0,7,0,3,0,2] [] [] t66199 = true := by
  decide +kernel
def t66198 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66198_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,7,0,3,0,2] [9] [] t66198 = true := by
  decide +kernel
def t66197 : CertTree := (.dual 10002 [(1429,p 0x111ce61a314824418820c2),(1428,p 0xe738529418c6),(2857,p 0x739c294a),(1429,p 0x39ce)] [])
theorem t66197_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,9,3,8,2] [] [] t66197 = true := by
  decide +kernel
def t66196 : CertTree := (.advance 9 11 t104112)
theorem t66196_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,9,0,3,8,2] [] [] t66196 = true := by
  dsimp only [t66196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104112_ok]
  decide +kernel
def t66195 : CertTree := (.advance 9 11 t104111)
theorem t66195_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,0,0,3,8,2] [] [] t66195 = true := by
  dsimp only [t66195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104111_ok]
  decide +kernel
def t66194 : CertTree := (.conflictDup 1 3 8 11)
theorem t66194_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,0,0,3,8,2] [] [] t66194 = true := by
  decide +kernel
def t66193 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t66193_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,0,3,8,2] [9] [] t66193 = true := by
  decide +kernel
def t66192 : CertTree := (.conflictDup 7 9 9 11)
theorem t66192_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,8,3,9,2] [] [] t66192 = true := by
  decide +kernel
def t66191 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66191_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,9,8,3,0,2] [] [] t66191 = true := by
  decide +kernel
def t66190 : CertTree := (.branch false t104107 [(2,t104108),(6,t104109),(9,t104110)])
theorem t66190_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,0,8,3,0,2] [] [] t66190 = true := by
  dsimp only [t66190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104107_ok,t104108_ok,t104109_ok,t104110_ok]
  decide +kernel
def t66189 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t66189_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,0,8,3,0,2] [] [] t66189 = true := by
  decide +kernel
def t66188 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66188_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,8,3,0,2] [9] [] t66188 = true := by
  decide +kernel
def t66187 : CertTree := (.branch false t104103 [(2,t104104),(4,t104105),(7,t104106)])
theorem t66187_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,0,3,9,2] [] [] t66187 = true := by
  dsimp only [t66187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104103_ok,t104104_ok,t104105_ok,t104106_ok]
  decide +kernel
def t66186 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66186_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,9,3,0,2] [] [] t66186 = true := by
  decide +kernel
def t66185 : CertTree := (.conflictDup 3 5 5 7)
theorem t66185_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,8,0,3,0,2] [] [] t66185 = true := by
  decide +kernel
def t66184 : CertTree := (.conflictDup 2 4 5 7)
theorem t66184_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,8,0,3,0,2] [] [] t66184 = true := by
  decide +kernel
def t66183 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66183_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,0,3,0,2] [9] [] t66183 = true := by
  decide +kernel
def t66182 : CertTree := (.conflictDup 3 5 8 11)
theorem t66182_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,0,3,9,2] [] [] t66182 = true := by
  decide +kernel
def t66181 : CertTree := (.branch false t104099 [(2,t104100),(6,t104101),(9,t104102)])
theorem t66181_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,9,3,0,2] [] [] t66181 = true := by
  dsimp only [t66181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104099_ok,t104100_ok,t104101_ok,t104102_ok]
  decide +kernel
def t66180 : CertTree := (.branch false t104095 [(2,t104096),(7,t104097),(9,t104098)])
theorem t66180_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,9,0,3,0,2] [] [] t66180 = true := by
  dsimp only [t66180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104095_ok,t104096_ok,t104097_ok,t104098_ok]
  decide +kernel
def t66179 : CertTree := (.conflictDup 2 4 4 6)
theorem t66179_ok : checkTreeNode 12 85 10 [1,4,9,6,8,7,0,0,3,0,2] [] [] t66179 = true := by
  decide +kernel
def t66178 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66178_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,0,3,0,2] [9] [] t66178 = true := by
  decide +kernel
def t66177 : CertTree := (.conflictDup 7 9 9 11)
theorem t66177_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,8,3,9,2] [] [] t66177 = true := by
  decide +kernel
def t66176 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66176_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,9,8,3,0,2] [] [] t66176 = true := by
  decide +kernel
def t66175 : CertTree := (.branch false t104091 [(2,t104092),(6,t104093),(9,t104094)])
theorem t66175_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,0,8,3,0,2] [] [] t66175 = true := by
  dsimp only [t66175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104091_ok,t104092_ok,t104093_ok,t104094_ok]
  decide +kernel
def t66174 : CertTree := (.conflictDup 1 3 3 5)
theorem t66174_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,0,8,3,0,2] [] [] t66174 = true := by
  decide +kernel
def t66173 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t66173_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,8,3,0,2] [9] [] t66173 = true := by
  decide +kernel
def t66172 : CertTree := (.branch false t104087 [(2,t104088),(5,t104089),(7,t104090)])
theorem t66172_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,8,0,3,9,2] [] [] t66172 = true := by
  dsimp only [t66172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104087_ok,t104088_ok,t104089_ok,t104090_ok]
  decide +kernel
def t66171 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66171_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,8,9,3,0,2] [] [] t66171 = true := by
  decide +kernel
def t66170 : CertTree := (.branch false t104083 [(2,t104084),(7,t104085),(9,t104086)])
theorem t66170_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,8,0,3,0,2] [] [] t66170 = true := by
  dsimp only [t66170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104083_ok,t104084_ok,t104085_ok,t104086_ok]
  decide +kernel
def t66169 : CertTree := (.conflictDup 1 3 3 5)
theorem t66169_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,8,0,3,0,2] [] [] t66169 = true := by
  decide +kernel
def t66168 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66168_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,8,0,3,0,2] [9] [] t66168 = true := by
  decide +kernel
def t66167 : CertTree := (.branch false t104079 [(2,t104080),(6,t104081),(7,t104082)])
theorem t66167_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,0,3,9,2] [] [] t66167 = true := by
  dsimp only [t66167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104079_ok,t104080_ok,t104081_ok,t104082_ok]
  decide +kernel
def t66166 : CertTree := (.branch false t104075 [(2,t104076),(6,t104077),(9,t104078)])
theorem t66166_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,9,3,0,2] [] [] t66166 = true := by
  dsimp only [t66166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104075_ok,t104076_ok,t104077_ok,t104078_ok]
  decide +kernel
def t66165 : CertTree := (.branch false t104071 [(2,t104072),(7,t104073),(9,t104074)])
theorem t66165_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,9,0,3,0,2] [] [] t66165 = true := by
  dsimp only [t66165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104071_ok,t104072_ok,t104073_ok,t104074_ok]
  decide +kernel
def t66164 : CertTree := (.conflictDup 2 4 4 6)
theorem t66164_ok : checkTreeNode 12 85 10 [1,4,9,6,7,8,0,0,3,0,2] [] [] t66164 = true := by
  decide +kernel
def t66163 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66163_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,0,3,0,2] [9] [] t66163 = true := by
  decide +kernel
def t35543 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t35543_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,8,3,7,2] [] [] t35543 = true := by
  decide +kernel
def t35542 : CertTree := (.advance 9 11 t66224)
theorem t35542_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,8,0,3,7,2] [] [] t35542 = true := by
  dsimp only [t35542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66224_ok]
  decide +kernel
def t35541 : CertTree := (.advance 9 11 t66223)
theorem t35541_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,0,0,3,7,2] [] [] t35541 = true := by
  dsimp only [t35541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66223_ok]
  decide +kernel
def t35540 : CertTree := (.dual 5 [(1,p 0x99e318c24318818c2),(1,p 0x113c631818c6),(2,p 0x89e318c),(1,p 0x1e318c)] [])
theorem t35540_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,0,0,3,7,2] [] [] t35540 = true := by
  decide +kernel
def t35539 : CertTree := (.conflictDup 1 3 8 11)
theorem t35539_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,0,0,3,7,2] [] [] t35539 = true := by
  decide +kernel
def t35538 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t35538_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,0,3,7,2] [8] [] t35538 = true := by
  decide +kernel
def t35537 : CertTree := (.conflictDup 7 9 9 11)
theorem t35537_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,7,3,8,2] [] [] t35537 = true := by
  decide +kernel
def t35536 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35536_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,8,7,3,0,2] [] [] t35536 = true := by
  decide +kernel
def t35535 : CertTree := (.branch false t66218 [(2,t66219),(4,t66220),(6,t66221),(9,t66222)])
theorem t35535_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,0,7,3,0,2] [] [] t35535 = true := by
  dsimp only [t35535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66218_ok,t66219_ok,t66220_ok,t66221_ok,t66222_ok]
  decide +kernel
def t35534 : CertTree := (.branch false t66213 [(2,t66214),(5,t66215),(6,t66216),(9,t66217)])
theorem t35534_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,0,7,3,0,2] [] [] t35534 = true := by
  dsimp only [t35534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66213_ok,t66214_ok,t66215_ok,t66216_ok,t66217_ok]
  decide +kernel
def t35533 : CertTree := (.dual 10000 [(64,p 0x172d4916a41344f18a40c51852882942),(1019,p 0x5cb5245a904d13c62902946),(63,p 0x2e5a924d13c62902946),(128,p 0x172d492289e2948),(382,p 0x172d492279a2948),(382,p 0xb52879a314a),(64,p 0xa52879a314a),(382,p 0xa52879a294a)] [])
theorem t35533_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,0,7,3,0,2] [] [] t35533 = true := by
  decide +kernel
def t35532 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t35532_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,7,3,0,2] [8] [] t35532 = true := by
  decide +kernel
def t35531 : CertTree := (.branch false t66208 [(2,t66209),(4,t66210),(5,t66211),(7,t66212)])
theorem t35531_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,0,3,8,2] [] [] t35531 = true := by
  dsimp only [t35531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66208_ok,t66209_ok,t66210_ok,t66211_ok,t66212_ok]
  decide +kernel
def t35530 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35530_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,8,3,0,2] [] [] t35530 = true := by
  decide +kernel
def t35529 : CertTree := (.branch false t66203 [(2,t66204),(4,t66205),(7,t66206),(9,t66207)])
theorem t35529_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,7,0,3,0,2] [] [] t35529 = true := by
  dsimp only [t35529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66203_ok,t66204_ok,t66205_ok,t66206_ok,t66207_ok]
  decide +kernel
def t35528 : CertTree := (.branch false t66198 [(2,t66199),(5,t66200),(7,t66201),(9,t66202)])
theorem t35528_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,7,0,3,0,2] [] [] t35528 = true := by
  dsimp only [t35528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66198_ok,t66199_ok,t66200_ok,t66201_ok,t66202_ok]
  decide +kernel
def t35527 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35527_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,7,0,3,0,2] [] [] t35527 = true := by
  decide +kernel
def t35526 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t35526_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,0,3,0,2] [8] [] t35526 = true := by
  decide +kernel
def t35525 : CertTree := (.branch false t66193 [(2,t66194),(4,t66195),(6,t66196),(7,t66197)])
theorem t35525_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,0,3,8,2] [] [] t35525 = true := by
  dsimp only [t35525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66193_ok,t66194_ok,t66195_ok,t66196_ok,t66197_ok]
  decide +kernel
def t35524 : CertTree := (.branch false t66188 [(2,t66189),(4,t66190),(6,t66191),(9,t66192)])
theorem t35524_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,8,3,0,2] [] [] t35524 = true := by
  dsimp only [t35524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66188_ok,t66189_ok,t66190_ok,t66191_ok,t66192_ok]
  decide +kernel
def t35523 : CertTree := (.branch false t66183 [(2,t66184),(4,t66185),(7,t66186),(9,t66187)])
theorem t35523_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,8,0,3,0,2] [] [] t35523 = true := by
  dsimp only [t35523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66183_ok,t66184_ok,t66185_ok,t66186_ok,t66187_ok]
  decide +kernel
def t35522 : CertTree := (.branch false t66178 [(2,t66179),(6,t66180),(7,t66181),(9,t66182)])
theorem t35522_ok : checkTreeNode 12 85 9 [1,4,0,6,8,7,0,0,3,0,2] [] [] t35522 = true := by
  dsimp only [t35522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66178_ok,t66179_ok,t66180_ok,t66181_ok,t66182_ok]
  decide +kernel
def t35521 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35521_ok : checkTreeNode 12 85 9 [1,4,8,6,0,7,0,0,3,0,2] [] [] t35521 = true := by
  decide +kernel
def t35520 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t35520_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,0,3,0,2] [8] [] t35520 = true := by
  decide +kernel
def t35519 : CertTree := (.conflictDup 3 5 8 11)
theorem t35519_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,0,3,8,2] [] [] t35519 = true := by
  decide +kernel
def t35518 : CertTree := (.branch false t66173 [(2,t66174),(5,t66175),(6,t66176),(9,t66177)])
theorem t35518_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,8,3,0,2] [] [] t35518 = true := by
  dsimp only [t35518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66173_ok,t66174_ok,t66175_ok,t66176_ok,t66177_ok]
  decide +kernel
def t35517 : CertTree := (.branch false t66168 [(2,t66169),(5,t66170),(7,t66171),(9,t66172)])
theorem t35517_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,8,0,3,0,2] [] [] t35517 = true := by
  dsimp only [t35517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66168_ok,t66169_ok,t66170_ok,t66171_ok,t66172_ok]
  decide +kernel
def t35516 : CertTree := (.branch false t66163 [(2,t66164),(6,t66165),(7,t66166),(9,t66167)])
theorem t35516_ok : checkTreeNode 12 85 9 [1,4,0,6,7,8,0,0,3,0,2] [] [] t35516 = true := by
  dsimp only [t35516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66163_ok,t66164_ok,t66165_ok,t66166_ok,t66167_ok]
  decide +kernel
def t35515 : CertTree := (.conflictDup 0 3 3 5)
theorem t35515_ok : checkTreeNode 12 85 9 [1,4,8,6,7,0,0,0,3,0,2] [] [] t35515 = true := by
  decide +kernel
def t35514 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t35514_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,0,3,0,2] [8] [] t35514 = true := by
  decide +kernel
def t17974 : CertTree := (.branch false t35538 [(2,t35539),(4,t35540),(5,t35541),(6,t35542),(7,t35543)])
theorem t17974_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,0,3,7,2] [] [] t17974 = true := by
  dsimp only [t17974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35538_ok,t35539_ok,t35540_ok,t35541_ok,t35542_ok,t35543_ok]
  decide +kernel
def t17973 : CertTree := (.branch false t35532 [(2,t35533),(4,t35534),(5,t35535),(6,t35536),(9,t35537)])
theorem t17973_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,7,3,0,2] [] [] t17973 = true := by
  dsimp only [t17973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35532_ok,t35533_ok,t35534_ok,t35535_ok,t35536_ok,t35537_ok]
  decide +kernel
def t17972 : CertTree := (.branch false t35526 [(2,t35527),(4,t35528),(5,t35529),(7,t35530),(9,t35531)])
theorem t17972_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,7,0,3,0,2] [] [] t17972 = true := by
  dsimp only [t17972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35526_ok,t35527_ok,t35528_ok,t35529_ok,t35530_ok,t35531_ok]
  decide +kernel
def t17971 : CertTree := (.branch false t35520 [(2,t35521),(4,t35522),(6,t35523),(7,t35524),(9,t35525)])
theorem t17971_ok : checkTreeNode 12 85 8 [1,4,0,6,0,7,0,0,3,0,2] [] [] t17971 = true := by
  dsimp only [t17971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35520_ok,t35521_ok,t35522_ok,t35523_ok,t35524_ok,t35525_ok]
  decide +kernel
def t17970 : CertTree := (.branch false t35514 [(2,t35515),(5,t35516),(6,t35517),(7,t35518),(9,t35519)])
theorem t17970_ok : checkTreeNode 12 85 8 [1,4,0,6,7,0,0,0,3,0,2] [] [] t17970 = true := by
  dsimp only [t17970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35514_ok,t35515_ok,t35516_ok,t35517_ok,t35518_ok,t35519_ok]
  decide +kernel
def t17969 : CertTree := (.dual 10002 [(556,p 0x2e5a925d34cf18a40c51852882942),(1111,p 0x5cb5249a679a2948),(555,p 0x5cb5248a279a2948)] [])
theorem t17969_ok : checkTreeNode 12 85 8 [1,4,7,6,0,0,0,0,3,0,2] [] [] t17969 = true := by
  decide +kernel
def t17968 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t17968_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,0,3,0,2] [7] [] t17968 = true := by
  decide +kernel
def t8418 : CertTree := (.branch false t17968 [(2,t17969),(4,t17970),(5,t17971),(6,t17972),(7,t17973),(9,t17974)])
theorem t8418_ok : checkTreeNode 12 85 7 [1,4,0,6,0,0,0,0,3,0,2] [] [] t8418 = true := by
  dsimp only [t8418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17968_ok,t17969_ok,t17970_ok,t17971_ok,t17972_ok,t17973_ok,t17974_ok]
  decide +kernel
end Pure12L85
