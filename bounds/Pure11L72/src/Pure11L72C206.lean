import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224335 : CertTree := (.conflictDup 1 3 7 10)
theorem t224335_ok : checkTreeNode 11 72 15 [4,1,14,3,10,12,11,7,2,6] [] [] t224335 = true := by
  decide +kernel
def t224334 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224334_ok : checkTreeNode 11 72 15 [4,1,0,3,10,12,11,7,2,6] [14] [] t224334 = true := by
  decide +kernel
def t224333 : CertTree := (.conflictDup 2 4 7 10)
theorem t224333_ok : checkTreeNode 11 72 15 [4,1,14,3,10,12,7,9,2,6] [] [] t224333 = true := by
  decide +kernel
def t224332 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224332_ok : checkTreeNode 11 72 15 [4,1,0,3,10,12,7,9,2,6] [14] [] t224332 = true := by
  decide +kernel
def t216570 : CertTree := (.branch false t224334 [(2,t224335)])
theorem t216570_ok : checkTreeNode 11 72 14 [4,1,0,3,10,12,11,7,2,6] [] [] t216570 = true := by
  dsimp only [t216570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224334_ok,t224335_ok]
  decide +kernel
def t216569 : CertTree := (.branch false t224332 [(2,t224333)])
theorem t216569_ok : checkTreeNode 11 72 14 [4,1,0,3,10,12,7,9,2,6] [] [] t216569 = true := by
  dsimp only [t216569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224332_ok,t224333_ok]
  decide +kernel
def t216568 : CertTree := (.conflictDup 0 3 7 10)
theorem t216568_ok : checkTreeNode 11 72 14 [4,1,13,3,11,9,7,10,2,6] [] [] t216568 = true := by
  decide +kernel
def t216567 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216567_ok : checkTreeNode 11 72 14 [4,1,0,3,11,9,7,10,2,6] [13] [] t216567 = true := by
  decide +kernel
def t216566 : CertTree := (.conflictDup 5 7 7 10)
theorem t216566_ok : checkTreeNode 11 72 14 [4,1,0,3,8,13,6,10,2,7] [] [] t216566 = true := by
  decide +kernel
def t216565 : CertTree := (.conflictDup 1 5 6 10)
theorem t216565_ok : checkTreeNode 11 72 14 [4,1,13,3,8,0,6,10,2,7] [] [] t216565 = true := by
  decide +kernel
def t216564 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216564_ok : checkTreeNode 11 72 14 [4,1,0,3,8,0,6,10,2,7] [13] [] t216564 = true := by
  decide +kernel
def t216563 : CertTree := (.conflictDup 5 7 7 10)
theorem t216563_ok : checkTreeNode 11 72 14 [4,1,0,3,8,6,13,10,2,7] [] [] t216563 = true := by
  decide +kernel
def t216562 : CertTree := (.conflictDup 1 3 4 6)
theorem t216562_ok : checkTreeNode 11 72 14 [4,1,13,3,8,6,0,10,2,7] [] [] t216562 = true := by
  decide +kernel
def t216561 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t216561_ok : checkTreeNode 11 72 14 [4,1,0,3,8,6,0,10,2,7] [13] [] t216561 = true := by
  decide +kernel
def t200569 : CertTree := (.conflictDup 3 5 7 10)
theorem t200569_ok : checkTreeNode 11 72 13 [4,1,0,3,12,10,11,7,2,6] [] [] t200569 = true := by
  decide +kernel
def t200568 : CertTree := (.conflictDup 2 4 7 10)
theorem t200568_ok : checkTreeNode 11 72 13 [4,1,12,3,0,10,11,7,2,6] [] [] t200568 = true := by
  decide +kernel
def t200567 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200567_ok : checkTreeNode 11 72 13 [4,1,0,3,0,10,11,7,2,6] [12] [] t200567 = true := by
  decide +kernel
def t200566 : CertTree := (.conflictDup 4 6 6 9)
theorem t200566_ok : checkTreeNode 11 72 13 [4,1,0,3,11,10,12,7,2,6] [] [] t200566 = true := by
  decide +kernel
def t200565 : CertTree := (.conflictDup 2 4 7 10)
theorem t200565_ok : checkTreeNode 11 72 13 [4,1,12,3,11,10,0,7,2,6] [] [] t200565 = true := by
  decide +kernel
def t200564 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200564_ok : checkTreeNode 11 72 13 [4,1,0,3,11,10,0,7,2,6] [12] [] t200564 = true := by
  decide +kernel
def t200563 : CertTree := (.advance 3 5 t216570)
theorem t200563_ok : checkTreeNode 11 72 13 [4,1,0,3,10,12,11,7,2,6] [] [] t200563 = true := by
  dsimp only [t200563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216570_ok]
  decide +kernel
def t200562 : CertTree := (.conflictDup 2 4 7 10)
theorem t200562_ok : checkTreeNode 11 72 13 [4,1,12,3,10,0,11,7,2,6] [] [] t200562 = true := by
  decide +kernel
def t200561 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200561_ok : checkTreeNode 11 72 13 [4,1,0,3,10,0,11,7,2,6] [12] [] t200561 = true := by
  decide +kernel
def t200560 : CertTree := (.conflictDup 4 6 6 9)
theorem t200560_ok : checkTreeNode 11 72 13 [4,1,0,3,10,11,12,7,2,6] [] [] t200560 = true := by
  decide +kernel
def t200559 : CertTree := (.conflictDup 2 4 7 10)
theorem t200559_ok : checkTreeNode 11 72 13 [4,1,12,3,10,11,0,7,2,6] [] [] t200559 = true := by
  decide +kernel
def t200558 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200558_ok : checkTreeNode 11 72 13 [4,1,0,3,10,11,0,7,2,6] [12] [] t200558 = true := by
  decide +kernel
def t200557 : CertTree := (.advance 3 5 t216569)
theorem t200557_ok : checkTreeNode 11 72 13 [4,1,0,3,10,12,7,9,2,6] [] [] t200557 = true := by
  dsimp only [t200557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216569_ok]
  decide +kernel
def t200556 : CertTree := (.conflictDup 0 3 7 10)
theorem t200556_ok : checkTreeNode 11 72 13 [4,1,12,3,10,0,7,9,2,6] [] [] t200556 = true := by
  decide +kernel
def t200555 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200555_ok : checkTreeNode 11 72 13 [4,1,0,3,10,0,7,9,2,6] [12] [] t200555 = true := by
  decide +kernel
def t200554 : CertTree := (.branch false t216567 [(2,t216568)])
theorem t200554_ok : checkTreeNode 11 72 13 [4,1,0,3,11,9,7,10,2,6] [] [] t200554 = true := by
  dsimp only [t200554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216567_ok,t216568_ok]
  decide +kernel
def t200553 : CertTree := (.conflictDup 4 6 7 10)
theorem t200553_ok : checkTreeNode 11 72 13 [4,1,0,3,7,12,9,11,2,6] [] [] t200553 = true := by
  decide +kernel
def t200552 : CertTree := (.conflictDup 1 3 7 9)
theorem t200552_ok : checkTreeNode 11 72 13 [4,1,12,3,7,0,9,11,2,6] [] [] t200552 = true := by
  decide +kernel
def t200551 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200551_ok : checkTreeNode 11 72 13 [4,1,0,3,7,0,9,11,2,6] [12] [] t200551 = true := by
  decide +kernel
def t200550 : CertTree := (.conflictDup 5 7 7 10)
theorem t200550_ok : checkTreeNode 11 72 13 [4,1,0,3,7,11,9,12,2,6] [] [] t200550 = true := by
  decide +kernel
def t200549 : CertTree := (.conflictDup 0 4 5 7)
theorem t200549_ok : checkTreeNode 11 72 13 [4,1,12,3,7,11,9,0,2,6] [] [] t200549 = true := by
  decide +kernel
def t200548 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200548_ok : checkTreeNode 11 72 13 [4,1,0,3,7,11,9,0,2,6] [12] [] t200548 = true := by
  decide +kernel
def t200547 : CertTree := (.conflictDup 5 7 7 10)
theorem t200547_ok : checkTreeNode 11 72 13 [4,1,0,3,7,9,11,12,2,6] [] [] t200547 = true := by
  decide +kernel
def t200546 : CertTree := (.conflictDup 0 4 5 7)
theorem t200546_ok : checkTreeNode 11 72 13 [4,1,12,3,7,9,11,0,2,6] [] [] t200546 = true := by
  decide +kernel
def t200545 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200545_ok : checkTreeNode 11 72 13 [4,1,0,3,7,9,11,0,2,6] [12] [] t200545 = true := by
  decide +kernel
def t200544 : CertTree := (.branch false t216564 [(2,t216565),(5,t216566)])
theorem t200544_ok : checkTreeNode 11 72 13 [4,1,0,3,8,0,6,10,2,7] [] [] t200544 = true := by
  dsimp only [t200544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216564_ok,t216565_ok,t216566_ok]
  decide +kernel
def t200543 : CertTree := (.conflictDup 3 6 7 10)
theorem t200543_ok : checkTreeNode 11 72 13 [4,1,0,3,8,10,6,12,2,7] [] [] t200543 = true := by
  decide +kernel
def t200542 : CertTree := (.conflictDup 1 4 5 7)
theorem t200542_ok : checkTreeNode 11 72 13 [4,1,12,3,8,10,6,0,2,7] [] [] t200542 = true := by
  decide +kernel
def t200541 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200541_ok : checkTreeNode 11 72 13 [4,1,0,3,8,10,6,0,2,7] [12] [] t200541 = true := by
  decide +kernel
def t200540 : CertTree := (.branch false t216561 [(2,t216562),(6,t216563)])
theorem t200540_ok : checkTreeNode 11 72 13 [4,1,0,3,8,6,0,10,2,7] [] [] t200540 = true := by
  dsimp only [t200540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216561_ok,t216562_ok,t216563_ok]
  decide +kernel
def t200539 : CertTree := (.conflictDup 4 6 7 9)
theorem t200539_ok : checkTreeNode 11 72 13 [4,1,0,3,8,6,10,12,2,7] [] [] t200539 = true := by
  decide +kernel
def t200538 : CertTree := (.conflictDup 1 4 5 7)
theorem t200538_ok : checkTreeNode 11 72 13 [4,1,12,3,8,6,10,0,2,7] [] [] t200538 = true := by
  decide +kernel
def t200537 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200537_ok : checkTreeNode 11 72 13 [4,1,0,3,8,6,10,0,2,7] [12] [] t200537 = true := by
  decide +kernel
def t173752 : CertTree := (.branch false t200567 [(2,t200568),(4,t200569)])
theorem t173752_ok : checkTreeNode 11 72 12 [4,1,0,3,0,10,11,7,2,6] [] [] t173752 = true := by
  dsimp only [t173752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200567_ok,t200568_ok,t200569_ok]
  decide +kernel
def t173751 : CertTree := (.branch false t200564 [(2,t200565),(6,t200566)])
theorem t173751_ok : checkTreeNode 11 72 12 [4,1,0,3,11,10,0,7,2,6] [] [] t173751 = true := by
  dsimp only [t173751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200564_ok,t200565_ok,t200566_ok]
  decide +kernel
def t173750 : CertTree := (.conflictDup 1 4 7 10)
theorem t173750_ok : checkTreeNode 11 72 12 [4,1,11,3,0,10,0,7,2,6] [] [] t173750 = true := by
  decide +kernel
def t173749 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173749_ok : checkTreeNode 11 72 12 [4,1,0,3,0,10,0,7,2,6] [11] [] t173749 = true := by
  decide +kernel
def t173748 : CertTree := (.branch false t200561 [(2,t200562),(5,t200563)])
theorem t173748_ok : checkTreeNode 11 72 12 [4,1,0,3,10,0,11,7,2,6] [] [] t173748 = true := by
  dsimp only [t173748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200561_ok,t200562_ok,t200563_ok]
  decide +kernel
def t173747 : CertTree := (.branch false t200558 [(2,t200559),(6,t200560)])
theorem t173747_ok : checkTreeNode 11 72 12 [4,1,0,3,10,11,0,7,2,6] [] [] t173747 = true := by
  dsimp only [t173747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200558_ok,t200559_ok,t200560_ok]
  decide +kernel
def t173746 : CertTree := (.conflictDup 1 4 7 10)
theorem t173746_ok : checkTreeNode 11 72 12 [4,1,11,3,10,0,0,7,2,6] [] [] t173746 = true := by
  decide +kernel
def t173745 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t173745_ok : checkTreeNode 11 72 12 [4,1,0,3,10,0,0,7,2,6] [11] [] t173745 = true := by
  decide +kernel
def t173744 : CertTree := (.branch false t200555 [(2,t200556),(5,t200557)])
theorem t173744_ok : checkTreeNode 11 72 12 [4,1,0,3,10,0,7,9,2,6] [] [] t173744 = true := by
  dsimp only [t173744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200555_ok,t200556_ok,t200557_ok]
  decide +kernel
def t173743 : CertTree := (.advance 7 9 t200554)
theorem t173743_ok : checkTreeNode 11 72 12 [4,1,0,3,11,9,7,10,2,6] [] [] t173743 = true := by
  dsimp only [t173743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200554_ok]
  decide +kernel
def t173742 : CertTree := (.conflictDup 1 3 7 9)
theorem t173742_ok : checkTreeNode 11 72 12 [4,1,11,3,0,9,7,10,2,6] [] [] t173742 = true := by
  decide +kernel
def t173741 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173741_ok : checkTreeNode 11 72 12 [4,1,0,3,0,9,7,10,2,6] [11] [] t173741 = true := by
  decide +kernel
def t173740 : CertTree := (.conflictDup 4 6 7 10)
theorem t173740_ok : checkTreeNode 11 72 12 [4,1,0,3,10,9,7,11,2,6] [] [] t173740 = true := by
  decide +kernel
def t173739 : CertTree := (.conflictDup 0 3 5 7)
theorem t173739_ok : checkTreeNode 11 72 12 [4,1,11,3,10,9,7,0,2,6] [] [] t173739 = true := by
  decide +kernel
def t173738 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173738_ok : checkTreeNode 11 72 12 [4,1,0,3,10,9,7,0,2,6] [11] [] t173738 = true := by
  decide +kernel
def t173737 : CertTree := (.conflictDup 4 6 7 10)
theorem t173737_ok : checkTreeNode 11 72 12 [4,1,0,3,9,10,7,11,2,6] [] [] t173737 = true := by
  decide +kernel
def t173736 : CertTree := (.conflictDup 0 4 4 6)
theorem t173736_ok : checkTreeNode 11 72 12 [4,1,11,3,9,10,7,0,2,6] [] [] t173736 = true := by
  decide +kernel
def t173735 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173735_ok : checkTreeNode 11 72 12 [4,1,0,3,9,10,7,0,2,6] [11] [] t173735 = true := by
  decide +kernel
def t173734 : CertTree := (.conflictDup 4 6 7 10)
theorem t173734_ok : checkTreeNode 11 72 12 [4,1,0,3,11,7,9,10,2,6] [] [] t173734 = true := by
  decide +kernel
def t173733 : CertTree := (.conflictDup 1 3 7 9)
theorem t173733_ok : checkTreeNode 11 72 12 [4,1,11,3,0,7,9,10,2,6] [] [] t173733 = true := by
  decide +kernel
def t173732 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173732_ok : checkTreeNode 11 72 12 [4,1,0,3,0,7,9,10,2,6] [11] [] t173732 = true := by
  decide +kernel
def t173731 : CertTree := (.conflictDup 3 5 7 9)
theorem t173731_ok : checkTreeNode 11 72 12 [4,1,0,3,10,7,9,11,2,6] [] [] t173731 = true := by
  decide +kernel
def t173730 : CertTree := (.conflictDup 0 3 5 7)
theorem t173730_ok : checkTreeNode 11 72 12 [4,1,11,3,10,7,9,0,2,6] [] [] t173730 = true := by
  decide +kernel
def t173729 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173729_ok : checkTreeNode 11 72 12 [4,1,0,3,10,7,9,0,2,6] [11] [] t173729 = true := by
  decide +kernel
def t173728 : CertTree := (.conflictDup 3 6 7 10)
theorem t173728_ok : checkTreeNode 11 72 12 [4,1,0,3,9,7,10,11,2,6] [] [] t173728 = true := by
  decide +kernel
def t173727 : CertTree := (.conflictDup 0 3 4 6)
theorem t173727_ok : checkTreeNode 11 72 12 [4,1,11,3,9,7,10,0,2,6] [] [] t173727 = true := by
  decide +kernel
def t173726 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173726_ok : checkTreeNode 11 72 12 [4,1,0,3,9,7,10,0,2,6] [11] [] t173726 = true := by
  decide +kernel
def t173725 : CertTree := (.branch false t200551 [(2,t200552),(5,t200553)])
theorem t173725_ok : checkTreeNode 11 72 12 [4,1,0,3,7,0,9,11,2,6] [] [] t173725 = true := by
  dsimp only [t173725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200551_ok,t200552_ok,t200553_ok]
  decide +kernel
def t173724 : CertTree := (.branch false t200548 [(2,t200549),(7,t200550)])
theorem t173724_ok : checkTreeNode 11 72 12 [4,1,0,3,7,11,9,0,2,6] [] [] t173724 = true := by
  dsimp only [t173724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200548_ok,t200549_ok,t200550_ok]
  decide +kernel
def t173723 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t173723_ok : checkTreeNode 11 72 12 [4,1,11,3,7,0,9,0,2,6] [] [] t173723 = true := by
  decide +kernel
def t173722 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t173722_ok : checkTreeNode 11 72 12 [4,1,0,3,7,0,9,0,2,6] [11] [] t173722 = true := by
  decide +kernel
def t173721 : CertTree := (.conflictDup 3 6 7 10)
theorem t173721_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,0,11,2,6] [] [] t173721 = true := by
  decide +kernel
def t173720 : CertTree := (.branch false t200545 [(2,t200546),(7,t200547)])
theorem t173720_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,11,0,2,6] [] [] t173720 = true := by
  dsimp only [t173720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200545_ok,t200546_ok,t200547_ok]
  decide +kernel
def t173719 : CertTree := (.conflictDup 0 3 4 6)
theorem t173719_ok : checkTreeNode 11 72 12 [4,1,11,3,7,9,0,0,2,6] [] [] t173719 = true := by
  decide +kernel
def t173718 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173718_ok : checkTreeNode 11 72 12 [4,1,0,3,7,9,0,0,2,6] [11] [] t173718 = true := by
  decide +kernel
def t173717 : CertTree := (.conflictDup 5 7 7 10)
theorem t173717_ok : checkTreeNode 11 72 12 [4,1,0,3,0,11,6,8,2,7] [] [] t173717 = true := by
  decide +kernel
def t173716 : CertTree := (.conflictDup 3 5 6 8)
theorem t173716_ok : checkTreeNode 11 72 12 [4,1,0,3,11,0,6,8,2,7] [] [] t173716 = true := by
  decide +kernel
def t173715 : CertTree := (.conflictDup 0 3 6 9)
theorem t173715_ok : checkTreeNode 11 72 12 [4,1,11,3,0,0,6,8,2,7] [] [] t173715 = true := by
  decide +kernel
def t173714 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t173714_ok : checkTreeNode 11 72 12 [4,1,0,3,0,0,6,8,2,7] [11] [] t173714 = true := by
  decide +kernel
def t173713 : CertTree := (.conflictDup 3 5 7 9)
theorem t173713_ok : checkTreeNode 11 72 12 [4,1,0,3,10,8,6,11,2,7] [] [] t173713 = true := by
  decide +kernel
def t173712 : CertTree := (.conflictDup 2 4 5 7)
theorem t173712_ok : checkTreeNode 11 72 12 [4,1,11,3,10,8,6,0,2,7] [] [] t173712 = true := by
  decide +kernel
def t173711 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173711_ok : checkTreeNode 11 72 12 [4,1,0,3,10,8,6,0,2,7] [11] [] t173711 = true := by
  decide +kernel
def t173710 : CertTree := (.advance 7 9 t200544)
theorem t173710_ok : checkTreeNode 11 72 12 [4,1,0,3,8,0,6,10,2,7] [] [] t173710 = true := by
  dsimp only [t173710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200544_ok]
  decide +kernel
def t173709 : CertTree := (.branch false t200541 [(2,t200542),(7,t200543)])
theorem t173709_ok : checkTreeNode 11 72 12 [4,1,0,3,8,10,6,0,2,7] [] [] t173709 = true := by
  dsimp only [t173709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200541_ok,t200542_ok,t200543_ok]
  decide +kernel
def t173708 : CertTree := (.conflictDup 5 7 7 10)
theorem t173708_ok : checkTreeNode 11 72 12 [4,1,0,3,0,6,11,8,2,7] [] [] t173708 = true := by
  decide +kernel
def t173707 : CertTree := (.conflictDup 4 6 7 10)
theorem t173707_ok : checkTreeNode 11 72 12 [4,1,0,3,11,6,0,8,2,7] [] [] t173707 = true := by
  decide +kernel
def t173706 : CertTree := (.dual 10 [(1,p 0x1520e61a3148),(2,p 0xf1ce61a2948)] [])
theorem t173706_ok : checkTreeNode 11 72 12 [4,1,11,3,0,6,0,8,2,7] [] [] t173706 = true := by
  decide +kernel
def t173705 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173705_ok : checkTreeNode 11 72 12 [4,1,0,3,0,6,0,8,2,7] [11] [] t173705 = true := by
  decide +kernel
def t173704 : CertTree := (.conflictDup 3 6 6 9)
theorem t173704_ok : checkTreeNode 11 72 12 [4,1,0,3,11,6,8,10,2,7] [] [] t173704 = true := by
  decide +kernel
def t173703 : CertTree := (.conflictDup 0 4 7 10)
theorem t173703_ok : checkTreeNode 11 72 12 [4,1,11,3,0,6,8,10,2,7] [] [] t173703 = true := by
  decide +kernel
def t173702 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173702_ok : checkTreeNode 11 72 12 [4,1,0,3,0,6,8,10,2,7] [11] [] t173702 = true := by
  decide +kernel
def t173701 : CertTree := (.conflictDup 3 5 7 9)
theorem t173701_ok : checkTreeNode 11 72 12 [4,1,0,3,10,6,8,11,2,7] [] [] t173701 = true := by
  decide +kernel
def t173700 : CertTree := (.conflictDup 2 4 5 7)
theorem t173700_ok : checkTreeNode 11 72 12 [4,1,11,3,10,6,8,0,2,7] [] [] t173700 = true := by
  decide +kernel
def t173699 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173699_ok : checkTreeNode 11 72 12 [4,1,0,3,10,6,8,0,2,7] [11] [] t173699 = true := by
  decide +kernel
def t173698 : CertTree := (.advance 7 9 t200540)
theorem t173698_ok : checkTreeNode 11 72 12 [4,1,0,3,8,6,0,10,2,7] [] [] t173698 = true := by
  dsimp only [t173698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200540_ok]
  decide +kernel
def t173697 : CertTree := (.branch false t200537 [(2,t200538),(7,t200539)])
theorem t173697_ok : checkTreeNode 11 72 12 [4,1,0,3,8,6,10,0,2,7] [] [] t173697 = true := by
  dsimp only [t173697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200537_ok,t200538_ok,t200539_ok]
  decide +kernel
def t173696 : CertTree := (.conflictDup 5 7 7 10)
theorem t173696_ok : checkTreeNode 11 72 12 [4,1,0,3,0,6,11,7,2,8] [] [] t173696 = true := by
  decide +kernel
def t173695 : CertTree := (.conflictDup 4 6 7 10)
theorem t173695_ok : checkTreeNode 11 72 12 [4,1,0,3,11,6,0,7,2,8] [] [] t173695 = true := by
  decide +kernel
def t173694 : CertTree := (.dual 4 [(1,p 0x1120e61a2948)] [])
theorem t173694_ok : checkTreeNode 11 72 12 [4,1,11,3,0,6,0,7,2,8] [] [] t173694 = true := by
  decide +kernel
def t173693 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t173693_ok : checkTreeNode 11 72 12 [4,1,0,3,0,6,0,7,2,8] [11] [] t173693 = true := by
  decide +kernel
def t139054 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t139054_ok : checkTreeNode 11 72 11 [4,1,0,3,0,0,10,7,2,6] [] [] t139054 = true := by
  decide +kernel
def t139053 : CertTree := (.branch false t173749 [(2,t173750),(4,t173751),(6,t173752)])
theorem t139053_ok : checkTreeNode 11 72 11 [4,1,0,3,0,10,0,7,2,6] [] [] t139053 = true := by
  dsimp only [t139053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173749_ok,t173750_ok,t173751_ok,t173752_ok]
  decide +kernel
def t139052 : CertTree := (.branch false t173745 [(2,t173746),(5,t173747),(6,t173748)])
theorem t139052_ok : checkTreeNode 11 72 11 [4,1,0,3,10,0,0,7,2,6] [] [] t139052 = true := by
  dsimp only [t139052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173745_ok,t173746_ok,t173747_ok,t173748_ok]
  decide +kernel
def t139051 : CertTree := (.conflictDup 0 3 7 10)
theorem t139051_ok : checkTreeNode 11 72 11 [4,1,10,3,0,0,0,7,2,6] [] [] t139051 = true := by
  decide +kernel
def t139050 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t139050_ok : checkTreeNode 11 72 11 [4,1,0,3,0,0,0,7,2,6] [10] [] t139050 = true := by
  decide +kernel
def t139049 : CertTree := (.conflictDup 5 7 7 10)
theorem t139049_ok : checkTreeNode 11 72 11 [4,1,0,3,0,10,7,9,2,6] [] [] t139049 = true := by
  decide +kernel
def t139048 : CertTree := (.advance 7 9 t173744)
theorem t139048_ok : checkTreeNode 11 72 11 [4,1,0,3,10,0,7,9,2,6] [] [] t139048 = true := by
  dsimp only [t139048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173744_ok]
  decide +kernel
def t139047 : CertTree := (.conflictDup 1 3 7 9)
theorem t139047_ok : checkTreeNode 11 72 11 [4,1,10,3,0,0,7,9,2,6] [] [] t139047 = true := by
  decide +kernel
def t139046 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t139046_ok : checkTreeNode 11 72 11 [4,1,0,3,0,0,7,9,2,6] [10] [] t139046 = true := by
  decide +kernel
def t139045 : CertTree := (.branch false t173741 [(2,t173742),(4,t173743)])
theorem t139045_ok : checkTreeNode 11 72 11 [4,1,0,3,0,9,7,10,2,6] [] [] t139045 = true := by
  dsimp only [t139045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173741_ok,t173742_ok,t173743_ok]
  decide +kernel
def t139044 : CertTree := (.branch false t173738 [(2,t173739),(7,t173740)])
theorem t139044_ok : checkTreeNode 11 72 11 [4,1,0,3,10,9,7,0,2,6] [] [] t139044 = true := by
  dsimp only [t139044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173738_ok,t173739_ok,t173740_ok]
  decide +kernel
def t139043 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t139043_ok : checkTreeNode 11 72 11 [4,1,10,3,0,9,7,0,2,6] [] [] t139043 = true := by
  decide +kernel
def t139042 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139042_ok : checkTreeNode 11 72 11 [4,1,0,3,0,9,7,0,2,6] [10] [] t139042 = true := by
  decide +kernel
def t139041 : CertTree := (.conflictDup 3 5 7 9)
theorem t139041_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,7,10,2,6] [] [] t139041 = true := by
  decide +kernel
def t139040 : CertTree := (.branch false t173735 [(2,t173736),(7,t173737)])
theorem t139040_ok : checkTreeNode 11 72 11 [4,1,0,3,9,10,7,0,2,6] [] [] t139040 = true := by
  dsimp only [t139040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173735_ok,t173736_ok,t173737_ok]
  decide +kernel
def t139039 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t139039_ok : checkTreeNode 11 72 11 [4,1,10,3,9,0,7,0,2,6] [] [] t139039 = true := by
  decide +kernel
def t139038 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139038_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,7,0,2,6] [10] [] t139038 = true := by
  decide +kernel
def t139037 : CertTree := (.conflictDup 5 7 7 10)
theorem t139037_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,10,9,2,6] [] [] t139037 = true := by
  decide +kernel
def t139036 : CertTree := (.conflictDup 4 6 7 10)
theorem t139036_ok : checkTreeNode 11 72 11 [4,1,0,3,10,7,0,9,2,6] [] [] t139036 = true := by
  decide +kernel
def t139035 : CertTree := (.conflictDup 1 3 7 9)
theorem t139035_ok : checkTreeNode 11 72 11 [4,1,10,3,0,7,0,9,2,6] [] [] t139035 = true := by
  decide +kernel
def t139034 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139034_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,0,9,2,6] [10] [] t139034 = true := by
  decide +kernel
def t139033 : CertTree := (.branch false t173732 [(2,t173733),(4,t173734)])
theorem t139033_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,9,10,2,6] [] [] t139033 = true := by
  dsimp only [t139033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173732_ok,t173733_ok,t173734_ok]
  decide +kernel
def t139032 : CertTree := (.branch false t173729 [(2,t173730),(7,t173731)])
theorem t139032_ok : checkTreeNode 11 72 11 [4,1,0,3,10,7,9,0,2,6] [] [] t139032 = true := by
  dsimp only [t139032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173729_ok,t173730_ok,t173731_ok]
  decide +kernel
def t139031 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t139031_ok : checkTreeNode 11 72 11 [4,1,10,3,0,7,9,0,2,6] [] [] t139031 = true := by
  decide +kernel
def t139030 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139030_ok : checkTreeNode 11 72 11 [4,1,0,3,0,7,9,0,2,6] [10] [] t139030 = true := by
  decide +kernel
def t139029 : CertTree := (.conflictDup 3 5 7 9)
theorem t139029_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,0,10,2,6] [] [] t139029 = true := by
  decide +kernel
def t139028 : CertTree := (.branch false t173726 [(2,t173727),(7,t173728)])
theorem t139028_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,10,0,2,6] [] [] t139028 = true := by
  dsimp only [t139028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173726_ok,t173727_ok,t173728_ok]
  decide +kernel
def t139027 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t139027_ok : checkTreeNode 11 72 11 [4,1,10,3,9,7,0,0,2,6] [] [] t139027 = true := by
  decide +kernel
def t139026 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139026_ok : checkTreeNode 11 72 11 [4,1,0,3,9,7,0,0,2,6] [10] [] t139026 = true := by
  decide +kernel
def t139025 : CertTree := (.branch false t173722 [(2,t173723),(5,t173724),(7,t173725)])
theorem t139025_ok : checkTreeNode 11 72 11 [4,1,0,3,7,0,9,0,2,6] [] [] t139025 = true := by
  dsimp only [t139025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173722_ok,t173723_ok,t173724_ok,t173725_ok]
  decide +kernel
def t139024 : CertTree := (.branch false t173718 [(2,t173719),(6,t173720),(7,t173721)])
theorem t139024_ok : checkTreeNode 11 72 11 [4,1,0,3,7,9,0,0,2,6] [] [] t139024 = true := by
  dsimp only [t139024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173718_ok,t173719_ok,t173720_ok,t173721_ok]
  decide +kernel
def t139023 : CertTree := (.branch false t173714 [(2,t173715),(4,t173716),(5,t173717)])
theorem t139023_ok : checkTreeNode 11 72 11 [4,1,0,3,0,0,6,8,2,7] [] [] t139023 = true := by
  dsimp only [t139023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173714_ok,t173715_ok,t173716_ok,t173717_ok]
  decide +kernel
def t139022 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t139022_ok : checkTreeNode 11 72 11 [4,1,0,3,0,8,6,10,2,7] [] [] t139022 = true := by
  decide +kernel
def t139021 : CertTree := (.branch false t173711 [(2,t173712),(7,t173713)])
theorem t139021_ok : checkTreeNode 11 72 11 [4,1,0,3,10,8,6,0,2,7] [] [] t139021 = true := by
  dsimp only [t139021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173711_ok,t173712_ok,t173713_ok]
  decide +kernel
def t139020 : CertTree := (.conflictDup 1 4 5 7)
theorem t139020_ok : checkTreeNode 11 72 11 [4,1,10,3,0,8,6,0,2,7] [] [] t139020 = true := by
  decide +kernel
def t139019 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139019_ok : checkTreeNode 11 72 11 [4,1,0,3,0,8,6,0,2,7] [10] [] t139019 = true := by
  decide +kernel
def t139018 : CertTree := (.advance 3 5 t173710)
theorem t139018_ok : checkTreeNode 11 72 11 [4,1,0,3,8,0,6,10,2,7] [] [] t139018 = true := by
  dsimp only [t139018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173710_ok]
  decide +kernel
def t139017 : CertTree := (.advance 3 5 t173709)
theorem t139017_ok : checkTreeNode 11 72 11 [4,1,0,3,8,10,6,0,2,7] [] [] t139017 = true := by
  dsimp only [t139017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173709_ok]
  decide +kernel
def t139016 : CertTree := (.conflictDup 1 3 3 5)
theorem t139016_ok : checkTreeNode 11 72 11 [4,1,10,3,8,0,6,0,2,7] [] [] t139016 = true := by
  decide +kernel
def t139015 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139015_ok : checkTreeNode 11 72 11 [4,1,0,3,8,0,6,0,2,7] [10] [] t139015 = true := by
  decide +kernel
def t139014 : CertTree := (.branch false t173705 [(2,t173706),(4,t173707),(6,t173708)])
theorem t139014_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,0,8,2,7] [] [] t139014 = true := by
  dsimp only [t139014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173705_ok,t173706_ok,t173707_ok,t173708_ok]
  decide +kernel
def t139013 : CertTree := (.branch false t173702 [(2,t173703),(4,t173704)])
theorem t139013_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,8,10,2,7] [] [] t139013 = true := by
  dsimp only [t139013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173702_ok,t173703_ok,t173704_ok]
  decide +kernel
def t139012 : CertTree := (.branch false t173699 [(2,t173700),(7,t173701)])
theorem t139012_ok : checkTreeNode 11 72 11 [4,1,0,3,10,6,8,0,2,7] [] [] t139012 = true := by
  dsimp only [t139012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173699_ok,t173700_ok,t173701_ok]
  decide +kernel
def t139011 : CertTree := (.conflictDup 1 4 5 7)
theorem t139011_ok : checkTreeNode 11 72 11 [4,1,10,3,0,6,8,0,2,7] [] [] t139011 = true := by
  decide +kernel
def t139010 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139010_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,8,0,2,7] [10] [] t139010 = true := by
  decide +kernel
def t139009 : CertTree := (.advance 3 5 t173698)
theorem t139009_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,0,10,2,7] [] [] t139009 = true := by
  dsimp only [t139009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173698_ok]
  decide +kernel
def t139008 : CertTree := (.advance 3 5 t173697)
theorem t139008_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,10,0,2,7] [] [] t139008 = true := by
  dsimp only [t139008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173697_ok]
  decide +kernel
def t139007 : CertTree := (.conflictDup 1 4 4 6)
theorem t139007_ok : checkTreeNode 11 72 11 [4,1,10,3,8,6,0,0,2,7] [] [] t139007 = true := by
  decide +kernel
def t139006 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139006_ok : checkTreeNode 11 72 11 [4,1,0,3,8,6,0,0,2,7] [10] [] t139006 = true := by
  decide +kernel
def t139005 : CertTree := (.branch false t173693 [(2,t173694),(4,t173695),(6,t173696)])
theorem t139005_ok : checkTreeNode 11 72 11 [4,1,0,3,0,6,0,7,2,8] [] [] t139005 = true := by
  dsimp only [t139005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173693_ok,t173694_ok,t173695_ok,t173696_ok]
  decide +kernel
def t100127 : CertTree := (.branch false t139050 [(2,t139051),(4,t139052),(5,t139053),(6,t139054)])
theorem t100127_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,0,7,2,6] [] [] t100127 = true := by
  dsimp only [t100127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139050_ok,t139051_ok,t139052_ok,t139053_ok,t139054_ok]
  decide +kernel
def t100126 : CertTree := (.branch false t139046 [(2,t139047),(4,t139048),(5,t139049)])
theorem t100126_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,7,9,2,6] [] [] t100126 = true := by
  dsimp only [t100126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139046_ok,t139047_ok,t139048_ok,t139049_ok]
  decide +kernel
def t100125 : CertTree := (.branch false t139042 [(2,t139043),(4,t139044),(7,t139045)])
theorem t100125_ok : checkTreeNode 11 72 10 [4,1,0,3,0,9,7,0,2,6] [] [] t100125 = true := by
  dsimp only [t100125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139042_ok,t139043_ok,t139044_ok,t139045_ok]
  decide +kernel
def t100124 : CertTree := (.branch false t139038 [(2,t139039),(5,t139040),(7,t139041)])
theorem t100124_ok : checkTreeNode 11 72 10 [4,1,0,3,9,0,7,0,2,6] [] [] t100124 = true := by
  dsimp only [t100124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139038_ok,t139039_ok,t139040_ok,t139041_ok]
  decide +kernel
def t100123 : CertTree := (.dual 5 [(1,p 0x54941c79a2948),(2,p 0x1a294a)] [])
theorem t100123_ok : checkTreeNode 11 72 10 [4,1,9,3,0,0,7,0,2,6] [] [] t100123 = true := by
  decide +kernel
def t100122 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100122_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,7,0,2,6] [9] [] t100122 = true := by
  decide +kernel
def t100121 : CertTree := (.branch false t139034 [(2,t139035),(4,t139036),(6,t139037)])
theorem t100121_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,0,9,2,6] [] [] t100121 = true := by
  dsimp only [t100121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139034_ok,t139035_ok,t139036_ok,t139037_ok]
  decide +kernel
def t100120 : CertTree := (.branch false t139030 [(2,t139031),(4,t139032),(7,t139033)])
theorem t100120_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,9,0,2,6] [] [] t100120 = true := by
  dsimp only [t100120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139030_ok,t139031_ok,t139032_ok,t139033_ok]
  decide +kernel
def t100119 : CertTree := (.branch false t139026 [(2,t139027),(6,t139028),(7,t139029)])
theorem t100119_ok : checkTreeNode 11 72 10 [4,1,0,3,9,7,0,0,2,6] [] [] t100119 = true := by
  dsimp only [t100119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139026_ok,t139027_ok,t139028_ok,t139029_ok]
  decide +kernel
def t100118 : CertTree := (.dual 2 [(2,p 0x44739c294a)] [])
theorem t100118_ok : checkTreeNode 11 72 10 [4,1,9,3,0,7,0,0,2,6] [] [] t100118 = true := by
  decide +kernel
def t100117 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100117_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,0,0,2,6] [9] [] t100117 = true := by
  decide +kernel
def t100116 : CertTree := (.dual 10000 [(1111,p 0x133c631431882c518828c2),(5556,p 0x1e318c)] [])
theorem t100116_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,0,9,2,6] [] [] t100116 = true := by
  decide +kernel
def t100115 : CertTree := (.advance 3 5 t139025)
theorem t100115_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,9,0,2,6] [] [] t100115 = true := by
  dsimp only [t100115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139025_ok]
  decide +kernel
def t100114 : CertTree := (.advance 3 5 t139024)
theorem t100114_ok : checkTreeNode 11 72 10 [4,1,0,3,7,9,0,0,2,6] [] [] t100114 = true := by
  dsimp only [t100114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139024_ok]
  decide +kernel
def t100113 : CertTree := (.conflictDup 1 3 3 5)
theorem t100113_ok : checkTreeNode 11 72 10 [4,1,9,3,7,0,0,0,2,6] [] [] t100113 = true := by
  decide +kernel
def t100112 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100112_ok : checkTreeNode 11 72 10 [4,1,0,3,7,0,0,0,2,6] [9] [] t100112 = true := by
  decide +kernel
def t100111 : CertTree := (.advance 7 9 t139023)
theorem t100111_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,6,8,2,7] [] [] t100111 = true := by
  dsimp only [t100111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139023_ok]
  decide +kernel
def t100110 : CertTree := (.branch false t139019 [(2,t139020),(4,t139021),(7,t139022)])
theorem t100110_ok : checkTreeNode 11 72 10 [4,1,0,3,0,8,6,0,2,7] [] [] t100110 = true := by
  dsimp only [t100110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139019_ok,t139020_ok,t139021_ok,t139022_ok]
  decide +kernel
def t100109 : CertTree := (.branch false t139015 [(2,t139016),(5,t139017),(7,t139018)])
theorem t100109_ok : checkTreeNode 11 72 10 [4,1,0,3,8,0,6,0,2,7] [] [] t100109 = true := by
  dsimp only [t100109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139015_ok,t139016_ok,t139017_ok,t139018_ok]
  decide +kernel
def t100108 : CertTree := (.advance 7 9 t139014)
theorem t100108_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,0,8,2,7] [] [] t100108 = true := by
  dsimp only [t100108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139014_ok]
  decide +kernel
def t100107 : CertTree := (.branch false t139010 [(2,t139011),(4,t139012),(7,t139013)])
theorem t100107_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,8,0,2,7] [] [] t100107 = true := by
  dsimp only [t100107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139010_ok,t139011_ok,t139012_ok,t139013_ok]
  decide +kernel
def t100106 : CertTree := (.branch false t139006 [(2,t139007),(6,t139008),(7,t139009)])
theorem t100106_ok : checkTreeNode 11 72 10 [4,1,0,3,8,6,0,0,2,7] [] [] t100106 = true := by
  dsimp only [t100106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139006_ok,t139007_ok,t139008_ok,t139009_ok]
  decide +kernel
def t100105 : CertTree := (.advance 8 10 t139005)
theorem t100105_ok : checkTreeNode 11 72 10 [4,1,0,3,0,6,0,7,2,8] [] [] t100105 = true := by
  dsimp only [t100105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139005_ok]
  decide +kernel
def t61759 : CertTree := (.advance 7 9 t100127)
theorem t61759_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,0,7,2,6] [] [] t61759 = true := by
  dsimp only [t61759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100127_ok]
  decide +kernel
def t61758 : CertTree := (.branch false t100122 [(2,t100123),(4,t100124),(5,t100125),(7,t100126)])
theorem t61758_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,7,0,2,6] [] [] t61758 = true := by
  dsimp only [t61758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100122_ok,t100123_ok,t100124_ok,t100125_ok,t100126_ok]
  decide +kernel
def t61757 : CertTree := (.branch false t100117 [(2,t100118),(4,t100119),(6,t100120),(7,t100121)])
theorem t61757_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,0,0,2,6] [] [] t61757 = true := by
  dsimp only [t61757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100117_ok,t100118_ok,t100119_ok,t100120_ok,t100121_ok]
  decide +kernel
def t61756 : CertTree := (.branch false t100112 [(2,t100113),(5,t100114),(6,t100115),(7,t100116)])
theorem t61756_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,0,0,2,6] [] [] t61756 = true := by
  dsimp only [t61756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100112_ok,t100113_ok,t100114_ok,t100115_ok,t100116_ok]
  decide +kernel
def t61755 : CertTree := (.advance 8 10 t100111)
theorem t61755_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,6,8,2,7] [] [] t61755 = true := by
  dsimp only [t61755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100111_ok]
  decide +kernel
def t61754 : CertTree := (.advance 8 10 t100110)
theorem t61754_ok : checkTreeNode 11 72 9 [4,1,0,3,0,8,6,0,2,7] [] [] t61754 = true := by
  dsimp only [t61754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100110_ok]
  decide +kernel
def t61753 : CertTree := (.advance 8 10 t100109)
theorem t61753_ok : checkTreeNode 11 72 9 [4,1,0,3,8,0,6,0,2,7] [] [] t61753 = true := by
  dsimp only [t61753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100109_ok]
  decide +kernel
def t61752 : CertTree := (.conflictDup 1 3 8 10)
theorem t61752_ok : checkTreeNode 11 72 9 [4,1,8,3,0,0,6,0,2,7] [] [] t61752 = true := by
  decide +kernel
def t61751 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t61751_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,6,0,2,7] [8] [] t61751 = true := by
  decide +kernel
def t61750 : CertTree := (.advance 8 10 t100108)
theorem t61750_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,0,8,2,7] [] [] t61750 = true := by
  dsimp only [t61750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100108_ok]
  decide +kernel
def t61749 : CertTree := (.advance 8 10 t100107)
theorem t61749_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,8,0,2,7] [] [] t61749 = true := by
  dsimp only [t61749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100107_ok]
  decide +kernel
def t61748 : CertTree := (.advance 8 10 t100106)
theorem t61748_ok : checkTreeNode 11 72 9 [4,1,0,3,8,6,0,0,2,7] [] [] t61748 = true := by
  dsimp only [t61748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100106_ok]
  decide +kernel
def t61747 : CertTree := (.conflictDup 1 3 8 10)
theorem t61747_ok : checkTreeNode 11 72 9 [4,1,8,3,0,6,0,0,2,7] [] [] t61747 = true := by
  decide +kernel
def t61746 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61746_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,0,0,2,7] [8] [] t61746 = true := by
  decide +kernel
def t61745 : CertTree := (.advance 7 9 t100105)
theorem t61745_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,0,7,2,8] [] [] t61745 = true := by
  dsimp only [t61745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100105_ok]
  decide +kernel
def t61744 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61744_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,8,7,2,0] [] [] t61744 = true := by
  decide +kernel
def t61743 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a94730939439c834618830c2),(5834,p 0x5294)] [])
theorem t61743_ok : checkTreeNode 11 72 9 [4,1,0,3,8,6,0,7,2,0] [] [] t61743 = true := by
  decide +kernel
def t61742 : CertTree := (.conflictDup 1 3 7 9)
theorem t61742_ok : checkTreeNode 11 72 9 [4,1,8,3,0,6,0,7,2,0] [] [] t61742 = true := by
  decide +kernel
def t61741 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t61741_ok : checkTreeNode 11 72 9 [4,1,0,3,0,6,0,7,2,0] [8] [] t61741 = true := by
  decide +kernel
def t61740 : CertTree := (.conflictDup 3 5 8 10)
theorem t61740_ok : checkTreeNode 11 72 9 [4,1,0,3,7,6,0,0,2,8] [] [] t61740 = true := by
  decide +kernel
def t61739 : CertTree := (.conflictDup 3 5 7 9)
theorem t61739_ok : checkTreeNode 11 72 9 [4,1,0,3,7,6,0,8,2,0] [] [] t61739 = true := by
  decide +kernel
def t61738 : CertTree := (.dual 23 [(1,p 0xa94a4952907148309414420834618830c2),(1,p 0x54a524a94838a4184a0a34618828c2)] [])
theorem t61738_ok : checkTreeNode 11 72 9 [4,1,0,3,7,6,8,0,2,0] [] [] t61738 = true := by
  decide +kernel
def t61737 : CertTree := (.conflictDup 0 3 4 6)
theorem t61737_ok : checkTreeNode 11 72 9 [4,1,8,3,7,6,0,0,2,0] [] [] t61737 = true := by
  decide +kernel
def t61736 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t61736_ok : checkTreeNode 11 72 9 [4,1,0,3,7,6,0,0,2,0] [8] [] t61736 = true := by
  decide +kernel
def t31494 : CertTree := (.advance 8 10 t61759)
theorem t31494_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,7,2,6] [] [] t31494 = true := by
  dsimp only [t31494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61759_ok]
  decide +kernel
def t31493 : CertTree := (.advance 8 10 t61758)
theorem t31493_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,7,0,2,6] [] [] t31493 = true := by
  dsimp only [t31493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61758_ok]
  decide +kernel
def t31492 : CertTree := (.advance 8 10 t61757)
theorem t31492_ok : checkTreeNode 11 72 8 [4,1,0,3,0,7,0,0,2,6] [] [] t31492 = true := by
  dsimp only [t31492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61757_ok]
  decide +kernel
def t31491 : CertTree := (.advance 8 10 t61756)
theorem t31491_ok : checkTreeNode 11 72 8 [4,1,0,3,7,0,0,0,2,6] [] [] t31491 = true := by
  dsimp only [t31491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61756_ok]
  decide +kernel
def t31490 : CertTree := (.conflictDup 1 3 8 10)
theorem t31490_ok : checkTreeNode 11 72 8 [4,1,7,3,0,0,0,0,2,6] [] [] t31490 = true := by
  decide +kernel
def t31489 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t31489_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,0,2,6] [7] [] t31489 = true := by
  decide +kernel
def t31488 : CertTree := (.branch false t61751 [(2,t61752),(4,t61753),(5,t61754),(7,t61755)])
theorem t31488_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,6,0,2,7] [] [] t31488 = true := by
  dsimp only [t31488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61751_ok,t61752_ok,t61753_ok,t61754_ok,t61755_ok]
  decide +kernel
def t31487 : CertTree := (.dual 8 [(1,p 0x15294914a40a51c99e39482c518820c2)] [])
theorem t31487_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,6,7,2,0] [] [] t31487 = true := by
  decide +kernel
def t31486 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t31486_ok : checkTreeNode 11 72 8 [4,1,0,3,0,7,6,0,2,0] [] [] t31486 = true := by
  decide +kernel
def t31485 : CertTree := (.dual 10000 [(1111,p 0x1529492a520e4c731439882c518828c2),(556,p 0xa94a489420318c),(555,p 0x54a524318c)] [])
theorem t31485_ok : checkTreeNode 11 72 8 [4,1,0,3,7,0,6,0,2,0] [] [] t31485 = true := by
  decide +kernel
def t31484 : CertTree := (.dual 30 [(1,p 0x1529492a520e5511ca40c51852882942),(2,p 0x54a524a9483913c62902946),(2,p 0xa94a48a42079a2948),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31484_ok : checkTreeNode 11 72 8 [4,1,7,3,0,0,6,0,2,0] [] [] t31484 = true := by
  decide +kernel
def t31483 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31483_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,6,0,2,0] [7] [] t31483 = true := by
  decide +kernel
def t31482 : CertTree := (.branch false t61746 [(2,t61747),(4,t61748),(6,t61749),(7,t61750)])
theorem t31482_ok : checkTreeNode 11 72 8 [4,1,0,3,0,6,0,0,2,7] [] [] t31482 = true := by
  dsimp only [t31482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61746_ok,t61747_ok,t61748_ok,t61749_ok,t61750_ok]
  decide +kernel
def t31481 : CertTree := (.branch false t61741 [(2,t61742),(4,t61743),(6,t61744),(9,t61745)])
theorem t31481_ok : checkTreeNode 11 72 8 [4,1,0,3,0,6,0,7,2,0] [] [] t31481 = true := by
  dsimp only [t31481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61741_ok,t61742_ok,t61743_ok,t61744_ok,t61745_ok]
  decide +kernel
def t31480 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t31480_ok : checkTreeNode 11 72 8 [4,1,0,3,0,6,7,0,2,0] [] [] t31480 = true := by
  decide +kernel
def t31479 : CertTree := (.branch false t61736 [(2,t61737),(6,t61738),(7,t61739),(9,t61740)])
theorem t31479_ok : checkTreeNode 11 72 8 [4,1,0,3,7,6,0,0,2,0] [] [] t31479 = true := by
  dsimp only [t31479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61736_ok,t61737_ok,t61738_ok,t61739_ok,t61740_ok]
  decide +kernel
def t31478 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31478_ok : checkTreeNode 11 72 8 [4,1,7,3,0,6,0,0,2,0] [] [] t31478 = true := by
  decide +kernel
def t31477 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t31477_ok : checkTreeNode 11 72 8 [4,1,0,3,0,6,0,0,2,0] [7] [] t31477 = true := by
  decide +kernel
def t31476 : CertTree := (.conflictDup 3 5 8 10)
theorem t31476_ok : checkTreeNode 11 72 8 [4,1,0,3,6,0,0,0,2,7] [] [] t31476 = true := by
  decide +kernel
def t31475 : CertTree := (.conflictDup 3 5 7 9)
theorem t31475_ok : checkTreeNode 11 72 8 [4,1,0,3,6,0,0,7,2,0] [] [] t31475 = true := by
  decide +kernel
def t31474 : CertTree := (.dual 9 [(1,p 0x1529492a520e44731439882c518828c2),(1,p 0xa94a489420318c),(1,p 0x54a524318c)] [])
theorem t31474_ok : checkTreeNode 11 72 8 [4,1,0,3,6,0,7,0,2,0] [] [] t31474 = true := by
  decide +kernel
def t31473 : CertTree := (.dual 10000 [(909,p 0x1529492aa92730739439c834618828c2),(1364,p 0x1529492639ce),(454,p 0x54a52439ce)] [])
theorem t31473_ok : checkTreeNode 11 72 8 [4,1,0,3,6,7,0,0,2,0] [] [] t31473 = true := by
  decide +kernel
def t31472 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t31472_ok : checkTreeNode 11 72 8 [4,1,7,3,6,0,0,0,2,0] [] [] t31472 = true := by
  decide +kernel
def t31471 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t31471_ok : checkTreeNode 11 72 8 [4,1,0,3,6,0,0,0,2,0] [7] [] t31471 = true := by
  decide +kernel
def t13227 : CertTree := (.branch false t31489 [(2,t31490),(4,t31491),(5,t31492),(6,t31493),(7,t31494)])
theorem t13227_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,0,0,2,6] [] [] t13227 = true := by
  dsimp only [t13227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31489_ok,t31490_ok,t31491_ok,t31492_ok,t31493_ok,t31494_ok]
  decide +kernel
def t13226 : CertTree := (.dual 10002 [(417,p 0x2a529229482699a314824418820c2),(1250,p 0x2a529229482679a314824418820c2),(833,p 0x1529491e6962948),(1667,p 0x54a52479a294a)] [])
theorem t13226_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,0,6,2,0] [] [] t13226 = true := by
  decide +kernel
def t13225 : CertTree := (.branch false t31483 [(2,t31484),(4,t31485),(5,t31486),(7,t31487),(9,t31488)])
theorem t13225_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,6,0,2,0] [] [] t13225 = true := by
  dsimp only [t13225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31483_ok,t31484_ok,t31485_ok,t31486_ok,t31487_ok,t31488_ok]
  decide +kernel
def t13224 : CertTree := (.branch false t31477 [(2,t31478),(4,t31479),(6,t31480),(7,t31481),(9,t31482)])
theorem t13224_ok : checkTreeNode 11 72 7 [4,1,0,3,0,6,0,0,2,0] [] [] t13224 = true := by
  dsimp only [t13224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31477_ok,t31478_ok,t31479_ok,t31480_ok,t31481_ok,t31482_ok]
  decide +kernel
def t13223 : CertTree := (.branch false t31471 [(2,t31472),(5,t31473),(6,t31474),(7,t31475),(9,t31476)])
theorem t13223_ok : checkTreeNode 11 72 7 [4,1,0,3,6,0,0,0,2,0] [] [] t13223 = true := by
  dsimp only [t13223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31471_ok,t31472_ok,t31473_ok,t31474_ok,t31475_ok,t31476_ok]
  decide +kernel
def t13222 : CertTree := (.dual 30 [(1,p 0x2a52925555511ca40c51852882942),(2,p 0xa94a4955513c62902946),(2,p 0x54a524a9e79a2948),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t13222_ok : checkTreeNode 11 72 7 [4,1,6,3,0,0,0,0,2,0] [] [] t13222 = true := by
  decide +kernel
def t13221 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t13221_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,0,0,2,0] [6] [] t13221 = true := by
  decide +kernel
def t4252 : CertTree := (.branch false t13221 [(2,t13222),(4,t13223),(5,t13224),(6,t13225),(7,t13226),(9,t13227)])
theorem t4252_ok : checkTreeNode 11 72 6 [4,1,0,3,0,0,0,0,2,0] [] [] t4252 = true := by
  dsimp only [t4252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13221_ok,t13222_ok,t13223_ok,t13224_ok,t13225_ok,t13226_ok,t13227_ok]
  decide +kernel
def t1049 : CertTree := (.dual 9999 [(135,p 0x54a524aaaa92628931068c310b),(946,p 0x54a524aaa78e628731058a310b),(1284,p 0x1529492678c6305),(203,p 0x54a52478c6305),(810,p 0x1529490c6305)] [])
theorem t1049_ok : checkTreeNode 11 72 5 [0,1,0,3,4,0,0,0,2,0] [] [] t1049 = true := by
  decide +kernel
def t1048 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394818a30a510b),(2,p 0x2a529255544f18a40a5189),(2,p 0x1529492a79e68a5207),(1,p 0x1529491e68a5285),(9,p 0x14a503)] [])
theorem t1048_ok : checkTreeNode 11 72 5 [0,1,4,3,0,0,0,0,2,0] [] [] t1048 = true := by
  decide +kernel
def t1047 : CertTree := (.advance 0 2 t4252)
theorem t1047_ok : checkTreeNode 11 72 5 [4,1,0,3,0,0,0,0,2,0] [] [] t1047 = true := by
  dsimp only [t1047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4252_ok]
  decide +kernel
end Pure11L72
