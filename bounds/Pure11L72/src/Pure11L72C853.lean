import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230500 : CertTree := (.conflictDup 4 7 7 10)
theorem t230500_ok : checkTreeNode 11 72 19 [8,1,11,4,10,7,6,18,2,3] [] [] t230500 = true := by
  decide +kernel
def t230499 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230499_ok : checkTreeNode 11 72 19 [8,1,11,4,10,7,6,0,2,3] [18] [] t230499 = true := by
  decide +kernel
def t230184 : CertTree := (.branch false t230499 [(7,t230500)])
theorem t230184_ok : checkTreeNode 11 72 18 [8,1,11,4,10,7,6,0,2,3] [] [] t230184 = true := by
  dsimp only [t230184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230499_ok,t230500_ok]
  decide +kernel
def t229491 : CertTree := (.advance 4 6 t230184)
theorem t229491_ok : checkTreeNode 11 72 17 [8,1,11,4,10,7,6,0,2,3] [] [] t229491 = true := by
  dsimp only [t229491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230184_ok]
  decide +kernel
def t227720 : CertTree := (.conflictDup 2 5 5 10)
theorem t227720_ok : checkTreeNode 11 72 16 [6,1,15,13,4,8,10,9,2,3] [] [] t227720 = true := by
  decide +kernel
def t227719 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227719_ok : checkTreeNode 11 72 16 [6,1,0,13,4,8,10,9,2,3] [15] [] t227719 = true := by
  decide +kernel
def t227718 : CertTree := (.conflictDup 1 4 6 10)
theorem t227718_ok : checkTreeNode 11 72 16 [6,1,15,8,4,13,10,9,2,3] [] [] t227718 = true := by
  decide +kernel
def t227717 : CertTree := (.dual 7 [(1,p 0x2c518818c2)] [])
theorem t227717_ok : checkTreeNode 11 72 16 [6,1,0,8,4,13,10,9,2,3] [15] [] t227717 = true := by
  decide +kernel
def t227716 : CertTree := (.advance 1 4 t229491)
theorem t227716_ok : checkTreeNode 11 72 16 [8,1,11,4,10,7,6,0,2,3] [] [] t227716 = true := by
  dsimp only [t227716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229491_ok]
  decide +kernel
def t224367 : CertTree := (.branch false t227719 [(2,t227720)])
theorem t224367_ok : checkTreeNode 11 72 15 [6,1,0,13,4,8,10,9,2,3] [] [] t224367 = true := by
  dsimp only [t224367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227719_ok,t227720_ok]
  decide +kernel
def t224366 : CertTree := (.conflictDup 3 5 7 10)
theorem t224366_ok : checkTreeNode 11 72 15 [6,1,9,14,4,8,11,13,2,3] [] [] t224366 = true := by
  decide +kernel
def t224365 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224365_ok : checkTreeNode 11 72 15 [6,1,9,0,4,8,11,13,2,3] [14] [] t224365 = true := by
  decide +kernel
def t224364 : CertTree := (.branch false t227717 [(2,t227718)])
theorem t224364_ok : checkTreeNode 11 72 15 [6,1,0,8,4,13,10,9,2,3] [] [] t224364 = true := by
  dsimp only [t224364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227717_ok,t227718_ok]
  decide +kernel
def t224363 : CertTree := (.advance 2 4 t227716)
theorem t224363_ok : checkTreeNode 11 72 15 [8,1,11,4,10,7,6,0,2,3] [] [] t224363 = true := by
  dsimp only [t224363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227716_ok]
  decide +kernel
def t224362 : CertTree := (.conflictDup 1 3 7 10)
theorem t224362_ok : checkTreeNode 11 72 15 [8,1,14,4,7,13,6,10,2,3] [] [] t224362 = true := by
  decide +kernel
def t224361 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224361_ok : checkTreeNode 11 72 15 [8,1,0,4,7,13,6,10,2,3] [14] [] t224361 = true := by
  decide +kernel
def t224360 : CertTree := (.conflictDup 1 3 7 10)
theorem t224360_ok : checkTreeNode 11 72 15 [7,1,14,4,9,11,6,10,2,3] [] [] t224360 = true := by
  decide +kernel
def t224359 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224359_ok : checkTreeNode 11 72 15 [7,1,0,4,9,11,6,10,2,3] [14] [] t224359 = true := by
  decide +kernel
def t216679 : CertTree := (.conflictDup 3 5 7 10)
theorem t216679_ok : checkTreeNode 11 72 14 [6,1,9,13,4,11,8,12,2,3] [] [] t216679 = true := by
  decide +kernel
def t216678 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t216678_ok : checkTreeNode 11 72 14 [6,1,9,0,4,11,8,12,2,3] [13] [] t216678 = true := by
  decide +kernel
def t216677 : CertTree := (.advance 7 10 t224367)
theorem t216677_ok : checkTreeNode 11 72 14 [6,1,0,13,4,8,10,9,2,3] [] [] t216677 = true := by
  dsimp only [t216677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224367_ok]
  decide +kernel
def t216676 : CertTree := (.conflictDup 1 3 7 10)
theorem t216676_ok : checkTreeNode 11 72 14 [6,1,13,0,4,8,10,9,2,3] [] [] t216676 = true := by
  decide +kernel
def t216675 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216675_ok : checkTreeNode 11 72 14 [6,1,0,0,4,8,10,9,2,3] [13] [] t216675 = true := by
  decide +kernel
def t216674 : CertTree := (.branch false t224365 [(3,t224366)])
theorem t216674_ok : checkTreeNode 11 72 14 [6,1,9,0,4,8,11,13,2,3] [] [] t216674 = true := by
  dsimp only [t216674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224365_ok,t224366_ok]
  decide +kernel
def t216673 : CertTree := (.conflictDup 1 4 4 7)
theorem t216673_ok : checkTreeNode 11 72 14 [6,1,9,13,4,8,11,0,2,3] [] [] t216673 = true := by
  decide +kernel
def t216672 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216672_ok : checkTreeNode 11 72 14 [6,1,9,0,4,8,11,0,2,3] [13] [] t216672 = true := by
  decide +kernel
def t216671 : CertTree := (.advance 7 10 t224364)
theorem t216671_ok : checkTreeNode 11 72 14 [6,1,0,8,4,13,10,9,2,3] [] [] t216671 = true := by
  dsimp only [t216671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224364_ok]
  decide +kernel
def t216670 : CertTree := (.conflictDup 1 3 7 10)
theorem t216670_ok : checkTreeNode 11 72 14 [6,1,13,8,4,0,10,9,2,3] [] [] t216670 = true := by
  decide +kernel
def t216669 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216669_ok : checkTreeNode 11 72 14 [6,1,0,8,4,0,10,9,2,3] [13] [] t216669 = true := by
  decide +kernel
def t216668 : CertTree := (.conflictDup 2 4 7 10)
theorem t216668_ok : checkTreeNode 11 72 14 [6,1,10,8,4,0,9,13,2,3] [] [] t216668 = true := by
  decide +kernel
def t216667 : CertTree := (.conflictDup 2 5 5 7)
theorem t216667_ok : checkTreeNode 11 72 14 [6,1,10,8,4,13,9,0,2,3] [] [] t216667 = true := by
  decide +kernel
def t216666 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t216666_ok : checkTreeNode 11 72 14 [6,1,10,8,4,0,9,0,2,3] [13] [] t216666 = true := by
  decide +kernel
def t216665 : CertTree := (.advance 3 5 t224363)
theorem t216665_ok : checkTreeNode 11 72 14 [8,1,11,4,10,7,6,0,2,3] [] [] t216665 = true := by
  dsimp only [t216665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224363_ok]
  decide +kernel
def t216664 : CertTree := (.branch false t224361 [(2,t224362)])
theorem t216664_ok : checkTreeNode 11 72 14 [8,1,0,4,7,13,6,10,2,3] [] [] t216664 = true := by
  dsimp only [t216664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224361_ok,t224362_ok]
  decide +kernel
def t216663 : CertTree := (.conflictDup 1 4 6 9)
theorem t216663_ok : checkTreeNode 11 72 14 [8,1,13,4,7,0,6,10,2,3] [] [] t216663 = true := by
  decide +kernel
def t216662 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216662_ok : checkTreeNode 11 72 14 [8,1,0,4,7,0,6,10,2,3] [13] [] t216662 = true := by
  decide +kernel
def t216661 : CertTree := (.branch false t224359 [(2,t224360)])
theorem t216661_ok : checkTreeNode 11 72 14 [7,1,0,4,9,11,6,10,2,3] [] [] t216661 = true := by
  dsimp only [t216661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224359_ok,t224360_ok]
  decide +kernel
def t200788 : CertTree := (.conflictDup 0 3 7 10)
theorem t200788_ok : checkTreeNode 11 72 13 [6,1,10,9,4,0,8,12,2,3] [] [] t200788 = true := by
  decide +kernel
def t200787 : CertTree := (.conflictDup 1 4 5 7)
theorem t200787_ok : checkTreeNode 11 72 13 [6,1,10,9,4,12,8,0,2,3] [] [] t200787 = true := by
  decide +kernel
def t200786 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200786_ok : checkTreeNode 11 72 13 [6,1,10,9,4,0,8,0,2,3] [12] [] t200786 = true := by
  decide +kernel
def t200785 : CertTree := (.branch false t216678 [(3,t216679)])
theorem t200785_ok : checkTreeNode 11 72 13 [6,1,9,0,4,11,8,12,2,3] [] [] t200785 = true := by
  dsimp only [t200785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216678_ok,t216679_ok]
  decide +kernel
def t200784 : CertTree := (.conflictDup 0 3 3 5)
theorem t200784_ok : checkTreeNode 11 72 13 [6,1,9,12,4,11,8,0,2,3] [] [] t200784 = true := by
  decide +kernel
def t200783 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200783_ok : checkTreeNode 11 72 13 [6,1,9,0,4,11,8,0,2,3] [12] [] t200783 = true := by
  decide +kernel
def t200782 : CertTree := (.conflictDup 1 5 6 10)
theorem t200782_ok : checkTreeNode 11 72 13 [6,1,9,11,4,0,8,12,2,3] [] [] t200782 = true := by
  decide +kernel
def t200781 : CertTree := (.conflictDup 2 4 5 7)
theorem t200781_ok : checkTreeNode 11 72 13 [6,1,9,11,4,12,8,0,2,3] [] [] t200781 = true := by
  decide +kernel
def t200780 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200780_ok : checkTreeNode 11 72 13 [6,1,9,11,4,0,8,0,2,3] [12] [] t200780 = true := by
  decide +kernel
def t200779 : CertTree := (.branch false t216675 [(2,t216676),(3,t216677)])
theorem t200779_ok : checkTreeNode 11 72 13 [6,1,0,0,4,8,10,9,2,3] [] [] t200779 = true := by
  dsimp only [t200779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216675_ok,t216676_ok,t216677_ok]
  decide +kernel
def t200778 : CertTree := (.branch false t216672 [(3,t216673),(7,t216674)])
theorem t200778_ok : checkTreeNode 11 72 13 [6,1,9,0,4,8,11,0,2,3] [] [] t200778 = true := by
  dsimp only [t200778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216672_ok,t216673_ok,t216674_ok]
  decide +kernel
def t200777 : CertTree := (.branch false t216669 [(2,t216670),(5,t216671)])
theorem t200777_ok : checkTreeNode 11 72 13 [6,1,0,8,4,0,10,9,2,3] [] [] t200777 = true := by
  dsimp only [t200777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216669_ok,t216670_ok,t216671_ok]
  decide +kernel
def t200776 : CertTree := (.branch false t216666 [(5,t216667),(7,t216668)])
theorem t200776_ok : checkTreeNode 11 72 13 [6,1,10,8,4,0,9,0,2,3] [] [] t200776 = true := by
  dsimp only [t200776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216666_ok,t216667_ok,t216668_ok]
  decide +kernel
def t200775 : CertTree := (.conflictDup 4 6 7 9)
theorem t200775_ok : checkTreeNode 11 72 13 [6,1,8,0,4,10,11,12,2,3] [] [] t200775 = true := by
  decide +kernel
def t200774 : CertTree := (.conflictDup 1 4 5 7)
theorem t200774_ok : checkTreeNode 11 72 13 [6,1,8,12,4,10,11,0,2,3] [] [] t200774 = true := by
  decide +kernel
def t200773 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200773_ok : checkTreeNode 11 72 13 [6,1,8,0,4,10,11,0,2,3] [12] [] t200773 = true := by
  decide +kernel
def t200772 : CertTree := (.advance 5 7 t216665)
theorem t200772_ok : checkTreeNode 11 72 13 [8,1,11,4,10,7,6,0,2,3] [] [] t200772 = true := by
  dsimp only [t200772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216665_ok]
  decide +kernel
def t200771 : CertTree := (.conflictDup 2 4 7 9)
theorem t200771_ok : checkTreeNode 11 72 13 [8,1,10,4,0,7,6,12,2,3] [] [] t200771 = true := by
  decide +kernel
def t200770 : CertTree := (.conflictDup 0 3 4 6)
theorem t200770_ok : checkTreeNode 11 72 13 [8,1,10,4,12,7,6,0,2,3] [] [] t200770 = true := by
  decide +kernel
def t200769 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t200769_ok : checkTreeNode 11 72 13 [8,1,10,4,0,7,6,0,2,3] [12] [] t200769 = true := by
  decide +kernel
def t200768 : CertTree := (.branch false t216662 [(2,t216663),(5,t216664)])
theorem t200768_ok : checkTreeNode 11 72 13 [8,1,0,4,7,0,6,10,2,3] [] [] t200768 = true := by
  dsimp only [t200768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216662_ok,t216663_ok,t216664_ok]
  decide +kernel
def t200767 : CertTree := (.conflictDup 4 6 7 10)
theorem t200767_ok : checkTreeNode 11 72 13 [8,1,0,4,7,10,6,12,2,3] [] [] t200767 = true := by
  decide +kernel
def t200766 : CertTree := (.conflictDup 2 4 5 7)
theorem t200766_ok : checkTreeNode 11 72 13 [8,1,12,4,7,10,6,0,2,3] [] [] t200766 = true := by
  decide +kernel
def t200765 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200765_ok : checkTreeNode 11 72 13 [8,1,0,4,7,10,6,0,2,3] [12] [] t200765 = true := by
  decide +kernel
def t200764 : CertTree := (.conflictDup 3 5 5 7)
theorem t200764_ok : checkTreeNode 11 72 13 [7,1,0,4,12,10,6,9,2,3] [] [] t200764 = true := by
  decide +kernel
def t200763 : CertTree := (.conflictDup 0 3 6 10)
theorem t200763_ok : checkTreeNode 11 72 13 [7,1,12,4,0,10,6,9,2,3] [] [] t200763 = true := by
  decide +kernel
def t200762 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200762_ok : checkTreeNode 11 72 13 [7,1,0,4,0,10,6,9,2,3] [12] [] t200762 = true := by
  decide +kernel
def t200761 : CertTree := (.advance 3 5 t216661)
theorem t200761_ok : checkTreeNode 11 72 13 [7,1,0,4,9,11,6,10,2,3] [] [] t200761 = true := by
  dsimp only [t200761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216661_ok]
  decide +kernel
def t174095 : CertTree := (.conflictDup 3 5 7 10)
theorem t174095_ok : checkTreeNode 11 72 12 [6,1,0,11,4,9,8,10,2,3] [] [] t174095 = true := by
  decide +kernel
def t174094 : CertTree := (.conflictDup 1 3 7 9)
theorem t174094_ok : checkTreeNode 11 72 12 [6,1,11,0,4,9,8,10,2,3] [] [] t174094 = true := by
  decide +kernel
def t174093 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t174093_ok : checkTreeNode 11 72 12 [6,1,0,0,4,9,8,10,2,3] [11] [] t174093 = true := by
  decide +kernel
def t174092 : CertTree := (.conflictDup 4 6 7 9)
theorem t174092_ok : checkTreeNode 11 72 12 [6,1,0,10,4,9,8,11,2,3] [] [] t174092 = true := by
  decide +kernel
def t174091 : CertTree := (.conflictDup 2 4 4 7)
theorem t174091_ok : checkTreeNode 11 72 12 [6,1,11,10,4,9,8,0,2,3] [] [] t174091 = true := by
  decide +kernel
def t174090 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174090_ok : checkTreeNode 11 72 12 [6,1,0,10,4,9,8,0,2,3] [11] [] t174090 = true := by
  decide +kernel
def t174089 : CertTree := (.conflictDup 4 6 7 10)
theorem t174089_ok : checkTreeNode 11 72 12 [6,1,0,9,4,11,8,10,2,3] [] [] t174089 = true := by
  decide +kernel
def t174088 : CertTree := (.conflictDup 1 3 7 9)
theorem t174088_ok : checkTreeNode 11 72 12 [6,1,11,9,4,0,8,10,2,3] [] [] t174088 = true := by
  decide +kernel
def t174087 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174087_ok : checkTreeNode 11 72 12 [6,1,0,9,4,0,8,10,2,3] [11] [] t174087 = true := by
  decide +kernel
def t174086 : CertTree := (.conflictDup 3 5 7 9)
theorem t174086_ok : checkTreeNode 11 72 12 [6,1,0,9,4,10,8,11,2,3] [] [] t174086 = true := by
  decide +kernel
def t174085 : CertTree := (.conflictDup 0 3 5 7)
theorem t174085_ok : checkTreeNode 11 72 12 [6,1,11,9,4,10,8,0,2,3] [] [] t174085 = true := by
  decide +kernel
def t174084 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174084_ok : checkTreeNode 11 72 12 [6,1,0,9,4,10,8,0,2,3] [11] [] t174084 = true := by
  decide +kernel
def t174083 : CertTree := (.branch false t200786 [(5,t200787),(7,t200788)])
theorem t174083_ok : checkTreeNode 11 72 12 [6,1,10,9,4,0,8,0,2,3] [] [] t174083 = true := by
  dsimp only [t174083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200786_ok,t200787_ok,t200788_ok]
  decide +kernel
def t174082 : CertTree := (.conflictDup 0 3 7 10)
theorem t174082_ok : checkTreeNode 11 72 12 [6,1,9,0,4,0,8,11,2,3] [] [] t174082 = true := by
  decide +kernel
def t174081 : CertTree := (.branch false t200783 [(3,t200784),(7,t200785)])
theorem t174081_ok : checkTreeNode 11 72 12 [6,1,9,0,4,11,8,0,2,3] [] [] t174081 = true := by
  dsimp only [t174081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200783_ok,t200784_ok,t200785_ok]
  decide +kernel
def t174080 : CertTree := (.branch false t200780 [(5,t200781),(7,t200782)])
theorem t174080_ok : checkTreeNode 11 72 12 [6,1,9,11,4,0,8,0,2,3] [] [] t174080 = true := by
  dsimp only [t174080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200780_ok,t200781_ok,t200782_ok]
  decide +kernel
def t174079 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t174079_ok : checkTreeNode 11 72 12 [6,1,9,0,4,0,8,0,2,3] [11] [] t174079 = true := by
  decide +kernel
def t174078 : CertTree := (.advance 4 6 t200779)
theorem t174078_ok : checkTreeNode 11 72 12 [6,1,0,0,4,8,10,9,2,3] [] [] t174078 = true := by
  dsimp only [t174078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200779_ok]
  decide +kernel
def t174077 : CertTree := (.conflictDup 3 6 6 9)
theorem t174077_ok : checkTreeNode 11 72 12 [6,1,0,10,4,8,9,11,2,3] [] [] t174077 = true := by
  decide +kernel
def t174076 : CertTree := (.conflictDup 2 4 4 7)
theorem t174076_ok : checkTreeNode 11 72 12 [6,1,11,10,4,8,9,0,2,3] [] [] t174076 = true := by
  decide +kernel
def t174075 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174075_ok : checkTreeNode 11 72 12 [6,1,0,10,4,8,9,0,2,3] [11] [] t174075 = true := by
  decide +kernel
def t174074 : CertTree := (.conflictDup 3 5 7 9)
theorem t174074_ok : checkTreeNode 11 72 12 [6,1,0,9,4,8,10,11,2,3] [] [] t174074 = true := by
  decide +kernel
def t174073 : CertTree := (.conflictDup 0 3 5 7)
theorem t174073_ok : checkTreeNode 11 72 12 [6,1,11,9,4,8,10,0,2,3] [] [] t174073 = true := by
  decide +kernel
def t174072 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174072_ok : checkTreeNode 11 72 12 [6,1,0,9,4,8,10,0,2,3] [11] [] t174072 = true := by
  decide +kernel
def t174071 : CertTree := (.conflictDup 0 3 7 10)
theorem t174071_ok : checkTreeNode 11 72 12 [6,1,9,0,4,8,0,11,2,3] [] [] t174071 = true := by
  decide +kernel
def t174070 : CertTree := (.advance 4 6 t200778)
theorem t174070_ok : checkTreeNode 11 72 12 [6,1,9,0,4,8,11,0,2,3] [] [] t174070 = true := by
  dsimp only [t174070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200778_ok]
  decide +kernel
def t174069 : CertTree := (.dual 2 [(1,p 0x2639ce),(1,p 0x39ce)] [])
theorem t174069_ok : checkTreeNode 11 72 12 [6,1,9,11,4,8,0,0,2,3] [] [] t174069 = true := by
  decide +kernel
def t174068 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t174068_ok : checkTreeNode 11 72 12 [6,1,9,0,4,8,0,0,2,3] [11] [] t174068 = true := by
  decide +kernel
def t174067 : CertTree := (.advance 3 5 t200777)
theorem t174067_ok : checkTreeNode 11 72 12 [6,1,0,8,4,0,10,9,2,3] [] [] t174067 = true := by
  dsimp only [t174067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200777_ok]
  decide +kernel
def t174066 : CertTree := (.conflictDup 3 6 6 9)
theorem t174066_ok : checkTreeNode 11 72 12 [6,1,0,8,4,10,9,11,2,3] [] [] t174066 = true := by
  decide +kernel
def t174065 : CertTree := (.conflictDup 2 4 5 7)
theorem t174065_ok : checkTreeNode 11 72 12 [6,1,11,8,4,10,9,0,2,3] [] [] t174065 = true := by
  decide +kernel
def t174064 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174064_ok : checkTreeNode 11 72 12 [6,1,0,8,4,10,9,0,2,3] [11] [] t174064 = true := by
  decide +kernel
def t174063 : CertTree := (.advance 3 5 t200776)
theorem t174063_ok : checkTreeNode 11 72 12 [6,1,10,8,4,0,9,0,2,3] [] [] t174063 = true := by
  dsimp only [t174063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200776_ok]
  decide +kernel
def t174062 : CertTree := (.conflictDup 4 6 7 9)
theorem t174062_ok : checkTreeNode 11 72 12 [6,1,0,8,4,9,10,11,2,3] [] [] t174062 = true := by
  decide +kernel
def t174061 : CertTree := (.conflictDup 2 4 5 7)
theorem t174061_ok : checkTreeNode 11 72 12 [6,1,11,8,4,9,10,0,2,3] [] [] t174061 = true := by
  decide +kernel
def t174060 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174060_ok : checkTreeNode 11 72 12 [6,1,0,8,4,9,10,0,2,3] [11] [] t174060 = true := by
  decide +kernel
def t174059 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t174059_ok : checkTreeNode 11 72 12 [6,1,8,0,4,0,10,11,2,3] [] [] t174059 = true := by
  decide +kernel
def t174058 : CertTree := (.conflictDup 0 3 4 6)
theorem t174058_ok : checkTreeNode 11 72 12 [6,1,8,0,4,11,10,0,2,3] [] [] t174058 = true := by
  decide +kernel
def t174057 : CertTree := (.conflictDup 0 3 3 5)
theorem t174057_ok : checkTreeNode 11 72 12 [6,1,8,11,4,0,10,0,2,3] [] [] t174057 = true := by
  decide +kernel
def t174056 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t174056_ok : checkTreeNode 11 72 12 [6,1,8,0,4,0,10,0,2,3] [11] [] t174056 = true := by
  decide +kernel
def t174055 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t174055_ok : checkTreeNode 11 72 12 [6,1,8,0,4,10,0,11,2,3] [] [] t174055 = true := by
  decide +kernel
def t174054 : CertTree := (.branch false t200773 [(3,t200774),(7,t200775)])
theorem t174054_ok : checkTreeNode 11 72 12 [6,1,8,0,4,10,11,0,2,3] [] [] t174054 = true := by
  dsimp only [t174054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200773_ok,t200774_ok,t200775_ok]
  decide +kernel
def t174053 : CertTree := (.conflictDup 0 3 3 5)
theorem t174053_ok : checkTreeNode 11 72 12 [6,1,8,11,4,10,0,0,2,3] [] [] t174053 = true := by
  decide +kernel
def t174052 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t174052_ok : checkTreeNode 11 72 12 [6,1,8,0,4,10,0,0,2,3] [11] [] t174052 = true := by
  decide +kernel
def t174051 : CertTree := (.conflictDup 5 7 7 9)
theorem t174051_ok : checkTreeNode 11 72 12 [8,1,0,4,10,7,6,11,2,3] [] [] t174051 = true := by
  decide +kernel
def t174050 : CertTree := (.advance 1 3 t200772)
theorem t174050_ok : checkTreeNode 11 72 12 [8,1,11,4,10,7,6,0,2,3] [] [] t174050 = true := by
  dsimp only [t174050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200772_ok]
  decide +kernel
def t174049 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174049_ok : checkTreeNode 11 72 12 [8,1,0,4,10,7,6,0,2,3] [11] [] t174049 = true := by
  decide +kernel
def t174048 : CertTree := (.branch false t200769 [(4,t200770),(7,t200771)])
theorem t174048_ok : checkTreeNode 11 72 12 [8,1,10,4,0,7,6,0,2,3] [] [] t174048 = true := by
  dsimp only [t174048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200769_ok,t200770_ok,t200771_ok]
  decide +kernel
def t174047 : CertTree := (.advance 7 9 t200768)
theorem t174047_ok : checkTreeNode 11 72 12 [8,1,0,4,7,0,6,10,2,3] [] [] t174047 = true := by
  dsimp only [t174047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200768_ok]
  decide +kernel
def t174046 : CertTree := (.branch false t200765 [(2,t200766),(7,t200767)])
theorem t174046_ok : checkTreeNode 11 72 12 [8,1,0,4,7,10,6,0,2,3] [] [] t174046 = true := by
  dsimp only [t174046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200765_ok,t200766_ok,t200767_ok]
  decide +kernel
def t174045 : CertTree := (.branch false t200762 [(2,t200763),(4,t200764)])
theorem t174045_ok : checkTreeNode 11 72 12 [7,1,0,4,0,10,6,9,2,3] [] [] t174045 = true := by
  dsimp only [t174045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200762_ok,t200763_ok,t200764_ok]
  decide +kernel
def t174044 : CertTree := (.conflictDup 4 6 6 9)
theorem t174044_ok : checkTreeNode 11 72 12 [7,1,0,4,10,9,6,11,2,3] [] [] t174044 = true := by
  decide +kernel
def t174043 : CertTree := (.conflictDup 2 4 5 7)
theorem t174043_ok : checkTreeNode 11 72 12 [7,1,11,4,10,9,6,0,2,3] [] [] t174043 = true := by
  decide +kernel
def t174042 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174042_ok : checkTreeNode 11 72 12 [7,1,0,4,10,9,6,0,2,3] [11] [] t174042 = true := by
  decide +kernel
def t174041 : CertTree := (.advance 7 9 t200761)
theorem t174041_ok : checkTreeNode 11 72 12 [7,1,0,4,9,11,6,10,2,3] [] [] t174041 = true := by
  dsimp only [t174041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200761_ok]
  decide +kernel
def t174040 : CertTree := (.conflictDup 2 4 7 10)
theorem t174040_ok : checkTreeNode 11 72 12 [7,1,11,4,9,0,6,10,2,3] [] [] t174040 = true := by
  decide +kernel
def t174039 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174039_ok : checkTreeNode 11 72 12 [7,1,0,4,9,0,6,10,2,3] [11] [] t174039 = true := by
  decide +kernel
def t174038 : CertTree := (.conflictDup 5 7 7 10)
theorem t174038_ok : checkTreeNode 11 72 12 [7,1,0,4,9,10,6,11,2,3] [] [] t174038 = true := by
  decide +kernel
def t174037 : CertTree := (.conflictDup 1 4 5 7)
theorem t174037_ok : checkTreeNode 11 72 12 [7,1,11,4,9,10,6,0,2,3] [] [] t174037 = true := by
  decide +kernel
def t174036 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t174036_ok : checkTreeNode 11 72 12 [7,1,0,4,9,10,6,0,2,3] [11] [] t174036 = true := by
  decide +kernel
def t139373 : CertTree := (.conflictDup 4 6 7 10)
theorem t139373_ok : checkTreeNode 11 72 11 [6,1,0,0,4,10,8,9,2,3] [] [] t139373 = true := by
  decide +kernel
def t139372 : CertTree := (.conflictDup 3 5 7 10)
theorem t139372_ok : checkTreeNode 11 72 11 [6,1,0,10,4,0,8,9,2,3] [] [] t139372 = true := by
  decide +kernel
def t139371 : CertTree := (.conflictDup 1 3 7 9)
theorem t139371_ok : checkTreeNode 11 72 11 [6,1,10,0,4,0,8,9,2,3] [] [] t139371 = true := by
  decide +kernel
def t139370 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139370_ok : checkTreeNode 11 72 11 [6,1,0,0,4,0,8,9,2,3] [10] [] t139370 = true := by
  decide +kernel
def t139369 : CertTree := (.branch false t174093 [(2,t174094),(3,t174095)])
theorem t139369_ok : checkTreeNode 11 72 11 [6,1,0,0,4,9,8,10,2,3] [] [] t139369 = true := by
  dsimp only [t139369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174093_ok,t174094_ok,t174095_ok]
  decide +kernel
def t139368 : CertTree := (.branch false t174090 [(2,t174091),(7,t174092)])
theorem t139368_ok : checkTreeNode 11 72 11 [6,1,0,10,4,9,8,0,2,3] [] [] t139368 = true := by
  dsimp only [t139368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174090_ok,t174091_ok,t174092_ok]
  decide +kernel
def t139367 : CertTree := (.conflictDup 0 3 5 7)
theorem t139367_ok : checkTreeNode 11 72 11 [6,1,10,0,4,9,8,0,2,3] [] [] t139367 = true := by
  decide +kernel
def t139366 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139366_ok : checkTreeNode 11 72 11 [6,1,0,0,4,9,8,0,2,3] [10] [] t139366 = true := by
  decide +kernel
def t139365 : CertTree := (.branch false t174087 [(2,t174088),(5,t174089)])
theorem t139365_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,8,10,2,3] [] [] t139365 = true := by
  dsimp only [t139365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174087_ok,t174088_ok,t174089_ok]
  decide +kernel
def t139364 : CertTree := (.branch false t174084 [(2,t174085),(7,t174086)])
theorem t139364_ok : checkTreeNode 11 72 11 [6,1,0,9,4,10,8,0,2,3] [] [] t139364 = true := by
  dsimp only [t139364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174084_ok,t174085_ok,t174086_ok]
  decide +kernel
def t139363 : CertTree := (.advance 1 3 t174083)
theorem t139363_ok : checkTreeNode 11 72 11 [6,1,10,9,4,0,8,0,2,3] [] [] t139363 = true := by
  dsimp only [t139363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174083_ok]
  decide +kernel
def t139362 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139362_ok : checkTreeNode 11 72 11 [6,1,0,9,4,0,8,0,2,3] [10] [] t139362 = true := by
  decide +kernel
def t139361 : CertTree := (.branch false t174079 [(3,t174080),(5,t174081),(7,t174082)])
theorem t139361_ok : checkTreeNode 11 72 11 [6,1,9,0,4,0,8,0,2,3] [] [] t139361 = true := by
  dsimp only [t139361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174079_ok,t174080_ok,t174081_ok,t174082_ok]
  decide +kernel
def t139360 : CertTree := (.advance 7 9 t174078)
theorem t139360_ok : checkTreeNode 11 72 11 [6,1,0,0,4,8,10,9,2,3] [] [] t139360 = true := by
  dsimp only [t139360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174078_ok]
  decide +kernel
def t139359 : CertTree := (.conflictDup 3 5 7 10)
theorem t139359_ok : checkTreeNode 11 72 11 [6,1,0,10,4,8,0,9,2,3] [] [] t139359 = true := by
  decide +kernel
def t139358 : CertTree := (.conflictDup 1 3 7 9)
theorem t139358_ok : checkTreeNode 11 72 11 [6,1,10,0,4,8,0,9,2,3] [] [] t139358 = true := by
  decide +kernel
def t139357 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139357_ok : checkTreeNode 11 72 11 [6,1,0,0,4,8,0,9,2,3] [10] [] t139357 = true := by
  decide +kernel
def t139356 : CertTree := (.conflictDup 4 6 7 9)
theorem t139356_ok : checkTreeNode 11 72 11 [6,1,0,0,4,8,9,10,2,3] [] [] t139356 = true := by
  decide +kernel
def t139355 : CertTree := (.branch false t174075 [(2,t174076),(7,t174077)])
theorem t139355_ok : checkTreeNode 11 72 11 [6,1,0,10,4,8,9,0,2,3] [] [] t139355 = true := by
  dsimp only [t139355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174075_ok,t174076_ok,t174077_ok]
  decide +kernel
def t139354 : CertTree := (.conflictDup 0 3 5 7)
theorem t139354_ok : checkTreeNode 11 72 11 [6,1,10,0,4,8,9,0,2,3] [] [] t139354 = true := by
  decide +kernel
def t139353 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t139353_ok : checkTreeNode 11 72 11 [6,1,0,0,4,8,9,0,2,3] [10] [] t139353 = true := by
  decide +kernel
def t139352 : CertTree := (.conflictDup 4 6 7 9)
theorem t139352_ok : checkTreeNode 11 72 11 [6,1,0,9,4,8,0,10,2,3] [] [] t139352 = true := by
  decide +kernel
def t139351 : CertTree := (.branch false t174072 [(2,t174073),(7,t174074)])
theorem t139351_ok : checkTreeNode 11 72 11 [6,1,0,9,4,8,10,0,2,3] [] [] t139351 = true := by
  dsimp only [t139351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174072_ok,t174073_ok,t174074_ok]
  decide +kernel
def t139350 : CertTree := (.dual 2 [(2,p 0x2239ce)] [])
theorem t139350_ok : checkTreeNode 11 72 11 [6,1,10,9,4,8,0,0,2,3] [] [] t139350 = true := by
  decide +kernel
def t139349 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139349_ok : checkTreeNode 11 72 11 [6,1,0,9,4,8,0,0,2,3] [10] [] t139349 = true := by
  decide +kernel
def t139348 : CertTree := (.branch false t174068 [(3,t174069),(6,t174070),(7,t174071)])
theorem t139348_ok : checkTreeNode 11 72 11 [6,1,9,0,4,8,0,0,2,3] [] [] t139348 = true := by
  dsimp only [t139348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174068_ok,t174069_ok,t174070_ok,t174071_ok]
  decide +kernel
def t139347 : CertTree := (.advance 7 9 t174067)
theorem t139347_ok : checkTreeNode 11 72 11 [6,1,0,8,4,0,10,9,2,3] [] [] t139347 = true := by
  dsimp only [t139347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174067_ok]
  decide +kernel
def t139346 : CertTree := (.conflictDup 4 6 7 10)
theorem t139346_ok : checkTreeNode 11 72 11 [6,1,0,8,4,10,0,9,2,3] [] [] t139346 = true := by
  decide +kernel
def t139345 : CertTree := (.conflictDup 1 3 7 9)
theorem t139345_ok : checkTreeNode 11 72 11 [6,1,10,8,4,0,0,9,2,3] [] [] t139345 = true := by
  decide +kernel
def t139344 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t139344_ok : checkTreeNode 11 72 11 [6,1,0,8,4,0,0,9,2,3] [10] [] t139344 = true := by
  decide +kernel
def t139343 : CertTree := (.conflictDup 3 5 7 9)
theorem t139343_ok : checkTreeNode 11 72 11 [6,1,0,8,4,0,9,10,2,3] [] [] t139343 = true := by
  decide +kernel
def t139342 : CertTree := (.branch false t174064 [(2,t174065),(7,t174066)])
theorem t139342_ok : checkTreeNode 11 72 11 [6,1,0,8,4,10,9,0,2,3] [] [] t139342 = true := by
  dsimp only [t139342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174064_ok,t174065_ok,t174066_ok]
  decide +kernel
def t139341 : CertTree := (.advance 1 3 t174063)
theorem t139341_ok : checkTreeNode 11 72 11 [6,1,10,8,4,0,9,0,2,3] [] [] t139341 = true := by
  dsimp only [t139341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174063_ok]
  decide +kernel
def t139340 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139340_ok : checkTreeNode 11 72 11 [6,1,0,8,4,0,9,0,2,3] [10] [] t139340 = true := by
  decide +kernel
def t139339 : CertTree := (.conflictDup 3 5 7 9)
theorem t139339_ok : checkTreeNode 11 72 11 [6,1,0,8,4,9,0,10,2,3] [] [] t139339 = true := by
  decide +kernel
def t139338 : CertTree := (.branch false t174060 [(2,t174061),(7,t174062)])
theorem t139338_ok : checkTreeNode 11 72 11 [6,1,0,8,4,9,10,0,2,3] [] [] t139338 = true := by
  dsimp only [t139338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174060_ok,t174061_ok,t174062_ok]
  decide +kernel
def t139337 : CertTree := (.dual 10000 [(3333,p 0xa9e39cc),(3334,p 0x39ce)] [])
theorem t139337_ok : checkTreeNode 11 72 11 [6,1,10,8,4,9,0,0,2,3] [] [] t139337 = true := by
  decide +kernel
def t139336 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t139336_ok : checkTreeNode 11 72 11 [6,1,0,8,4,9,0,0,2,3] [10] [] t139336 = true := by
  decide +kernel
def t139335 : CertTree := (.conflictDup 0 3 7 10)
theorem t139335_ok : checkTreeNode 11 72 11 [6,1,8,0,4,0,0,10,2,3] [] [] t139335 = true := by
  decide +kernel
def t139334 : CertTree := (.branch false t174056 [(3,t174057),(5,t174058),(7,t174059)])
theorem t139334_ok : checkTreeNode 11 72 11 [6,1,8,0,4,0,10,0,2,3] [] [] t139334 = true := by
  dsimp only [t139334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174056_ok,t174057_ok,t174058_ok,t174059_ok]
  decide +kernel
def t139333 : CertTree := (.branch false t174052 [(3,t174053),(6,t174054),(7,t174055)])
theorem t139333_ok : checkTreeNode 11 72 11 [6,1,8,0,4,10,0,0,2,3] [] [] t139333 = true := by
  dsimp only [t139333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174052_ok,t174053_ok,t174054_ok,t174055_ok]
  decide +kernel
def t139332 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c)] [])
theorem t139332_ok : checkTreeNode 11 72 11 [6,1,8,10,4,0,0,0,2,3] [] [] t139332 = true := by
  decide +kernel
def t139331 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t139331_ok : checkTreeNode 11 72 11 [6,1,8,0,4,0,0,0,2,3] [10] [] t139331 = true := by
  decide +kernel
def t139330 : CertTree := (.dual 16 [(1,p 0x1e314824418820c2),(2,p 0x1a314824418818c2)] [])
theorem t139330_ok : checkTreeNode 11 72 11 [8,1,0,4,0,7,6,10,2,3] [] [] t139330 = true := by
  decide +kernel
def t139329 : CertTree := (.branch false t174049 [(2,t174050),(7,t174051)])
theorem t139329_ok : checkTreeNode 11 72 11 [8,1,0,4,10,7,6,0,2,3] [] [] t139329 = true := by
  dsimp only [t139329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174049_ok,t174050_ok,t174051_ok]
  decide +kernel
def t139328 : CertTree := (.advance 1 3 t174048)
theorem t139328_ok : checkTreeNode 11 72 11 [8,1,10,4,0,7,6,0,2,3] [] [] t139328 = true := by
  dsimp only [t139328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174048_ok]
  decide +kernel
def t139327 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139327_ok : checkTreeNode 11 72 11 [8,1,0,4,0,7,6,0,2,3] [10] [] t139327 = true := by
  decide +kernel
def t139326 : CertTree := (.advance 3 5 t174047)
theorem t139326_ok : checkTreeNode 11 72 11 [8,1,0,4,7,0,6,10,2,3] [] [] t139326 = true := by
  dsimp only [t139326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174047_ok]
  decide +kernel
def t139325 : CertTree := (.advance 3 5 t174046)
theorem t139325_ok : checkTreeNode 11 72 11 [8,1,0,4,7,10,6,0,2,3] [] [] t139325 = true := by
  dsimp only [t139325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174046_ok]
  decide +kernel
def t139324 : CertTree := (.conflictDup 1 3 3 5)
theorem t139324_ok : checkTreeNode 11 72 11 [8,1,10,4,7,0,6,0,2,3] [] [] t139324 = true := by
  decide +kernel
def t139323 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139323_ok : checkTreeNode 11 72 11 [8,1,0,4,7,0,6,0,2,3] [10] [] t139323 = true := by
  decide +kernel
def t139322 : CertTree := (.advance 7 9 t174045)
theorem t139322_ok : checkTreeNode 11 72 11 [7,1,0,4,0,10,6,9,2,3] [] [] t139322 = true := by
  dsimp only [t139322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174045_ok]
  decide +kernel
def t139321 : CertTree := (.conflictDup 3 5 7 10)
theorem t139321_ok : checkTreeNode 11 72 11 [7,1,0,4,10,0,6,9,2,3] [] [] t139321 = true := by
  decide +kernel
def t139320 : CertTree := (.conflictDup 2 4 7 10)
theorem t139320_ok : checkTreeNode 11 72 11 [7,1,10,4,0,0,6,9,2,3] [] [] t139320 = true := by
  decide +kernel
def t139319 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t139319_ok : checkTreeNode 11 72 11 [7,1,0,4,0,0,6,9,2,3] [10] [] t139319 = true := by
  decide +kernel
def t139318 : CertTree := (.conflictDup 5 7 7 10)
theorem t139318_ok : checkTreeNode 11 72 11 [7,1,0,4,0,9,6,10,2,3] [] [] t139318 = true := by
  decide +kernel
def t139317 : CertTree := (.branch false t174042 [(2,t174043),(7,t174044)])
theorem t139317_ok : checkTreeNode 11 72 11 [7,1,0,4,10,9,6,0,2,3] [] [] t139317 = true := by
  dsimp only [t139317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174042_ok,t174043_ok,t174044_ok]
  decide +kernel
def t139316 : CertTree := (.conflictDup 1 4 5 7)
theorem t139316_ok : checkTreeNode 11 72 11 [7,1,10,4,0,9,6,0,2,3] [] [] t139316 = true := by
  decide +kernel
def t139315 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t139315_ok : checkTreeNode 11 72 11 [7,1,0,4,0,9,6,0,2,3] [10] [] t139315 = true := by
  decide +kernel
def t139314 : CertTree := (.branch false t174039 [(2,t174040),(5,t174041)])
theorem t139314_ok : checkTreeNode 11 72 11 [7,1,0,4,9,0,6,10,2,3] [] [] t139314 = true := by
  dsimp only [t139314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174039_ok,t174040_ok,t174041_ok]
  decide +kernel
def t139313 : CertTree := (.branch false t174036 [(2,t174037),(7,t174038)])
theorem t139313_ok : checkTreeNode 11 72 11 [7,1,0,4,9,10,6,0,2,3] [] [] t139313 = true := by
  dsimp only [t139313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174036_ok,t174037_ok,t174038_ok]
  decide +kernel
def t139312 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c63143188),(1,p 0x318c)] [])
theorem t139312_ok : checkTreeNode 11 72 11 [7,1,10,4,9,0,6,0,2,3] [] [] t139312 = true := by
  decide +kernel
def t139311 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t139311_ok : checkTreeNode 11 72 11 [7,1,0,4,9,0,6,0,2,3] [10] [] t139311 = true := by
  decide +kernel
def t100296 : CertTree := (.branch false t139370 [(2,t139371),(3,t139372),(5,t139373)])
theorem t100296_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,8,9,2,3] [] [] t100296 = true := by
  dsimp only [t100296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139370_ok,t139371_ok,t139372_ok,t139373_ok]
  decide +kernel
def t100295 : CertTree := (.branch false t139366 [(2,t139367),(3,t139368),(7,t139369)])
theorem t100295_ok : checkTreeNode 11 72 10 [6,1,0,0,4,9,8,0,2,3] [] [] t100295 = true := by
  dsimp only [t100295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139366_ok,t139367_ok,t139368_ok,t139369_ok]
  decide +kernel
def t100294 : CertTree := (.branch false t139362 [(2,t139363),(5,t139364),(7,t139365)])
theorem t100294_ok : checkTreeNode 11 72 10 [6,1,0,9,4,0,8,0,2,3] [] [] t100294 = true := by
  dsimp only [t100294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139362_ok,t139363_ok,t139364_ok,t139365_ok]
  decide +kernel
def t100293 : CertTree := (.advance 1 3 t139361)
theorem t100293_ok : checkTreeNode 11 72 10 [6,1,9,0,4,0,8,0,2,3] [] [] t100293 = true := by
  dsimp only [t100293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139361_ok]
  decide +kernel
def t100292 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t100292_ok : checkTreeNode 11 72 10 [6,1,0,0,4,0,8,0,2,3] [9] [] t100292 = true := by
  decide +kernel
def t100291 : CertTree := (.branch false t139357 [(2,t139358),(3,t139359),(6,t139360)])
theorem t100291_ok : checkTreeNode 11 72 10 [6,1,0,0,4,8,0,9,2,3] [] [] t100291 = true := by
  dsimp only [t100291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139357_ok,t139358_ok,t139359_ok,t139360_ok]
  decide +kernel
def t100290 : CertTree := (.branch false t139353 [(2,t139354),(3,t139355),(7,t139356)])
theorem t100290_ok : checkTreeNode 11 72 10 [6,1,0,0,4,8,9,0,2,3] [] [] t100290 = true := by
  dsimp only [t100290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139353_ok,t139354_ok,t139355_ok,t139356_ok]
  decide +kernel
def t100289 : CertTree := (.branch false t139349 [(2,t139350),(6,t139351),(7,t139352)])
theorem t100289_ok : checkTreeNode 11 72 10 [6,1,0,9,4,8,0,0,2,3] [] [] t100289 = true := by
  dsimp only [t100289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139349_ok,t139350_ok,t139351_ok,t139352_ok]
  decide +kernel
def t100288 : CertTree := (.advance 1 3 t139348)
theorem t100288_ok : checkTreeNode 11 72 10 [6,1,9,0,4,8,0,0,2,3] [] [] t100288 = true := by
  dsimp only [t100288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139348_ok]
  decide +kernel
def t100287 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100287_ok : checkTreeNode 11 72 10 [6,1,0,0,4,8,0,0,2,3] [9] [] t100287 = true := by
  decide +kernel
def t100286 : CertTree := (.branch false t139344 [(2,t139345),(5,t139346),(6,t139347)])
theorem t100286_ok : checkTreeNode 11 72 10 [6,1,0,8,4,0,0,9,2,3] [] [] t100286 = true := by
  dsimp only [t100286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139344_ok,t139345_ok,t139346_ok,t139347_ok]
  decide +kernel
def t100285 : CertTree := (.branch false t139340 [(2,t139341),(5,t139342),(7,t139343)])
theorem t100285_ok : checkTreeNode 11 72 10 [6,1,0,8,4,0,9,0,2,3] [] [] t100285 = true := by
  dsimp only [t100285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139340_ok,t139341_ok,t139342_ok,t139343_ok]
  decide +kernel
def t100284 : CertTree := (.branch false t139336 [(2,t139337),(6,t139338),(7,t139339)])
theorem t100284_ok : checkTreeNode 11 72 10 [6,1,0,8,4,9,0,0,2,3] [] [] t100284 = true := by
  dsimp only [t100284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139336_ok,t139337_ok,t139338_ok,t139339_ok]
  decide +kernel
def t100283 : CertTree := (.dual 4 [(1,p 0x5513c63143188),(1,p 0x39ce)] [])
theorem t100283_ok : checkTreeNode 11 72 10 [6,1,9,8,4,0,0,0,2,3] [] [] t100283 = true := by
  decide +kernel
def t100282 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100282_ok : checkTreeNode 11 72 10 [6,1,0,8,4,0,0,0,2,3] [9] [] t100282 = true := by
  decide +kernel
def t100281 : CertTree := (.branch false t139331 [(3,t139332),(5,t139333),(6,t139334),(7,t139335)])
theorem t100281_ok : checkTreeNode 11 72 10 [6,1,8,0,4,0,0,0,2,3] [] [] t100281 = true := by
  dsimp only [t100281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139331_ok,t139332_ok,t139333_ok,t139334_ok,t139335_ok]
  decide +kernel
def t100280 : CertTree := (.branch false t139327 [(2,t139328),(4,t139329),(7,t139330)])
theorem t100280_ok : checkTreeNode 11 72 10 [8,1,0,4,0,7,6,0,2,3] [] [] t100280 = true := by
  dsimp only [t100280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139327_ok,t139328_ok,t139329_ok,t139330_ok]
  decide +kernel
def t100279 : CertTree := (.branch false t139323 [(2,t139324),(5,t139325),(7,t139326)])
theorem t100279_ok : checkTreeNode 11 72 10 [8,1,0,4,7,0,6,0,2,3] [] [] t100279 = true := by
  dsimp only [t100279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139323_ok,t139324_ok,t139325_ok,t139326_ok]
  decide +kernel
def t100278 : CertTree := (.branch false t139319 [(2,t139320),(4,t139321),(5,t139322)])
theorem t100278_ok : checkTreeNode 11 72 10 [7,1,0,4,0,0,6,9,2,3] [] [] t100278 = true := by
  dsimp only [t100278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139319_ok,t139320_ok,t139321_ok,t139322_ok]
  decide +kernel
def t100277 : CertTree := (.branch false t139315 [(2,t139316),(4,t139317),(7,t139318)])
theorem t100277_ok : checkTreeNode 11 72 10 [7,1,0,4,0,9,6,0,2,3] [] [] t100277 = true := by
  dsimp only [t100277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139315_ok,t139316_ok,t139317_ok,t139318_ok]
  decide +kernel
def t100276 : CertTree := (.branch false t139311 [(2,t139312),(5,t139313),(7,t139314)])
theorem t100276_ok : checkTreeNode 11 72 10 [7,1,0,4,9,0,6,0,2,3] [] [] t100276 = true := by
  dsimp only [t100276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139311_ok,t139312_ok,t139313_ok,t139314_ok]
  decide +kernel
def t100275 : CertTree := (.dual 10001 [(1176,p 0x1529071e78c520528c2944),(589,p 0x54941c79a2948),(2353,p 0x318c)] [])
theorem t100275_ok : checkTreeNode 11 72 10 [7,1,9,4,0,0,6,0,2,3] [] [] t100275 = true := by
  decide +kernel
def t100274 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t100274_ok : checkTreeNode 11 72 10 [7,1,0,4,0,0,6,0,2,3] [9] [] t100274 = true := by
  decide +kernel
def t61917 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t61917_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,0,8,2,3] [] [] t61917 = true := by
  decide +kernel
def t61916 : CertTree := (.branch false t100292 [(2,t100293),(3,t100294),(5,t100295),(7,t100296)])
theorem t61916_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,8,0,2,3] [] [] t61916 = true := by
  dsimp only [t61916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100292_ok,t100293_ok,t100294_ok,t100295_ok,t100296_ok]
  decide +kernel
def t61915 : CertTree := (.branch false t100287 [(2,t100288),(3,t100289),(6,t100290),(7,t100291)])
theorem t61915_ok : checkTreeNode 11 72 9 [6,1,0,0,4,8,0,0,2,3] [] [] t61915 = true := by
  dsimp only [t61915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100287_ok,t100288_ok,t100289_ok,t100290_ok,t100291_ok]
  decide +kernel
def t61914 : CertTree := (.branch false t100282 [(2,t100283),(5,t100284),(6,t100285),(7,t100286)])
theorem t61914_ok : checkTreeNode 11 72 9 [6,1,0,8,4,0,0,0,2,3] [] [] t61914 = true := by
  dsimp only [t61914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100282_ok,t100283_ok,t100284_ok,t100285_ok,t100286_ok]
  decide +kernel
def t61913 : CertTree := (.advance 1 3 t100281)
theorem t61913_ok : checkTreeNode 11 72 9 [6,1,8,0,4,0,0,0,2,3] [] [] t61913 = true := by
  dsimp only [t61913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100281_ok]
  decide +kernel
def t61912 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t61912_ok : checkTreeNode 11 72 9 [6,1,0,0,4,0,0,0,2,3] [8] [] t61912 = true := by
  decide +kernel
def t61911 : CertTree := (.conflictDup 5 7 7 10)
theorem t61911_ok : checkTreeNode 11 72 9 [0,1,0,4,0,7,6,8,2,3] [] [] t61911 = true := by
  decide +kernel
def t61910 : CertTree := (.dual 8 [(1,p 0xa94838941858a3109)] [])
theorem t61910_ok : checkTreeNode 11 72 9 [0,1,0,4,8,7,6,0,2,3] [] [] t61910 = true := by
  decide +kernel
def t61909 : CertTree := (.conflictDup 1 4 5 7)
theorem t61909_ok : checkTreeNode 11 72 9 [0,1,8,4,0,7,6,0,2,3] [] [] t61909 = true := by
  decide +kernel
def t61908 : CertTree := (.advance 0 2 t100280)
theorem t61908_ok : checkTreeNode 11 72 9 [8,1,0,4,0,7,6,0,2,3] [] [] t61908 = true := by
  dsimp only [t61908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100280_ok]
  decide +kernel
def t61907 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t61907_ok : checkTreeNode 11 72 9 [0,1,0,4,0,7,6,0,2,3] [8] [] t61907 = true := by
  decide +kernel
def t61906 : CertTree := (.dual 10000 [(455,p 0x98c62863104883109),(227,p 0x88c62863104883109),(454,p 0x88c62863104883107),(1819,p 0x3463143863105),(227,p 0xc6305)] [])
theorem t61906_ok : checkTreeNode 11 72 9 [0,1,0,4,7,0,6,8,2,3] [] [] t61906 = true := by
  decide +kernel
def t61905 : CertTree := (.dual 8 [(1,p 0xa94838941858a3109)] [])
theorem t61905_ok : checkTreeNode 11 72 9 [0,1,0,4,7,8,6,0,2,3] [] [] t61905 = true := by
  decide +kernel
def t61904 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61904_ok : checkTreeNode 11 72 9 [0,1,8,4,7,0,6,0,2,3] [] [] t61904 = true := by
  decide +kernel
def t61903 : CertTree := (.advance 0 2 t100279)
theorem t61903_ok : checkTreeNode 11 72 9 [8,1,0,4,7,0,6,0,2,3] [] [] t61903 = true := by
  dsimp only [t61903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100279_ok]
  decide +kernel
def t61902 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t61902_ok : checkTreeNode 11 72 9 [0,1,0,4,7,0,6,0,2,3] [8] [] t61902 = true := by
  decide +kernel
def t61901 : CertTree := (.branch false t100274 [(2,t100275),(4,t100276),(5,t100277),(7,t100278)])
theorem t61901_ok : checkTreeNode 11 72 9 [7,1,0,4,0,0,6,0,2,3] [] [] t61901 = true := by
  dsimp only [t61901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100274_ok,t100275_ok,t100276_ok,t100277_ok,t100278_ok]
  decide +kernel
def t31688 : CertTree := (.branch false t61912 [(2,t61913),(3,t61914),(5,t61915),(6,t61916),(7,t61917)])
theorem t31688_ok : checkTreeNode 11 72 8 [6,1,0,0,4,0,0,0,2,3] [] [] t31688 = true := by
  dsimp only [t31688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61912_ok,t61913_ok,t61914_ok,t61915_ok,t61916_ok,t61917_ok]
  decide +kernel
def t31687 : CertTree := (.dual 10000 [(455,p 0x133462904883109),(227,p 0x113462904883109),(454,p 0x113462904883107),(1591,p 0xd3452903863105),(228,p 0x3462943863105),(227,p 0x68a5285)] [])
theorem t31687_ok : checkTreeNode 11 72 8 [0,1,0,4,0,0,6,7,2,3] [] [] t31687 = true := by
  decide +kernel
def t31686 : CertTree := (.branch false t61907 [(0,t61908),(2,t61909),(4,t61910),(7,t61911)])
theorem t31686_ok : checkTreeNode 11 72 8 [0,1,0,4,0,7,6,0,2,3] [] [] t31686 = true := by
  dsimp only [t31686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61907_ok,t61908_ok,t61909_ok,t61910_ok,t61911_ok]
  decide +kernel
def t31685 : CertTree := (.branch false t61902 [(0,t61903),(2,t61904),(5,t61905),(7,t61906)])
theorem t31685_ok : checkTreeNode 11 72 8 [0,1,0,4,7,0,6,0,2,3] [] [] t31685 = true := by
  dsimp only [t31685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61902_ok,t61903_ok,t61904_ok,t61905_ok,t61906_ok]
  decide +kernel
def t31684 : CertTree := (.dual 3 [(1,p 0x29081e68a5207)] [])
theorem t31684_ok : checkTreeNode 11 72 8 [0,1,7,4,0,0,6,0,2,3] [] [] t31684 = true := by
  decide +kernel
def t31683 : CertTree := (.advance 0 2 t61901)
theorem t31683_ok : checkTreeNode 11 72 8 [7,1,0,4,0,0,6,0,2,3] [] [] t31683 = true := by
  dsimp only [t31683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61901_ok]
  decide +kernel
def t31682 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t31682_ok : checkTreeNode 11 72 8 [0,1,0,4,0,0,6,0,2,3] [7] [] t31682 = true := by
  decide +kernel
def t13296 : CertTree := (.advance 0 2 t31688)
theorem t13296_ok : checkTreeNode 11 72 7 [6,1,0,0,4,0,0,0,2,3] [] [] t13296 = true := by
  dsimp only [t13296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31688_ok]
  decide +kernel
def t13295 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t13295_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,0,0,2,3] [6] [] t13295 = true := by
  decide +kernel
def t13294 : CertTree := (.dual 5 [(1,p 0x4cf3462904883107),(1,p 0x1e68a5285)] [])
theorem t13294_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,0,6,2,3] [] [] t13294 = true := by
  decide +kernel
def t13293 : CertTree := (.branch false t31682 [(0,t31683),(2,t31684),(4,t31685),(5,t31686),(7,t31687)])
theorem t13293_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,6,0,2,3] [] [] t13293 = true := by
  dsimp only [t13293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31682_ok,t31683_ok,t31684_ok,t31685_ok,t31686_ok,t31687_ok]
  decide +kernel
end Pure11L72
