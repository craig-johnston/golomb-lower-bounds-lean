import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229036 : CertTree := (.conflictDup 2 6 6 10)
theorem t229036_ok : checkTreeNode 11 72 17 [1,3,10,11,7,5,16,9,6,2] [] [] t229036 = true := by
  decide +kernel
def t229035 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t229035_ok : checkTreeNode 11 72 17 [1,3,10,11,7,5,0,9,6,2] [16] [] t229035 = true := by
  decide +kernel
def t226820 : CertTree := (.conflictDup 2 4 7 10)
theorem t226820_ok : checkTreeNode 11 72 16 [1,3,13,10,9,5,7,15,6,2] [11] [] t226820 = true := by
  decide +kernel
def t226819 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226819_ok : checkTreeNode 11 72 16 [1,3,13,10,9,5,7,0,6,2] [15,11] [] t226819 = true := by
  decide +kernel
def t226818 : CertTree := (.branch false t229035 [(6,t229036)])
theorem t226818_ok : checkTreeNode 11 72 16 [1,3,10,11,7,5,0,9,6,2] [] [] t226818 = true := by
  dsimp only [t226818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229035_ok,t229036_ok]
  decide +kernel
def t222542 : CertTree := (.branch false t226819 [(7,t226820)])
theorem t222542_ok : checkTreeNode 11 72 15 [1,3,13,10,9,5,7,0,6,2] [11] [] t222542 = true := by
  dsimp only [t222542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226819_ok,t226820_ok]
  decide +kernel
def t222541 : CertTree := (.advance 7 9 t226818)
theorem t222541_ok : checkTreeNode 11 72 15 [1,3,10,11,7,5,0,9,6,2] [] [] t222541 = true := by
  dsimp only [t222541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226818_ok]
  decide +kernel
def t222540 : CertTree := (.conflictDup 1 3 7 9)
theorem t222540_ok : checkTreeNode 11 72 15 [1,3,14,9,7,5,13,11,6,2] [10] [] t222540 = true := by
  decide +kernel
def t222539 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222539_ok : checkTreeNode 11 72 15 [1,3,0,9,7,5,13,11,6,2] [14,10] [] t222539 = true := by
  decide +kernel
def t212550 : CertTree := (.conflictDup 4 7 7 10)
theorem t212550_ok : checkTreeNode 11 72 14 [1,3,0,10,9,5,7,13,6,2] [11] [] t212550 = true := by
  decide +kernel
def t212549 : CertTree := (.advance 4 6 t222542)
theorem t212549_ok : checkTreeNode 11 72 14 [1,3,13,10,9,5,7,0,6,2] [11] [] t212549 = true := by
  dsimp only [t212549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222542_ok]
  decide +kernel
def t212548 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212548_ok : checkTreeNode 11 72 14 [1,3,0,10,9,5,7,0,6,2] [13,11] [] t212548 = true := by
  decide +kernel
def t212547 : CertTree := (.conflictDup 3 5 7 9)
theorem t212547_ok : checkTreeNode 11 72 14 [1,3,0,9,10,5,7,13,6,2] [11] [] t212547 = true := by
  decide +kernel
def t212546 : CertTree := (.conflictDup 2 4 4 7)
theorem t212546_ok : checkTreeNode 11 72 14 [1,3,13,9,10,5,7,0,6,2] [11] [] t212546 = true := by
  decide +kernel
def t212545 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212545_ok : checkTreeNode 11 72 14 [1,3,0,9,10,5,7,0,6,2] [13,11] [] t212545 = true := by
  decide +kernel
def t212544 : CertTree := (.conflictDup 3 5 6 8)
theorem t212544_ok : checkTreeNode 11 72 14 [1,3,0,9,11,5,7,13,6,2] [10] [] t212544 = true := by
  decide +kernel
def t212543 : CertTree := (.conflictDup 1 3 4 6)
theorem t212543_ok : checkTreeNode 11 72 14 [1,3,13,9,11,5,7,0,6,2] [10] [] t212543 = true := by
  decide +kernel
def t212542 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212542_ok : checkTreeNode 11 72 14 [1,3,0,9,11,5,7,0,6,2] [13,10] [] t212542 = true := by
  decide +kernel
def t212541 : CertTree := (.advance 0 3 t222541)
theorem t212541_ok : checkTreeNode 11 72 14 [1,3,10,11,7,5,0,9,6,2] [] [] t212541 = true := by
  dsimp only [t212541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222541_ok]
  decide +kernel
def t212540 : CertTree := (.conflictDup 4 7 7 10)
theorem t212540_ok : checkTreeNode 11 72 14 [1,3,0,10,7,5,9,13,6,2] [11] [] t212540 = true := by
  decide +kernel
def t212539 : CertTree := (.conflictDup 0 3 3 5)
theorem t212539_ok : checkTreeNode 11 72 14 [1,3,13,10,7,5,9,0,6,2] [11] [] t212539 = true := by
  decide +kernel
def t212538 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212538_ok : checkTreeNode 11 72 14 [1,3,0,10,7,5,9,0,6,2] [13,11] [] t212538 = true := by
  decide +kernel
def t212537 : CertTree := (.conflictDup 3 6 7 10)
theorem t212537_ok : checkTreeNode 11 72 14 [1,3,0,9,7,5,10,13,6,2] [11] [] t212537 = true := by
  decide +kernel
def t212536 : CertTree := (.conflictDup 2 4 4 7)
theorem t212536_ok : checkTreeNode 11 72 14 [1,3,13,9,7,5,10,0,6,2] [11] [] t212536 = true := by
  decide +kernel
def t212535 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212535_ok : checkTreeNode 11 72 14 [1,3,0,9,7,5,10,0,6,2] [13,11] [] t212535 = true := by
  decide +kernel
def t212534 : CertTree := (.branch false t222539 [(2,t222540)])
theorem t212534_ok : checkTreeNode 11 72 14 [1,3,0,9,7,5,13,11,6,2] [10] [] t212534 = true := by
  dsimp only [t212534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222539_ok,t222540_ok]
  decide +kernel
def t212533 : CertTree := (.conflictDup 0 3 7 9)
theorem t212533_ok : checkTreeNode 11 72 14 [1,3,13,9,7,5,0,11,6,2] [10] [] t212533 = true := by
  decide +kernel
def t212532 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212532_ok : checkTreeNode 11 72 14 [1,3,0,9,7,5,0,11,6,2] [13,10] [] t212532 = true := by
  decide +kernel
def t212531 : CertTree := (.conflictDup 2 4 7 10)
theorem t212531_ok : checkTreeNode 11 72 14 [1,3,13,7,10,5,9,12,6,2] [11] [] t212531 = true := by
  decide +kernel
def t212530 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212530_ok : checkTreeNode 11 72 14 [1,3,0,7,10,5,9,12,6,2] [13,11] [] t212530 = true := by
  decide +kernel
def t212529 : CertTree := (.conflictDup 2 4 7 10)
theorem t212529_ok : checkTreeNode 11 72 14 [1,3,13,7,9,5,10,12,6,2] [11] [] t212529 = true := by
  decide +kernel
def t212528 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212528_ok : checkTreeNode 11 72 14 [1,3,0,7,9,5,10,12,6,2] [13,11] [] t212528 = true := by
  decide +kernel
def t212527 : CertTree := (.conflictDup 2 4 7 10)
theorem t212527_ok : checkTreeNode 11 72 14 [1,3,13,7,10,5,11,12,6,2] [9] [] t212527 = true := by
  decide +kernel
def t212526 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212526_ok : checkTreeNode 11 72 14 [1,3,0,7,10,5,11,12,6,2] [13,9] [] t212526 = true := by
  decide +kernel
def t192818 : CertTree := (.branch false t212548 [(2,t212549),(7,t212550)])
theorem t192818_ok : checkTreeNode 11 72 13 [1,3,0,10,9,5,7,0,6,2] [11] [] t192818 = true := by
  dsimp only [t192818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212548_ok,t212549_ok,t212550_ok]
  decide +kernel
def t192817 : CertTree := (.branch false t212545 [(2,t212546),(7,t212547)])
theorem t192817_ok : checkTreeNode 11 72 13 [1,3,0,9,10,5,7,0,6,2] [11] [] t192817 = true := by
  dsimp only [t192817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212545_ok,t212546_ok,t212547_ok]
  decide +kernel
def t192816 : CertTree := (.branch false t212542 [(2,t212543),(7,t212544)])
theorem t192816_ok : checkTreeNode 11 72 13 [1,3,0,9,11,5,7,0,6,2] [10] [] t192816 = true := by
  dsimp only [t192816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212542_ok,t212543_ok,t212544_ok]
  decide +kernel
def t192815 : CertTree := (.advance 1 3 t212541)
theorem t192815_ok : checkTreeNode 11 72 13 [1,3,10,11,7,5,0,9,6,2] [] [] t192815 = true := by
  dsimp only [t192815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212541_ok]
  decide +kernel
def t192814 : CertTree := (.branch false t212538 [(2,t212539),(7,t212540)])
theorem t192814_ok : checkTreeNode 11 72 13 [1,3,0,10,7,5,9,0,6,2] [11] [] t192814 = true := by
  dsimp only [t192814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212538_ok,t212539_ok,t212540_ok]
  decide +kernel
def t192813 : CertTree := (.branch false t212535 [(2,t212536),(7,t212537)])
theorem t192813_ok : checkTreeNode 11 72 13 [1,3,0,9,7,5,10,0,6,2] [11] [] t192813 = true := by
  dsimp only [t192813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212535_ok,t212536_ok,t212537_ok]
  decide +kernel
def t192812 : CertTree := (.branch false t212532 [(2,t212533),(6,t212534)])
theorem t192812_ok : checkTreeNode 11 72 13 [1,3,0,9,7,5,0,11,6,2] [10] [] t192812 = true := by
  dsimp only [t192812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212532_ok,t212533_ok,t212534_ok]
  decide +kernel
def t192811 : CertTree := (.conflictDup 4 6 7 10)
theorem t192811_ok : checkTreeNode 11 72 13 [1,3,0,7,12,5,11,9,6,2] [10] [] t192811 = true := by
  decide +kernel
def t192810 : CertTree := (.conflictDup 1 3 7 9)
theorem t192810_ok : checkTreeNode 11 72 13 [1,3,12,7,0,5,11,9,6,2] [10] [] t192810 = true := by
  decide +kernel
def t192809 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192809_ok : checkTreeNode 11 72 13 [1,3,0,7,0,5,11,9,6,2] [12,10] [] t192809 = true := by
  decide +kernel
def t192808 : CertTree := (.conflictDup 5 7 7 10)
theorem t192808_ok : checkTreeNode 11 72 13 [1,3,0,7,11,5,12,9,6,2] [10] [] t192808 = true := by
  decide +kernel
def t192807 : CertTree := (.conflictDup 1 3 7 9)
theorem t192807_ok : checkTreeNode 11 72 13 [1,3,12,7,11,5,0,9,6,2] [10] [] t192807 = true := by
  decide +kernel
def t192806 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192806_ok : checkTreeNode 11 72 13 [1,3,0,7,11,5,0,9,6,2] [12,10] [] t192806 = true := by
  decide +kernel
def t192805 : CertTree := (.conflictDup 3 5 6 8)
theorem t192805_ok : checkTreeNode 11 72 13 [1,3,0,7,12,5,9,10,6,2] [11] [] t192805 = true := by
  decide +kernel
def t192804 : CertTree := (.conflictDup 0 3 7 9)
theorem t192804_ok : checkTreeNode 11 72 13 [1,3,12,7,0,5,9,10,6,2] [11] [] t192804 = true := by
  decide +kernel
def t192803 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192803_ok : checkTreeNode 11 72 13 [1,3,0,7,0,5,9,10,6,2] [12,11] [] t192803 = true := by
  decide +kernel
def t192802 : CertTree := (.branch false t212530 [(2,t212531)])
theorem t192802_ok : checkTreeNode 11 72 13 [1,3,0,7,10,5,9,12,6,2] [11] [] t192802 = true := by
  dsimp only [t192802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212530_ok,t212531_ok]
  decide +kernel
def t192801 : CertTree := (.conflictDup 1 3 4 6)
theorem t192801_ok : checkTreeNode 11 72 13 [1,3,12,7,10,5,9,0,6,2] [11] [] t192801 = true := by
  decide +kernel
def t192800 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192800_ok : checkTreeNode 11 72 13 [1,3,0,7,10,5,9,0,6,2] [12,11] [] t192800 = true := by
  decide +kernel
def t192799 : CertTree := (.conflictDup 3 5 7 10)
theorem t192799_ok : checkTreeNode 11 72 13 [1,3,0,7,12,5,9,11,6,2] [10] [] t192799 = true := by
  decide +kernel
def t192798 : CertTree := (.conflictDup 2 4 7 10)
theorem t192798_ok : checkTreeNode 11 72 13 [1,3,12,7,0,5,9,11,6,2] [10] [] t192798 = true := by
  decide +kernel
def t192797 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192797_ok : checkTreeNode 11 72 13 [1,3,0,7,0,5,9,11,6,2] [12,10] [] t192797 = true := by
  decide +kernel
def t192796 : CertTree := (.conflictDup 3 5 7 9)
theorem t192796_ok : checkTreeNode 11 72 13 [1,3,0,7,11,5,9,12,6,2] [10] [] t192796 = true := by
  decide +kernel
def t192795 : CertTree := (.conflictDup 0 3 4 6)
theorem t192795_ok : checkTreeNode 11 72 13 [1,3,12,7,11,5,9,0,6,2] [10] [] t192795 = true := by
  decide +kernel
def t192794 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192794_ok : checkTreeNode 11 72 13 [1,3,0,7,11,5,9,0,6,2] [12,10] [] t192794 = true := by
  decide +kernel
def t192793 : CertTree := (.branch false t212528 [(2,t212529)])
theorem t192793_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,10,12,6,2] [11] [] t192793 = true := by
  dsimp only [t192793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212528_ok,t212529_ok]
  decide +kernel
def t192792 : CertTree := (.conflictDup 1 3 5 7)
theorem t192792_ok : checkTreeNode 11 72 13 [1,3,12,7,9,5,10,0,6,2] [11] [] t192792 = true := by
  decide +kernel
def t192791 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192791_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,10,0,6,2] [12,11] [] t192791 = true := by
  decide +kernel
def t192790 : CertTree := (.conflictDup 5 7 7 9)
theorem t192790_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,12,11,6,2] [10] [] t192790 = true := by
  decide +kernel
def t192789 : CertTree := (.conflictDup 2 4 7 10)
theorem t192789_ok : checkTreeNode 11 72 13 [1,3,12,7,9,5,0,11,6,2] [10] [] t192789 = true := by
  decide +kernel
def t192788 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192788_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,0,11,6,2] [12,10] [] t192788 = true := by
  decide +kernel
def t192787 : CertTree := (.conflictDup 3 5 7 10)
theorem t192787_ok : checkTreeNode 11 72 13 [1,3,0,7,12,5,10,11,6,2] [9] [] t192787 = true := by
  decide +kernel
def t192786 : CertTree := (.conflictDup 2 4 7 10)
theorem t192786_ok : checkTreeNode 11 72 13 [1,3,12,7,0,5,10,11,6,2] [9] [] t192786 = true := by
  decide +kernel
def t192785 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192785_ok : checkTreeNode 11 72 13 [1,3,0,7,0,5,10,11,6,2] [12,9] [] t192785 = true := by
  decide +kernel
def t192784 : CertTree := (.conflictDup 3 5 7 9)
theorem t192784_ok : checkTreeNode 11 72 13 [1,3,0,7,11,5,10,12,6,2] [9] [] t192784 = true := by
  decide +kernel
def t192783 : CertTree := (.conflictDup 1 3 5 7)
theorem t192783_ok : checkTreeNode 11 72 13 [1,3,12,7,11,5,10,0,6,2] [9] [] t192783 = true := by
  decide +kernel
def t192782 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192782_ok : checkTreeNode 11 72 13 [1,3,0,7,11,5,10,0,6,2] [12,9] [] t192782 = true := by
  decide +kernel
def t192781 : CertTree := (.branch false t212526 [(2,t212527)])
theorem t192781_ok : checkTreeNode 11 72 13 [1,3,0,7,10,5,11,12,6,2] [9] [] t192781 = true := by
  dsimp only [t192781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212526_ok,t212527_ok]
  decide +kernel
def t192780 : CertTree := (.conflictDup 0 3 5 7)
theorem t192780_ok : checkTreeNode 11 72 13 [1,3,12,7,10,5,11,0,6,2] [9] [] t192780 = true := by
  decide +kernel
def t192779 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192779_ok : checkTreeNode 11 72 13 [1,3,0,7,10,5,11,0,6,2] [12,9] [] t192779 = true := by
  decide +kernel
def t163687 : CertTree := (.conflictDup 3 5 6 8)
theorem t163687_ok : checkTreeNode 11 72 12 [1,3,0,9,7,0,5,11,8,2] [6] [] t163687 = true := by
  decide +kernel
def t163686 : CertTree := (.conflictDup 3 5 5 7)
theorem t163686_ok : checkTreeNode 11 72 12 [1,3,0,9,7,11,5,0,8,2] [6] [] t163686 = true := by
  decide +kernel
def t163685 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163685_ok : checkTreeNode 11 72 12 [1,3,11,9,7,0,5,0,8,2] [6] [] t163685 = true := by
  decide +kernel
def t163684 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163684_ok : checkTreeNode 11 72 12 [1,3,0,9,7,0,5,0,8,2] [11,6] [] t163684 = true := by
  decide +kernel
def t163683 : CertTree := (.conflictDup 4 6 6 8)
theorem t163683_ok : checkTreeNode 11 72 12 [1,3,0,10,11,5,9,7,6,2] [] [] t163683 = true := by
  decide +kernel
def t163682 : CertTree := (.conflictDup 0 3 7 10)
theorem t163682_ok : checkTreeNode 11 72 12 [1,3,11,10,0,5,9,7,6,2] [] [] t163682 = true := by
  decide +kernel
def t163681 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t163681_ok : checkTreeNode 11 72 12 [1,3,0,10,0,5,9,7,6,2] [11] [] t163681 = true := by
  decide +kernel
def t163680 : CertTree := (.conflictDup 3 6 6 9)
theorem t163680_ok : checkTreeNode 11 72 12 [1,3,0,10,9,5,11,7,6,2] [] [] t163680 = true := by
  decide +kernel
def t163679 : CertTree := (.conflictDup 0 3 7 10)
theorem t163679_ok : checkTreeNode 11 72 12 [1,3,11,10,9,5,0,7,6,2] [] [] t163679 = true := by
  decide +kernel
def t163678 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t163678_ok : checkTreeNode 11 72 12 [1,3,0,10,9,5,0,7,6,2] [11] [] t163678 = true := by
  decide +kernel
def t163677 : CertTree := (.conflictDup 4 6 6 8)
theorem t163677_ok : checkTreeNode 11 72 12 [1,3,0,10,11,5,7,9,6,2] [] [] t163677 = true := by
  decide +kernel
def t163676 : CertTree := (.conflictDup 0 3 7 9)
theorem t163676_ok : checkTreeNode 11 72 12 [1,3,11,10,0,5,7,9,6,2] [] [] t163676 = true := by
  decide +kernel
def t163675 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t163675_ok : checkTreeNode 11 72 12 [1,3,0,10,0,5,7,9,6,2] [11] [] t163675 = true := by
  decide +kernel
def t163674 : CertTree := (.conflictDup 3 6 6 10)
theorem t163674_ok : checkTreeNode 11 72 12 [1,3,0,11,9,5,7,10,6,2] [] [] t163674 = true := by
  decide +kernel
def t163673 : CertTree := (.conflictDup 1 3 4 6)
theorem t163673_ok : checkTreeNode 11 72 12 [1,3,11,0,9,5,7,10,6,2] [] [] t163673 = true := by
  decide +kernel
def t163672 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x1618c6),(1,p 0x1218c6)] [])
theorem t163672_ok : checkTreeNode 11 72 12 [1,3,0,0,9,5,7,10,6,2] [11] [] t163672 = true := by
  decide +kernel
def t163671 : CertTree := (.conflictDup 3 5 7 10)
theorem t163671_ok : checkTreeNode 11 72 12 [1,3,0,10,9,5,7,11,6,2] [] [] t163671 = true := by
  decide +kernel
def t163670 : CertTree := (.conflictDup 2 4 4 7)
theorem t163670_ok : checkTreeNode 11 72 12 [1,3,11,10,9,5,7,0,6,2] [] [] t163670 = true := by
  decide +kernel
def t163669 : CertTree := (.advance 5 7 t192818)
theorem t163669_ok : checkTreeNode 11 72 12 [1,3,0,10,9,5,7,0,6,2] [11] [] t163669 = true := by
  dsimp only [t163669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192818_ok]
  decide +kernel
def t163668 : CertTree := (.conflictDup 4 6 7 9)
theorem t163668_ok : checkTreeNode 11 72 12 [1,3,0,9,11,5,7,10,6,2] [] [] t163668 = true := by
  decide +kernel
def t163667 : CertTree := (.conflictDup 1 4 6 9)
theorem t163667_ok : checkTreeNode 11 72 12 [1,3,11,9,0,5,7,10,6,2] [] [] t163667 = true := by
  decide +kernel
def t163666 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t163666_ok : checkTreeNode 11 72 12 [1,3,0,9,0,5,7,10,6,2] [11] [] t163666 = true := by
  decide +kernel
def t163665 : CertTree := (.conflictDup 3 5 7 10)
theorem t163665_ok : checkTreeNode 11 72 12 [1,3,0,9,10,5,7,11,6,2] [] [] t163665 = true := by
  decide +kernel
def t163664 : CertTree := (.conflictDup 0 3 4 6)
theorem t163664_ok : checkTreeNode 11 72 12 [1,3,11,9,10,5,7,0,6,2] [] [] t163664 = true := by
  decide +kernel
def t163663 : CertTree := (.advance 5 7 t192817)
theorem t163663_ok : checkTreeNode 11 72 12 [1,3,0,9,10,5,7,0,6,2] [11] [] t163663 = true := by
  dsimp only [t163663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192817_ok]
  decide +kernel
def t163662 : CertTree := (.conflictDup 2 4 7 10)
theorem t163662_ok : checkTreeNode 11 72 12 [1,3,10,9,0,5,7,11,6,2] [] [] t163662 = true := by
  decide +kernel
def t163661 : CertTree := (.conflictDup 0 4 4 7)
theorem t163661_ok : checkTreeNode 11 72 12 [1,3,10,9,11,5,7,0,6,2] [] [] t163661 = true := by
  decide +kernel
def t163660 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t163660_ok : checkTreeNode 11 72 12 [1,3,10,9,0,5,7,0,6,2] [11] [] t163660 = true := by
  decide +kernel
def t163659 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t163659_ok : checkTreeNode 11 72 12 [1,3,0,9,0,5,7,11,6,2] [10] [] t163659 = true := by
  decide +kernel
def t163658 : CertTree := (.advance 5 7 t192816)
theorem t163658_ok : checkTreeNode 11 72 12 [1,3,0,9,11,5,7,0,6,2] [10] [] t163658 = true := by
  dsimp only [t163658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192816_ok]
  decide +kernel
def t163657 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t163657_ok : checkTreeNode 11 72 12 [1,3,11,9,0,5,7,0,6,2] [10] [] t163657 = true := by
  decide +kernel
def t163656 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163656_ok : checkTreeNode 11 72 12 [1,3,0,9,0,5,7,0,6,2] [11,10] [] t163656 = true := by
  decide +kernel
def t163655 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t163655_ok : checkTreeNode 11 72 12 [1,3,10,0,7,5,11,9,6,2] [] [] t163655 = true := by
  decide +kernel
def t163654 : CertTree := (.advance 4 6 t192815)
theorem t163654_ok : checkTreeNode 11 72 12 [1,3,10,11,7,5,0,9,6,2] [] [] t163654 = true := by
  dsimp only [t163654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192815_ok]
  decide +kernel
def t163653 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t163653_ok : checkTreeNode 11 72 12 [1,3,10,0,7,5,0,9,6,2] [11] [] t163653 = true := by
  decide +kernel
def t163652 : CertTree := (.conflictDup 3 5 7 10)
theorem t163652_ok : checkTreeNode 11 72 12 [1,3,0,11,7,5,9,10,6,2] [] [] t163652 = true := by
  decide +kernel
def t163651 : CertTree := (.conflictDup 1 3 5 7)
theorem t163651_ok : checkTreeNode 11 72 12 [1,3,11,0,7,5,9,10,6,2] [] [] t163651 = true := by
  decide +kernel
def t163650 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t163650_ok : checkTreeNode 11 72 12 [1,3,0,0,7,5,9,10,6,2] [11] [] t163650 = true := by
  decide +kernel
def t163649 : CertTree := (.conflictDup 3 5 7 9)
theorem t163649_ok : checkTreeNode 11 72 12 [1,3,0,10,7,5,9,11,6,2] [] [] t163649 = true := by
  decide +kernel
def t163648 : CertTree := (.conflictDup 1 3 5 7)
theorem t163648_ok : checkTreeNode 11 72 12 [1,3,11,10,7,5,9,0,6,2] [] [] t163648 = true := by
  decide +kernel
def t163647 : CertTree := (.advance 4 6 t192814)
theorem t163647_ok : checkTreeNode 11 72 12 [1,3,0,10,7,5,9,0,6,2] [11] [] t163647 = true := by
  dsimp only [t163647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192814_ok]
  decide +kernel
def t163646 : CertTree := (.conflictDup 3 6 6 8)
theorem t163646_ok : checkTreeNode 11 72 12 [1,3,0,9,7,5,10,11,6,2] [] [] t163646 = true := by
  decide +kernel
def t163645 : CertTree := (.conflictDup 0 3 5 7)
theorem t163645_ok : checkTreeNode 11 72 12 [1,3,11,9,7,5,10,0,6,2] [] [] t163645 = true := by
  decide +kernel
def t163644 : CertTree := (.advance 4 6 t192813)
theorem t163644_ok : checkTreeNode 11 72 12 [1,3,0,9,7,5,10,0,6,2] [11] [] t163644 = true := by
  dsimp only [t163644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192813_ok]
  decide +kernel
def t163643 : CertTree := (.conflictDup 2 4 7 10)
theorem t163643_ok : checkTreeNode 11 72 12 [1,3,10,9,7,5,0,11,6,2] [] [] t163643 = true := by
  decide +kernel
def t163642 : CertTree := (.conflictDup 3 5 5 7)
theorem t163642_ok : checkTreeNode 11 72 12 [1,3,10,9,7,5,11,0,6,2] [] [] t163642 = true := by
  decide +kernel
def t163641 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t163641_ok : checkTreeNode 11 72 12 [1,3,10,9,7,5,0,0,6,2] [11] [] t163641 = true := by
  decide +kernel
def t163640 : CertTree := (.advance 4 6 t192812)
theorem t163640_ok : checkTreeNode 11 72 12 [1,3,0,9,7,5,0,11,6,2] [10] [] t163640 = true := by
  dsimp only [t163640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192812_ok]
  decide +kernel
def t163639 : CertTree := (.conflictDup 3 5 5 7)
theorem t163639_ok : checkTreeNode 11 72 12 [1,3,0,9,7,5,11,0,6,2] [10] [] t163639 = true := by
  decide +kernel
def t163638 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t163638_ok : checkTreeNode 11 72 12 [1,3,11,9,7,5,0,0,6,2] [10] [] t163638 = true := by
  decide +kernel
def t163637 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163637_ok : checkTreeNode 11 72 12 [1,3,0,9,7,5,0,0,6,2] [11,10] [] t163637 = true := by
  decide +kernel
def t163636 : CertTree := (.branch false t192809 [(2,t192810),(4,t192811)])
theorem t163636_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,11,9,6,2] [10] [] t163636 = true := by
  dsimp only [t163636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192809_ok,t192810_ok,t192811_ok]
  decide +kernel
def t163635 : CertTree := (.branch false t192806 [(2,t192807),(6,t192808)])
theorem t163635_ok : checkTreeNode 11 72 12 [1,3,0,7,11,5,0,9,6,2] [10] [] t163635 = true := by
  dsimp only [t163635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192806_ok,t192807_ok,t192808_ok]
  decide +kernel
def t163634 : CertTree := (.conflictDup 0 3 7 9)
theorem t163634_ok : checkTreeNode 11 72 12 [1,3,11,7,0,5,0,9,6,2] [10] [] t163634 = true := by
  decide +kernel
def t163633 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163633_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,0,9,6,2] [11,10] [] t163633 = true := by
  decide +kernel
def t163632 : CertTree := (.conflictDup 3 5 7 10)
theorem t163632_ok : checkTreeNode 11 72 12 [1,3,0,7,11,5,9,10,6,2] [] [] t163632 = true := by
  decide +kernel
def t163631 : CertTree := (.conflictDup 2 4 7 10)
theorem t163631_ok : checkTreeNode 11 72 12 [1,3,11,7,0,5,9,10,6,2] [] [] t163631 = true := by
  decide +kernel
def t163630 : CertTree := (.branch false t192803 [(2,t192804),(4,t192805)])
theorem t163630_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,9,10,6,2] [11] [] t163630 = true := by
  dsimp only [t163630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192803_ok,t192804_ok,t192805_ok]
  decide +kernel
def t163629 : CertTree := (.conflictDup 3 5 7 9)
theorem t163629_ok : checkTreeNode 11 72 12 [1,3,0,7,10,5,9,11,6,2] [] [] t163629 = true := by
  decide +kernel
def t163628 : CertTree := (.conflictDup 1 3 5 7)
theorem t163628_ok : checkTreeNode 11 72 12 [1,3,11,7,10,5,9,0,6,2] [] [] t163628 = true := by
  decide +kernel
def t163627 : CertTree := (.branch false t192800 [(2,t192801),(7,t192802)])
theorem t163627_ok : checkTreeNode 11 72 12 [1,3,0,7,10,5,9,0,6,2] [11] [] t163627 = true := by
  dsimp only [t163627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192800_ok,t192801_ok,t192802_ok]
  decide +kernel
def t163626 : CertTree := (.branch false t192797 [(2,t192798),(4,t192799)])
theorem t163626_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,9,11,6,2] [10] [] t163626 = true := by
  dsimp only [t163626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192797_ok,t192798_ok,t192799_ok]
  decide +kernel
def t163625 : CertTree := (.branch false t192794 [(2,t192795),(7,t192796)])
theorem t163625_ok : checkTreeNode 11 72 12 [1,3,0,7,11,5,9,0,6,2] [10] [] t163625 = true := by
  dsimp only [t163625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192794_ok,t192795_ok,t192796_ok]
  decide +kernel
def t163624 : CertTree := (.conflictDup 1 3 5 7)
theorem t163624_ok : checkTreeNode 11 72 12 [1,3,11,7,0,5,9,0,6,2] [10] [] t163624 = true := by
  decide +kernel
def t163623 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163623_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,9,0,6,2] [11,10] [] t163623 = true := by
  decide +kernel
def t163622 : CertTree := (.conflictDup 3 6 6 8)
theorem t163622_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,10,11,6,2] [] [] t163622 = true := by
  decide +kernel
def t163621 : CertTree := (.conflictDup 0 3 5 7)
theorem t163621_ok : checkTreeNode 11 72 12 [1,3,11,7,9,5,10,0,6,2] [] [] t163621 = true := by
  decide +kernel
def t163620 : CertTree := (.branch false t192791 [(2,t192792),(7,t192793)])
theorem t163620_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,10,0,6,2] [11] [] t163620 = true := by
  dsimp only [t163620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192791_ok,t192792_ok,t192793_ok]
  decide +kernel
def t163619 : CertTree := (.branch false t192788 [(2,t192789),(6,t192790)])
theorem t163619_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,0,11,6,2] [10] [] t163619 = true := by
  dsimp only [t163619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192788_ok,t192789_ok,t192790_ok]
  decide +kernel
def t163618 : CertTree := (.conflictDup 3 5 5 7)
theorem t163618_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,11,0,6,2] [10] [] t163618 = true := by
  decide +kernel
def t163617 : CertTree := (.conflictDup 1 3 4 6)
theorem t163617_ok : checkTreeNode 11 72 12 [1,3,11,7,9,5,0,0,6,2] [10] [] t163617 = true := by
  decide +kernel
def t163616 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163616_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,0,0,6,2] [11,10] [] t163616 = true := by
  decide +kernel
def t163615 : CertTree := (.conflictDup 1 4 7 10)
theorem t163615_ok : checkTreeNode 11 72 12 [1,3,9,7,0,5,10,11,6,2] [] [] t163615 = true := by
  decide +kernel
def t163614 : CertTree := (.conflictDup 2 4 4 6)
theorem t163614_ok : checkTreeNode 11 72 12 [1,3,9,7,11,5,10,0,6,2] [] [] t163614 = true := by
  decide +kernel
def t163613 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t163613_ok : checkTreeNode 11 72 12 [1,3,9,7,0,5,10,0,6,2] [11] [] t163613 = true := by
  decide +kernel
def t163612 : CertTree := (.conflictDup 1 4 7 10)
theorem t163612_ok : checkTreeNode 11 72 12 [1,3,9,7,10,5,0,11,6,2] [] [] t163612 = true := by
  decide +kernel
def t163611 : CertTree := (.conflictDup 2 4 5 7)
theorem t163611_ok : checkTreeNode 11 72 12 [1,3,9,7,10,5,11,0,6,2] [] [] t163611 = true := by
  decide +kernel
def t163610 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t163610_ok : checkTreeNode 11 72 12 [1,3,9,7,10,5,0,0,6,2] [11] [] t163610 = true := by
  decide +kernel
def t163609 : CertTree := (.conflictDup 5 7 7 9)
theorem t163609_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,11,10,6,2] [9] [] t163609 = true := by
  decide +kernel
def t163608 : CertTree := (.conflictDup 3 5 7 10)
theorem t163608_ok : checkTreeNode 11 72 12 [1,3,0,7,11,5,0,10,6,2] [9] [] t163608 = true := by
  decide +kernel
def t163607 : CertTree := (.conflictDup 2 4 7 10)
theorem t163607_ok : checkTreeNode 11 72 12 [1,3,11,7,0,5,0,10,6,2] [9] [] t163607 = true := by
  decide +kernel
def t163606 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163606_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,0,10,6,2] [11,9] [] t163606 = true := by
  decide +kernel
def t163605 : CertTree := (.branch false t192785 [(2,t192786),(4,t192787)])
theorem t163605_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,10,11,6,2] [9] [] t163605 = true := by
  dsimp only [t163605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192785_ok,t192786_ok,t192787_ok]
  decide +kernel
def t163604 : CertTree := (.branch false t192782 [(2,t192783),(7,t192784)])
theorem t163604_ok : checkTreeNode 11 72 12 [1,3,0,7,11,5,10,0,6,2] [9] [] t163604 = true := by
  dsimp only [t163604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192782_ok,t192783_ok,t192784_ok]
  decide +kernel
def t163603 : CertTree := (.conflictDup 0 3 5 7)
theorem t163603_ok : checkTreeNode 11 72 12 [1,3,11,7,0,5,10,0,6,2] [9] [] t163603 = true := by
  decide +kernel
def t163602 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163602_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,10,0,6,2] [11,9] [] t163602 = true := by
  decide +kernel
def t163601 : CertTree := (.conflictDup 3 5 7 9)
theorem t163601_ok : checkTreeNode 11 72 12 [1,3,0,7,10,5,0,11,6,2] [9] [] t163601 = true := by
  decide +kernel
def t163600 : CertTree := (.branch false t192779 [(2,t192780),(7,t192781)])
theorem t163600_ok : checkTreeNode 11 72 12 [1,3,0,7,10,5,11,0,6,2] [9] [] t163600 = true := by
  dsimp only [t163600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192779_ok,t192780_ok,t192781_ok]
  decide +kernel
def t163599 : CertTree := (.conflictDup 0 3 4 6)
theorem t163599_ok : checkTreeNode 11 72 12 [1,3,11,7,10,5,0,0,6,2] [9] [] t163599 = true := by
  decide +kernel
def t163598 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163598_ok : checkTreeNode 11 72 12 [1,3,0,7,10,5,0,0,6,2] [11,9] [] t163598 = true := by
  decide +kernel
def t127175 : CertTree := (.branch false t163684 [(2,t163685),(5,t163686),(7,t163687)])
theorem t127175_ok : checkTreeNode 11 72 11 [1,3,0,9,7,0,5,0,8,2] [6] [] t127175 = true := by
  dsimp only [t127175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163684_ok,t163685_ok,t163686_ok,t163687_ok]
  decide +kernel
def t127174 : CertTree := (.conflictDup 4 6 7 10)
theorem t127174_ok : checkTreeNode 11 72 11 [1,3,0,0,10,5,9,7,6,2] [] [] t127174 = true := by
  decide +kernel
def t127173 : CertTree := (.branch false t163681 [(2,t163682),(4,t163683)])
theorem t127173_ok : checkTreeNode 11 72 11 [1,3,0,10,0,5,9,7,6,2] [] [] t127173 = true := by
  dsimp only [t127173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163681_ok,t163682_ok,t163683_ok]
  decide +kernel
def t127172 : CertTree := (.conflictDup 1 3 7 9)
theorem t127172_ok : checkTreeNode 11 72 11 [1,3,10,0,0,5,9,7,6,2] [] [] t127172 = true := by
  decide +kernel
def t127171 : CertTree := (.dual 4 [(1,p 0x3cb24318818c2)] [])
theorem t127171_ok : checkTreeNode 11 72 11 [1,3,0,0,0,5,9,7,6,2] [10] [] t127171 = true := by
  decide +kernel
def t127170 : CertTree := (.conflictDup 5 7 7 10)
theorem t127170_ok : checkTreeNode 11 72 11 [1,3,0,0,9,5,10,7,6,2] [] [] t127170 = true := by
  decide +kernel
def t127169 : CertTree := (.branch false t163678 [(2,t163679),(6,t163680)])
theorem t127169_ok : checkTreeNode 11 72 11 [1,3,0,10,9,5,0,7,6,2] [] [] t127169 = true := by
  dsimp only [t127169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163678_ok,t163679_ok,t163680_ok]
  decide +kernel
def t127168 : CertTree := (.conflictDup 1 3 7 9)
theorem t127168_ok : checkTreeNode 11 72 11 [1,3,10,0,9,5,0,7,6,2] [] [] t127168 = true := by
  decide +kernel
def t127167 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t127167_ok : checkTreeNode 11 72 11 [1,3,0,0,9,5,0,7,6,2] [10] [] t127167 = true := by
  decide +kernel
def t127166 : CertTree := (.conflictDup 5 7 7 10)
theorem t127166_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,10,7,6,2] [] [] t127166 = true := by
  decide +kernel
def t127165 : CertTree := (.conflictDup 4 6 7 10)
theorem t127165_ok : checkTreeNode 11 72 11 [1,3,0,9,10,5,0,7,6,2] [] [] t127165 = true := by
  decide +kernel
def t127164 : CertTree := (.conflictDup 1 3 7 9)
theorem t127164_ok : checkTreeNode 11 72 11 [1,3,10,9,0,5,0,7,6,2] [] [] t127164 = true := by
  decide +kernel
def t127163 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t127163_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,0,7,6,2] [10] [] t127163 = true := by
  decide +kernel
def t127162 : CertTree := (.conflictDup 4 6 7 9)
theorem t127162_ok : checkTreeNode 11 72 11 [1,3,0,0,10,5,7,9,6,2] [] [] t127162 = true := by
  decide +kernel
def t127161 : CertTree := (.branch false t163675 [(2,t163676),(4,t163677)])
theorem t127161_ok : checkTreeNode 11 72 11 [1,3,0,10,0,5,7,9,6,2] [] [] t127161 = true := by
  dsimp only [t127161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163675_ok,t163676_ok,t163677_ok]
  decide +kernel
def t127160 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t127160_ok : checkTreeNode 11 72 11 [1,3,10,0,0,5,7,9,6,2] [] [] t127160 = true := by
  decide +kernel
def t127159 : CertTree := (.dual 4 [(1,p 0x3cb24318818c2)] [])
theorem t127159_ok : checkTreeNode 11 72 11 [1,3,0,0,0,5,7,9,6,2] [10] [] t127159 = true := by
  decide +kernel
def t127158 : CertTree := (.branch false t163672 [(2,t163673),(3,t163674)])
theorem t127158_ok : checkTreeNode 11 72 11 [1,3,0,0,9,5,7,10,6,2] [] [] t127158 = true := by
  dsimp only [t127158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163672_ok,t163673_ok,t163674_ok]
  decide +kernel
def t127157 : CertTree := (.branch false t163669 [(2,t163670),(7,t163671)])
theorem t127157_ok : checkTreeNode 11 72 11 [1,3,0,10,9,5,7,0,6,2] [] [] t127157 = true := by
  dsimp only [t127157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163669_ok,t163670_ok,t163671_ok]
  decide +kernel
def t127156 : CertTree := (.conflictDup 0 3 4 6)
theorem t127156_ok : checkTreeNode 11 72 11 [1,3,10,0,9,5,7,0,6,2] [] [] t127156 = true := by
  decide +kernel
def t127155 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t127155_ok : checkTreeNode 11 72 11 [1,3,0,0,9,5,7,0,6,2] [10] [] t127155 = true := by
  decide +kernel
def t127154 : CertTree := (.branch false t163666 [(2,t163667),(4,t163668)])
theorem t127154_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,7,10,6,2] [] [] t127154 = true := by
  dsimp only [t127154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163666_ok,t163667_ok,t163668_ok]
  decide +kernel
def t127153 : CertTree := (.branch false t163663 [(2,t163664),(7,t163665)])
theorem t127153_ok : checkTreeNode 11 72 11 [1,3,0,9,10,5,7,0,6,2] [] [] t127153 = true := by
  dsimp only [t127153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163663_ok,t163664_ok,t163665_ok]
  decide +kernel
def t127152 : CertTree := (.branch false t163660 [(4,t163661),(7,t163662)])
theorem t127152_ok : checkTreeNode 11 72 11 [1,3,10,9,0,5,7,0,6,2] [] [] t127152 = true := by
  dsimp only [t127152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163660_ok,t163661_ok,t163662_ok]
  decide +kernel
def t127151 : CertTree := (.branch false t163656 [(2,t163657),(4,t163658),(7,t163659)])
theorem t127151_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,7,0,6,2] [10] [] t127151 = true := by
  dsimp only [t127151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163656_ok,t163657_ok,t163658_ok,t163659_ok]
  decide +kernel
def t127150 : CertTree := (.conflictDup 5 7 7 9)
theorem t127150_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,10,9,6,2] [] [] t127150 = true := by
  decide +kernel
def t127149 : CertTree := (.conflictDup 3 5 7 10)
theorem t127149_ok : checkTreeNode 11 72 11 [1,3,0,10,7,5,0,9,6,2] [] [] t127149 = true := by
  decide +kernel
def t127148 : CertTree := (.branch false t163653 [(3,t163654),(6,t163655)])
theorem t127148_ok : checkTreeNode 11 72 11 [1,3,10,0,7,5,0,9,6,2] [] [] t127148 = true := by
  dsimp only [t127148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163653_ok,t163654_ok,t163655_ok]
  decide +kernel
def t127147 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t127147_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,0,9,6,2] [10] [] t127147 = true := by
  decide +kernel
def t127146 : CertTree := (.branch false t163650 [(2,t163651),(3,t163652)])
theorem t127146_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,9,10,6,2] [] [] t127146 = true := by
  dsimp only [t127146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163650_ok,t163651_ok,t163652_ok]
  decide +kernel
def t127145 : CertTree := (.branch false t163647 [(2,t163648),(7,t163649)])
theorem t127145_ok : checkTreeNode 11 72 11 [1,3,0,10,7,5,9,0,6,2] [] [] t127145 = true := by
  dsimp only [t127145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163647_ok,t163648_ok,t163649_ok]
  decide +kernel
def t127144 : CertTree := (.conflictDup 0 3 5 7)
theorem t127144_ok : checkTreeNode 11 72 11 [1,3,10,0,7,5,9,0,6,2] [] [] t127144 = true := by
  decide +kernel
def t127143 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t127143_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,9,0,6,2] [10] [] t127143 = true := by
  decide +kernel
def t127142 : CertTree := (.conflictDup 3 5 7 9)
theorem t127142_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,10,6,2] [] [] t127142 = true := by
  decide +kernel
def t127141 : CertTree := (.branch false t163644 [(2,t163645),(7,t163646)])
theorem t127141_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,10,0,6,2] [] [] t127141 = true := by
  dsimp only [t127141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163644_ok,t163645_ok,t163646_ok]
  decide +kernel
def t127140 : CertTree := (.branch false t163641 [(6,t163642),(7,t163643)])
theorem t127140_ok : checkTreeNode 11 72 11 [1,3,10,9,7,5,0,0,6,2] [] [] t127140 = true := by
  dsimp only [t127140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163641_ok,t163642_ok,t163643_ok]
  decide +kernel
def t127139 : CertTree := (.branch false t163637 [(2,t163638),(6,t163639),(7,t163640)])
theorem t127139_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,0,0,6,2] [10] [] t127139 = true := by
  dsimp only [t127139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163637_ok,t163638_ok,t163639_ok,t163640_ok]
  decide +kernel
def t127138 : CertTree := (.conflictDup 5 7 7 9)
theorem t127138_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,10,9,6,2] [] [] t127138 = true := by
  decide +kernel
def t127137 : CertTree := (.conflictDup 3 5 7 10)
theorem t127137_ok : checkTreeNode 11 72 11 [1,3,0,7,10,5,0,9,6,2] [] [] t127137 = true := by
  decide +kernel
def t127136 : CertTree := (.conflictDup 2 4 7 10)
theorem t127136_ok : checkTreeNode 11 72 11 [1,3,10,7,0,5,0,9,6,2] [] [] t127136 = true := by
  decide +kernel
def t127135 : CertTree := (.branch false t163633 [(2,t163634),(4,t163635),(6,t163636)])
theorem t127135_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,0,9,6,2] [10] [] t127135 = true := by
  dsimp only [t127135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163633_ok,t163634_ok,t163635_ok,t163636_ok]
  decide +kernel
def t127134 : CertTree := (.branch false t163630 [(2,t163631),(4,t163632)])
theorem t127134_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,9,10,6,2] [] [] t127134 = true := by
  dsimp only [t127134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163630_ok,t163631_ok,t163632_ok]
  decide +kernel
def t127133 : CertTree := (.branch false t163627 [(2,t163628),(7,t163629)])
theorem t127133_ok : checkTreeNode 11 72 11 [1,3,0,7,10,5,9,0,6,2] [] [] t127133 = true := by
  dsimp only [t127133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163627_ok,t163628_ok,t163629_ok]
  decide +kernel
def t127132 : CertTree := (.conflictDup 0 3 5 7)
theorem t127132_ok : checkTreeNode 11 72 11 [1,3,10,7,0,5,9,0,6,2] [] [] t127132 = true := by
  decide +kernel
def t127131 : CertTree := (.branch false t163623 [(2,t163624),(4,t163625),(7,t163626)])
theorem t127131_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,9,0,6,2] [10] [] t127131 = true := by
  dsimp only [t127131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163623_ok,t163624_ok,t163625_ok,t163626_ok]
  decide +kernel
def t127130 : CertTree := (.conflictDup 3 5 7 9)
theorem t127130_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,10,6,2] [] [] t127130 = true := by
  decide +kernel
def t127129 : CertTree := (.branch false t163620 [(2,t163621),(7,t163622)])
theorem t127129_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,10,0,6,2] [] [] t127129 = true := by
  dsimp only [t127129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163620_ok,t163621_ok,t163622_ok]
  decide +kernel
def t127128 : CertTree := (.conflictDup 0 3 4 6)
theorem t127128_ok : checkTreeNode 11 72 11 [1,3,10,7,9,5,0,0,6,2] [] [] t127128 = true := by
  decide +kernel
def t127127 : CertTree := (.branch false t163616 [(2,t163617),(6,t163618),(7,t163619)])
theorem t127127_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,0,0,6,2] [10] [] t127127 = true := by
  dsimp only [t127127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163616_ok,t163617_ok,t163618_ok,t163619_ok]
  decide +kernel
def t127126 : CertTree := (.conflictDup 2 4 7 9)
theorem t127126_ok : checkTreeNode 11 72 11 [1,3,9,7,0,5,0,10,6,2] [] [] t127126 = true := by
  decide +kernel
def t127125 : CertTree := (.branch false t163613 [(4,t163614),(7,t163615)])
theorem t127125_ok : checkTreeNode 11 72 11 [1,3,9,7,0,5,10,0,6,2] [] [] t127125 = true := by
  dsimp only [t127125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163613_ok,t163614_ok,t163615_ok]
  decide +kernel
def t127124 : CertTree := (.branch false t163610 [(6,t163611),(7,t163612)])
theorem t127124_ok : checkTreeNode 11 72 11 [1,3,9,7,10,5,0,0,6,2] [] [] t127124 = true := by
  dsimp only [t127124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163610_ok,t163611_ok,t163612_ok]
  decide +kernel
def t127123 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t127123_ok : checkTreeNode 11 72 11 [1,3,9,7,0,5,0,0,6,2] [10] [] t127123 = true := by
  decide +kernel
def t127122 : CertTree := (.branch false t163606 [(2,t163607),(4,t163608),(6,t163609)])
theorem t127122_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,0,10,6,2] [9] [] t127122 = true := by
  dsimp only [t127122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163606_ok,t163607_ok,t163608_ok,t163609_ok]
  decide +kernel
def t127121 : CertTree := (.branch false t163602 [(2,t163603),(4,t163604),(7,t163605)])
theorem t127121_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,10,0,6,2] [9] [] t127121 = true := by
  dsimp only [t127121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163602_ok,t163603_ok,t163604_ok,t163605_ok]
  decide +kernel
def t127120 : CertTree := (.branch false t163598 [(2,t163599),(6,t163600),(7,t163601)])
theorem t127120_ok : checkTreeNode 11 72 11 [1,3,0,7,10,5,0,0,6,2] [9] [] t127120 = true := by
  dsimp only [t127120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163598_ok,t163599_ok,t163600_ok,t163601_ok]
  decide +kernel
def t127119 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t127119_ok : checkTreeNode 11 72 11 [1,3,10,7,0,5,0,0,6,2] [9] [] t127119 = true := by
  decide +kernel
def t127118 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127118_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,0,0,6,2] [10,9] [] t127118 = true := by
  decide +kernel
def t87935 : CertTree := (.dual 10000 [(1429,p 0x78c628b24318818c2),(1428,p 0x68c628b1c318818c2),(2857,p 0x63182108)] [])
theorem t87935_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,5,9,8,2] [6] [] t87935 = true := by
  decide +kernel
def t87934 : CertTree := (.dual 10000 [(2222,p 0xa90838b1c318818c2),(1111,p 0x10840b1c318818c2),(3334,p 0x2108)] [])
theorem t87934_ok : checkTreeNode 11 72 10 [1,3,0,0,7,9,5,0,8,2] [6] [] t87934 = true := by
  decide +kernel
def t87933 : CertTree := (.advance 8 10 t127175)
theorem t87933_ok : checkTreeNode 11 72 10 [1,3,0,9,7,0,5,0,8,2] [6] [] t87933 = true := by
  dsimp only [t87933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127175_ok]
  decide +kernel
def t87932 : CertTree := (.dual 10003 [(1429,p 0x2a520e44731458841842082102),(2857,p 0x63182108)] [])
theorem t87932_ok : checkTreeNode 11 72 10 [1,3,9,0,7,0,5,0,8,2] [6] [] t87932 = true := by
  decide +kernel
def t87931 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87931_ok : checkTreeNode 11 72 10 [1,3,0,0,7,0,5,0,8,2] [9,6] [] t87931 = true := by
  decide +kernel
def t87930 : CertTree := (.branch false t127171 [(2,t127172),(3,t127173),(4,t127174)])
theorem t87930_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,9,7,6,2] [] [] t87930 = true := by
  dsimp only [t87930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127171_ok,t127172_ok,t127173_ok,t127174_ok]
  decide +kernel
def t87929 : CertTree := (.branch false t127167 [(2,t127168),(3,t127169),(6,t127170)])
theorem t87929_ok : checkTreeNode 11 72 10 [1,3,0,0,9,5,0,7,6,2] [] [] t87929 = true := by
  dsimp only [t87929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127167_ok,t127168_ok,t127169_ok,t127170_ok]
  decide +kernel
def t87928 : CertTree := (.branch false t127163 [(2,t127164),(4,t127165),(6,t127166)])
theorem t87928_ok : checkTreeNode 11 72 10 [1,3,0,9,0,5,0,7,6,2] [] [] t87928 = true := by
  dsimp only [t87928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127163_ok,t127164_ok,t127165_ok,t127166_ok]
  decide +kernel
def t87927 : CertTree := (.conflictDup 0 3 7 9)
theorem t87927_ok : checkTreeNode 11 72 10 [1,3,9,0,0,5,0,7,6,2] [] [] t87927 = true := by
  decide +kernel
def t87926 : CertTree := (.dual 10000 [(1429,p 0x2239cc34b24318818c2),(1428,p 0x1e39cc3491c318818c2),(2857,p 0x1ce7162108)] [])
theorem t87926_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,0,7,6,2] [9] [] t87926 = true := by
  decide +kernel
def t87925 : CertTree := (.branch false t127159 [(2,t127160),(3,t127161),(4,t127162)])
theorem t87925_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,7,9,6,2] [] [] t87925 = true := by
  dsimp only [t87925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127159_ok,t127160_ok,t127161_ok,t127162_ok]
  decide +kernel
def t87924 : CertTree := (.branch false t127155 [(2,t127156),(3,t127157),(7,t127158)])
theorem t87924_ok : checkTreeNode 11 72 10 [1,3,0,0,9,5,7,0,6,2] [] [] t87924 = true := by
  dsimp only [t87924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127155_ok,t127156_ok,t127157_ok,t127158_ok]
  decide +kernel
def t87923 : CertTree := (.branch false t127151 [(2,t127152),(4,t127153),(7,t127154)])
theorem t87923_ok : checkTreeNode 11 72 10 [1,3,0,9,0,5,7,0,6,2] [] [] t87923 = true := by
  dsimp only [t87923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127151_ok,t127152_ok,t127153_ok,t127154_ok]
  decide +kernel
def t87922 : CertTree := (.conflictDup 1 3 5 7)
theorem t87922_ok : checkTreeNode 11 72 10 [1,3,9,0,0,5,7,0,6,2] [] [] t87922 = true := by
  decide +kernel
def t87921 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t87921_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,7,0,6,2] [9] [] t87921 = true := by
  decide +kernel
def t87920 : CertTree := (.branch false t127147 [(2,t127148),(3,t127149),(6,t127150)])
theorem t87920_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,9,6,2] [] [] t87920 = true := by
  dsimp only [t87920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127147_ok,t127148_ok,t127149_ok,t127150_ok]
  decide +kernel
def t87919 : CertTree := (.branch false t127143 [(2,t127144),(3,t127145),(7,t127146)])
theorem t87919_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,9,0,6,2] [] [] t87919 = true := by
  dsimp only [t87919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127143_ok,t127144_ok,t127145_ok,t127146_ok]
  decide +kernel
def t87918 : CertTree := (.branch false t127139 [(2,t127140),(6,t127141),(7,t127142)])
theorem t87918_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,0,0,6,2] [] [] t87918 = true := by
  dsimp only [t87918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127139_ok,t127140_ok,t127141_ok,t127142_ok]
  decide +kernel
def t87917 : CertTree := (.conflictDup 1 3 4 6)
theorem t87917_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,0,0,6,2] [] [] t87917 = true := by
  decide +kernel
def t87916 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t87916_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,0,0,6,2] [9] [] t87916 = true := by
  decide +kernel
def t87915 : CertTree := (.branch false t127135 [(2,t127136),(4,t127137),(6,t127138)])
theorem t87915_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,9,6,2] [] [] t87915 = true := by
  dsimp only [t87915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127135_ok,t127136_ok,t127137_ok,t127138_ok]
  decide +kernel
def t87914 : CertTree := (.branch false t127131 [(2,t127132),(4,t127133),(7,t127134)])
theorem t87914_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,9,0,6,2] [] [] t87914 = true := by
  dsimp only [t87914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127131_ok,t127132_ok,t127133_ok,t127134_ok]
  decide +kernel
def t87913 : CertTree := (.branch false t127127 [(2,t127128),(6,t127129),(7,t127130)])
theorem t87913_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,0,0,6,2] [] [] t87913 = true := by
  dsimp only [t87913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127127_ok,t127128_ok,t127129_ok,t127130_ok]
  decide +kernel
def t87912 : CertTree := (.branch false t127123 [(4,t127124),(6,t127125),(7,t127126)])
theorem t87912_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,0,0,6,2] [] [] t87912 = true := by
  dsimp only [t87912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127123_ok,t127124_ok,t127125_ok,t127126_ok]
  decide +kernel
def t87911 : CertTree := (.branch false t127118 [(2,t127119),(4,t127120),(6,t127121),(7,t127122)])
theorem t87911_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,0,0,6,2] [9] [] t87911 = true := by
  dsimp only [t87911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127118_ok,t127119_ok,t127120_ok,t127121_ok,t127122_ok]
  decide +kernel
def t52744 : CertTree := (.branch false t87931 [(2,t87932),(3,t87933),(5,t87934),(7,t87935)])
theorem t52744_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,5,0,8,2] [6] [] t52744 = true := by
  dsimp only [t52744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87931_ok,t87932_ok,t87933_ok,t87934_ok,t87935_ok]
  decide +kernel
def t52743 : CertTree := (.dual 10002 [(333,p 0xa94940a49c890628d2c418820c2),(1000,p 0xa94940a49c88e628d2c418820c2),(334,p 0x54a4a0524e44731458e18c4)] [])
theorem t52743_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,5,8,0,2] [6] [] t52743 = true := by
  decide +kernel
def t52742 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t52742_ok : checkTreeNode 11 72 9 [1,3,0,0,7,8,5,0,0,2] [6] [] t52742 = true := by
  decide +kernel
def t52741 : CertTree := (.dual 10000 [(370,p 0xaaa520e4c831439882c518828c2),(741,p 0xaaa520e44731439882c518828c2),(1482,p 0x548420318c)] [])
theorem t52741_ok : checkTreeNode 11 72 9 [1,3,0,8,7,0,5,0,0,2] [6] [] t52741 = true := by
  decide +kernel
def t52740 : CertTree := (.dual 8 [(1,p 0xaaa520e44731468a41842082102),(1,p 0x2a42103463142108)] [])
theorem t52740_ok : checkTreeNode 11 72 9 [1,3,8,0,7,0,5,0,0,2] [6] [] t52740 = true := by
  decide +kernel
def t52739 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t52739_ok : checkTreeNode 11 72 9 [1,3,0,0,7,0,5,0,0,2] [8,6] [] t52739 = true := by
  decide +kernel
def t52738 : CertTree := (.branch false t87926 [(2,t87927),(3,t87928),(4,t87929),(6,t87930)])
theorem t52738_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,0,7,6,2] [] [] t52738 = true := by
  dsimp only [t52738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87926_ok,t87927_ok,t87928_ok,t87929_ok,t87930_ok]
  decide +kernel
def t52737 : CertTree := (.branch false t87921 [(2,t87922),(3,t87923),(4,t87924),(7,t87925)])
theorem t52737_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,7,0,6,2] [] [] t52737 = true := by
  dsimp only [t52737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87921_ok,t87922_ok,t87923_ok,t87924_ok,t87925_ok]
  decide +kernel
def t52736 : CertTree := (.branch false t87916 [(2,t87917),(3,t87918),(6,t87919),(7,t87920)])
theorem t52736_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,0,0,6,2] [] [] t52736 = true := by
  dsimp only [t52736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87916_ok,t87917_ok,t87918_ok,t87919_ok,t87920_ok]
  decide +kernel
def t52735 : CertTree := (.branch false t87911 [(2,t87912),(4,t87913),(6,t87914),(7,t87915)])
theorem t52735_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,0,0,6,2] [] [] t52735 = true := by
  dsimp only [t52735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87911_ok,t87912_ok,t87913_ok,t87914_ok,t87915_ok]
  decide +kernel
def t26988 : CertTree := (.dual 1 [(1,p 0x21081a59218c6)] [])
theorem t26988_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,0,7,2] [6] [] t26988 = true := by
  decide +kernel
def t26987 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t26987_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,7,0,2] [6] [] t26987 = true := by
  decide +kernel
def t26986 : CertTree := (.dual 9 [(1,p 0x1554941c420c3cd24418820c2),(1,p 0xaa2420e34b1c318818c2),(1,p 0x152108162108)] [])
theorem t26986_ok : checkTreeNode 11 72 8 [1,3,0,0,0,7,5,0,0,2] [6] [] t26986 = true := by
  decide +kernel
def t26985 : CertTree := (.branch false t52739 [(2,t52740),(3,t52741),(5,t52742),(7,t52743),(8,t52744)])
theorem t26985_ok : checkTreeNode 11 72 8 [1,3,0,0,7,0,5,0,0,2] [6] [] t26985 = true := by
  dsimp only [t26985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52739_ok,t52740_ok,t52741_ok,t52742_ok,t52743_ok,t52744_ok]
  decide +kernel
def t26984 : CertTree := (.dual 10003 [(714,p 0x1554a41c89e39482c418820c2),(715,p 0x1554a41c89e31482c418820c2),(714,p 0x29291a294a)] [])
theorem t26984_ok : checkTreeNode 11 72 8 [1,3,0,7,0,0,5,0,0,2] [6] [] t26984 = true := by
  decide +kernel
def t26983 : CertTree := (.dual 8 [(1,p 0x1554a41c89e68a41842082102),(1,p 0x54842069a2108)] [])
theorem t26983_ok : checkTreeNode 11 72 8 [1,3,7,0,0,0,5,0,0,2] [6] [] t26983 = true := by
  decide +kernel
def t26982 : CertTree := (.dual 30 [(1,p 0x2aa94839544f34518828c2),(2,p 0x2aa9483913cd2c418820c2),(2,p 0xa94840f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t26982_ok : checkTreeNode 11 72 8 [1,3,0,0,0,0,5,0,0,2] [7,6] [] t26982 = true := by
  decide +kernel
def t26981 : CertTree := (.advance 8 10 t52738)
theorem t26981_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,7,6,2] [] [] t26981 = true := by
  dsimp only [t26981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52738_ok]
  decide +kernel
def t26980 : CertTree := (.advance 8 10 t52737)
theorem t26980_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,7,0,6,2] [] [] t26980 = true := by
  dsimp only [t26980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52737_ok]
  decide +kernel
def t26979 : CertTree := (.advance 8 10 t52736)
theorem t26979_ok : checkTreeNode 11 72 8 [1,3,0,0,7,5,0,0,6,2] [] [] t26979 = true := by
  dsimp only [t26979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52736_ok]
  decide +kernel
def t26978 : CertTree := (.advance 8 10 t52735)
theorem t26978_ok : checkTreeNode 11 72 8 [1,3,0,7,0,5,0,0,6,2] [] [] t26978 = true := by
  dsimp only [t26978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52735_ok]
  decide +kernel
def t26977 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t26977_ok : checkTreeNode 11 72 8 [1,3,7,0,0,5,0,0,6,2] [] [] t26977 = true := by
  decide +kernel
def t26976 : CertTree := (.dual 1 [(1,p 0x44739c59218c6)] [])
theorem t26976_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,0,0,6,2] [7] [] t26976 = true := by
  decide +kernel
def t11087 : CertTree := (.branch false t26982 [(2,t26983),(3,t26984),(4,t26985),(5,t26986),(7,t26987),(8,t26988)])
theorem t11087_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,5,0,0,2] [6] [] t11087 = true := by
  dsimp only [t11087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26982_ok,t26983_ok,t26984_ok,t26985_ok,t26986_ok,t26987_ok,t26988_ok]
  decide +kernel
def t11086 : CertTree := (.branch false t26976 [(2,t26977),(3,t26978),(4,t26979),(6,t26980),(7,t26981)])
theorem t11086_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,0,0,6,2] [] [] t11086 = true := by
  dsimp only [t11086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26976_ok,t26977_ok,t26978_ok,t26979_ok,t26980_ok,t26981_ok]
  decide +kernel
end Pure11L72
