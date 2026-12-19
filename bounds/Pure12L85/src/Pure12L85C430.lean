import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208153 : CertTree := (.conflictDup 0 5 7 11)
theorem t208153_ok : checkTreeNode 12 85 16 [1,2,15,8,6,4,13,11,9,7,5] [] [] t208153 = true := by
  decide +kernel
def t208152 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208152_ok : checkTreeNode 12 85 16 [1,2,0,8,6,4,13,11,9,7,5] [15] [] t208152 = true := by
  decide +kernel
def t201643 : CertTree := (.branch false t208152 [(2,t208153)])
theorem t201643_ok : checkTreeNode 12 85 15 [1,2,0,8,6,4,13,11,9,7,5] [] [] t201643 = true := by
  dsimp only [t201643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208152_ok,t208153_ok]
  decide +kernel
def t186600 : CertTree := (.advance 3 5 t201643)
theorem t186600_ok : checkTreeNode 12 85 14 [1,2,0,8,6,4,13,11,9,7,5] [] [] t186600 = true := by
  dsimp only [t186600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201643_ok]
  decide +kernel
def t186599 : CertTree := (.conflictDup 2 4 8 11)
theorem t186599_ok : checkTreeNode 12 85 14 [1,2,13,8,6,4,0,11,9,7,5] [] [] t186599 = true := by
  decide +kernel
def t186598 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186598_ok : checkTreeNode 12 85 14 [1,2,0,8,6,4,0,11,9,7,5] [13] [] t186598 = true := by
  decide +kernel
def t157766 : CertTree := (.branch false t186598 [(2,t186599),(6,t186600)])
theorem t157766_ok : checkTreeNode 12 85 13 [1,2,0,8,6,4,0,11,9,7,5] [] [] t157766 = true := by
  dsimp only [t157766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186598_ok,t186599_ok,t186600_ok]
  decide +kernel
def t157765 : CertTree := (.conflictDup 5 7 7 9)
theorem t157765_ok : checkTreeNode 12 85 13 [1,2,0,11,6,4,12,9,7,8,5] [] [] t157765 = true := by
  decide +kernel
def t157764 : CertTree := (.conflictDup 0 3 8 10)
theorem t157764_ok : checkTreeNode 12 85 13 [1,2,12,11,6,4,0,9,7,8,5] [] [] t157764 = true := by
  decide +kernel
def t157763 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157763_ok : checkTreeNode 12 85 13 [1,2,0,11,6,4,0,9,7,8,5] [12] [] t157763 = true := by
  decide +kernel
def t117865 : CertTree := (.conflictDup 6 8 8 11)
theorem t117865_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,11,9,8,7,5] [] [] t117865 = true := by
  decide +kernel
def t117864 : CertTree := (.conflictDup 3 5 7 9)
theorem t117864_ok : checkTreeNode 12 85 12 [1,2,0,11,6,4,0,9,8,7,5] [] [] t117864 = true := by
  decide +kernel
def t117863 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t117863_ok : checkTreeNode 12 85 12 [1,2,11,0,6,4,0,9,8,7,5] [] [] t117863 = true := by
  decide +kernel
def t117862 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117862_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,0,9,8,7,5] [11] [] t117862 = true := by
  decide +kernel
def t117861 : CertTree := (.conflictDup 4 7 8 11)
theorem t117861_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,11,8,9,7,5] [] [] t117861 = true := by
  decide +kernel
def t117860 : CertTree := (.conflictDup 3 6 8 11)
theorem t117860_ok : checkTreeNode 12 85 12 [1,2,0,11,6,4,0,8,9,7,5] [] [] t117860 = true := by
  decide +kernel
def t117859 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t117859_ok : checkTreeNode 12 85 12 [1,2,11,0,6,4,0,8,9,7,5] [] [] t117859 = true := by
  decide +kernel
def t117858 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117858_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,0,8,9,7,5] [11] [] t117858 = true := by
  decide +kernel
def t117857 : CertTree := (.advance 9 11 t157766)
theorem t117857_ok : checkTreeNode 12 85 12 [1,2,0,8,6,4,0,11,9,7,5] [] [] t117857 = true := by
  dsimp only [t117857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157766_ok]
  decide +kernel
def t117856 : CertTree := (.conflictDup 4 7 8 11)
theorem t117856_ok : checkTreeNode 12 85 12 [1,2,0,8,6,4,11,0,9,7,5] [] [] t117856 = true := by
  decide +kernel
def t117855 : CertTree := (.conflictDup 1 4 8 11)
theorem t117855_ok : checkTreeNode 12 85 12 [1,2,11,8,6,4,0,0,9,7,5] [] [] t117855 = true := by
  decide +kernel
def t117854 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t117854_ok : checkTreeNode 12 85 12 [1,2,0,8,6,4,0,0,9,7,5] [11] [] t117854 = true := by
  decide +kernel
def t117853 : CertTree := (.conflictDup 6 8 8 11)
theorem t117853_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,11,9,7,8,5] [] [] t117853 = true := by
  decide +kernel
def t117852 : CertTree := (.branch false t157763 [(2,t157764),(6,t157765)])
theorem t117852_ok : checkTreeNode 12 85 12 [1,2,0,11,6,4,0,9,7,8,5] [] [] t117852 = true := by
  dsimp only [t117852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157763_ok,t157764_ok,t157765_ok]
  decide +kernel
def t117851 : CertTree := (.conflictDup 1 3 9 11)
theorem t117851_ok : checkTreeNode 12 85 12 [1,2,11,0,6,4,0,9,7,8,5] [] [] t117851 = true := by
  decide +kernel
def t117850 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117850_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,0,9,7,8,5] [11] [] t117850 = true := by
  decide +kernel
def t117849 : CertTree := (.conflictDup 4 7 8 11)
theorem t117849_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,11,8,7,9,5] [] [] t117849 = true := by
  decide +kernel
def t117848 : CertTree := (.conflictDup 3 6 8 11)
theorem t117848_ok : checkTreeNode 12 85 12 [1,2,0,11,6,4,0,8,7,9,5] [] [] t117848 = true := by
  decide +kernel
def t117847 : CertTree := (.conflictDup 0 3 9 11)
theorem t117847_ok : checkTreeNode 12 85 12 [1,2,11,0,6,4,0,8,7,9,5] [] [] t117847 = true := by
  decide +kernel
def t117846 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117846_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,0,8,7,9,5] [11] [] t117846 = true := by
  decide +kernel
def t117845 : CertTree := (.conflictDup 5 8 8 11)
theorem t117845_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,11,7,9,8,5] [] [] t117845 = true := by
  decide +kernel
def t117844 : CertTree := (.conflictDup 3 5 8 10)
theorem t117844_ok : checkTreeNode 12 85 12 [1,2,0,11,6,4,0,7,9,8,5] [] [] t117844 = true := by
  decide +kernel
def t117843 : CertTree := (.conflictDup 1 3 9 11)
theorem t117843_ok : checkTreeNode 12 85 12 [1,2,11,0,6,4,0,7,9,8,5] [] [] t117843 = true := by
  decide +kernel
def t117842 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117842_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,0,7,9,8,5] [11] [] t117842 = true := by
  decide +kernel
def t117841 : CertTree := (.conflictDup 5 8 8 11)
theorem t117841_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,11,7,8,9,5] [] [] t117841 = true := by
  decide +kernel
def t117840 : CertTree := (.conflictDup 3 5 8 10)
theorem t117840_ok : checkTreeNode 12 85 12 [1,2,0,11,6,4,0,7,8,9,5] [] [] t117840 = true := by
  decide +kernel
def t117839 : CertTree := (.conflictDup 0 3 9 11)
theorem t117839_ok : checkTreeNode 12 85 12 [1,2,11,0,6,4,0,7,8,9,5] [] [] t117839 = true := by
  decide +kernel
def t117838 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117838_ok : checkTreeNode 12 85 12 [1,2,0,0,6,4,0,7,8,9,5] [11] [] t117838 = true := by
  decide +kernel
def t117837 : CertTree := (.conflictDup 3 7 7 11)
theorem t117837_ok : checkTreeNode 12 85 12 [1,2,0,6,9,4,11,8,10,7,5] [] [] t117837 = true := by
  decide +kernel
def t117836 : CertTree := (.conflictDup 2 4 8 10)
theorem t117836_ok : checkTreeNode 12 85 12 [1,2,11,6,9,4,0,8,10,7,5] [] [] t117836 = true := by
  decide +kernel
def t117835 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t117835_ok : checkTreeNode 12 85 12 [1,2,0,6,9,4,0,8,10,7,5] [11] [] t117835 = true := by
  decide +kernel
def t79664 : CertTree := (.branch false t117862 [(2,t117863),(3,t117864),(6,t117865)])
theorem t79664_ok : checkTreeNode 12 85 11 [1,2,0,0,6,4,0,9,8,7,5] [] [] t79664 = true := by
  dsimp only [t79664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117862_ok,t117863_ok,t117864_ok,t117865_ok]
  decide +kernel
def t79663 : CertTree := (.branch false t117858 [(2,t117859),(3,t117860),(6,t117861)])
theorem t79663_ok : checkTreeNode 12 85 11 [1,2,0,0,6,4,0,8,9,7,5] [] [] t79663 = true := by
  dsimp only [t79663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117858_ok,t117859_ok,t117860_ok,t117861_ok]
  decide +kernel
def t79662 : CertTree := (.branch false t117854 [(2,t117855),(6,t117856),(7,t117857)])
theorem t79662_ok : checkTreeNode 12 85 11 [1,2,0,8,6,4,0,0,9,7,5] [] [] t79662 = true := by
  dsimp only [t79662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117854_ok,t117855_ok,t117856_ok,t117857_ok]
  decide +kernel
def t79661 : CertTree := (.branch false t117850 [(2,t117851),(3,t117852),(6,t117853)])
theorem t79661_ok : checkTreeNode 12 85 11 [1,2,0,0,6,4,0,9,7,8,5] [] [] t79661 = true := by
  dsimp only [t79661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117850_ok,t117851_ok,t117852_ok,t117853_ok]
  decide +kernel
def t79660 : CertTree := (.branch false t117846 [(2,t117847),(3,t117848),(6,t117849)])
theorem t79660_ok : checkTreeNode 12 85 11 [1,2,0,0,6,4,0,8,7,9,5] [] [] t79660 = true := by
  dsimp only [t79660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117846_ok,t117847_ok,t117848_ok,t117849_ok]
  decide +kernel
def t79659 : CertTree := (.branch false t117842 [(2,t117843),(3,t117844),(6,t117845)])
theorem t79659_ok : checkTreeNode 12 85 11 [1,2,0,0,6,4,0,7,9,8,5] [] [] t79659 = true := by
  dsimp only [t79659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117842_ok,t117843_ok,t117844_ok,t117845_ok]
  decide +kernel
def t79658 : CertTree := (.branch false t117838 [(2,t117839),(3,t117840),(6,t117841)])
theorem t79658_ok : checkTreeNode 12 85 11 [1,2,0,0,6,4,0,7,8,9,5] [] [] t79658 = true := by
  dsimp only [t79658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117838_ok,t117839_ok,t117840_ok,t117841_ok]
  decide +kernel
def t79657 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t79657_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,10,9,8,7,5] [] [] t79657 = true := by
  decide +kernel
def t79656 : CertTree := (.conflictDup 3 6 8 11)
theorem t79656_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,0,9,8,7,5] [] [] t79656 = true := by
  decide +kernel
def t79655 : CertTree := (.conflictDup 1 3 9 11)
theorem t79655_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,0,9,8,7,5] [] [] t79655 = true := by
  decide +kernel
def t79654 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79654_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,0,9,8,7,5] [10] [] t79654 = true := by
  decide +kernel
def t79653 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t79653_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,9,10,8,7,5] [] [] t79653 = true := by
  decide +kernel
def t79652 : CertTree := (.conflictDup 3 6 8 11)
theorem t79652_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,9,0,8,7,5] [] [] t79652 = true := by
  decide +kernel
def t79651 : CertTree := (.conflictDup 1 3 9 11)
theorem t79651_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,9,0,8,7,5] [] [] t79651 = true := by
  decide +kernel
def t79650 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79650_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,9,0,8,7,5] [10] [] t79650 = true := by
  decide +kernel
def t79649 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t79649_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,10,8,9,7,5] [] [] t79649 = true := by
  decide +kernel
def t79648 : CertTree := (.conflictDup 3 5 8 10)
theorem t79648_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,0,8,9,7,5] [] [] t79648 = true := by
  decide +kernel
def t79647 : CertTree := (.conflictDup 1 3 9 11)
theorem t79647_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,0,8,9,7,5] [] [] t79647 = true := by
  decide +kernel
def t79646 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79646_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,0,8,9,7,5] [10] [] t79646 = true := by
  decide +kernel
def t79645 : CertTree := (.conflictDup 6 8 8 10)
theorem t79645_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,9,8,10,7,5] [] [] t79645 = true := by
  decide +kernel
def t79644 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79644_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,9,8,0,7,5] [] [] t79644 = true := by
  decide +kernel
def t79643 : CertTree := (.conflictDup 1 3 9 11)
theorem t79643_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,9,8,0,7,5] [] [] t79643 = true := by
  decide +kernel
def t79642 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79642_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,9,8,0,7,5] [10] [] t79642 = true := by
  decide +kernel
def t79641 : CertTree := (.branch false t117835 [(2,t117836),(6,t117837)])
theorem t79641_ok : checkTreeNode 12 85 11 [1,2,0,6,9,4,0,8,10,7,5] [] [] t79641 = true := by
  dsimp only [t79641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117835_ok,t117836_ok,t117837_ok]
  decide +kernel
def t79640 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t79640_ok : checkTreeNode 12 85 11 [1,2,0,6,9,4,10,8,0,7,5] [] [] t79640 = true := by
  decide +kernel
def t79639 : CertTree := (.conflictDup 1 3 9 11)
theorem t79639_ok : checkTreeNode 12 85 11 [1,2,10,6,9,4,0,8,0,7,5] [] [] t79639 = true := by
  decide +kernel
def t79638 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79638_ok : checkTreeNode 12 85 11 [1,2,0,6,9,4,0,8,0,7,5] [10] [] t79638 = true := by
  decide +kernel
def t79637 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79637_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,10,9,7,8,5] [] [] t79637 = true := by
  decide +kernel
def t79636 : CertTree := (.conflictDup 3 6 8 11)
theorem t79636_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,0,9,7,8,5] [] [] t79636 = true := by
  decide +kernel
def t79635 : CertTree := (.conflictDup 0 3 9 11)
theorem t79635_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,0,9,7,8,5] [] [] t79635 = true := by
  decide +kernel
def t79634 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79634_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,0,9,7,8,5] [10] [] t79634 = true := by
  decide +kernel
def t79633 : CertTree := (.conflictDup 5 7 9 11)
theorem t79633_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,10,8,7,9,5] [] [] t79633 = true := by
  decide +kernel
def t79632 : CertTree := (.conflictDup 4 6 9 11)
theorem t79632_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,0,8,7,9,5] [] [] t79632 = true := by
  decide +kernel
def t79631 : CertTree := (.conflictDup 2 4 8 10)
theorem t79631_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,0,8,7,9,5] [] [] t79631 = true := by
  decide +kernel
def t79630 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79630_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,0,8,7,9,5] [10] [] t79630 = true := by
  decide +kernel
def t79629 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79629_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,8,10,7,9,5] [] [] t79629 = true := by
  decide +kernel
def t79628 : CertTree := (.conflictDup 4 6 9 11)
theorem t79628_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,8,0,7,9,5] [] [] t79628 = true := by
  decide +kernel
def t79627 : CertTree := (.conflictDup 2 4 8 10)
theorem t79627_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,8,0,7,9,5] [] [] t79627 = true := by
  decide +kernel
def t79626 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79626_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,8,0,7,9,5] [10] [] t79626 = true := by
  decide +kernel
def t79625 : CertTree := (.conflictDup 6 8 8 10)
theorem t79625_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,10,7,9,8,5] [] [] t79625 = true := by
  decide +kernel
def t79624 : CertTree := (.conflictDup 3 5 7 9)
theorem t79624_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,0,7,9,8,5] [] [] t79624 = true := by
  decide +kernel
def t79623 : CertTree := (.conflictDup 0 3 9 11)
theorem t79623_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,0,7,9,8,5] [] [] t79623 = true := by
  decide +kernel
def t79622 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79622_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,0,7,9,8,5] [10] [] t79622 = true := by
  decide +kernel
def t79621 : CertTree := (.conflictDup 5 7 9 11)
theorem t79621_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,10,7,8,9,5] [] [] t79621 = true := by
  decide +kernel
def t79620 : CertTree := (.conflictDup 4 6 9 11)
theorem t79620_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,0,7,8,9,5] [] [] t79620 = true := by
  decide +kernel
def t79619 : CertTree := (.dual 48 [(2,p 0xb9273111ca40c51852882942),(1,p 0x2641cc3c62902946),(2,p 0x1120e61e3148),(3,p 0x111ce61a2948),(1,p 0x739c294a)] [])
theorem t79619_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,0,7,8,9,5] [] [] t79619 = true := by
  decide +kernel
def t79618 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79618_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,0,7,8,9,5] [10] [] t79618 = true := by
  decide +kernel
def t79617 : CertTree := (.conflictDup 6 8 8 10)
theorem t79617_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,7,10,9,8,5] [] [] t79617 = true := by
  decide +kernel
def t79616 : CertTree := (.dual 15 [(1,p 0x172d0716830941442083c718838c2)] [])
theorem t79616_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,7,0,9,8,5] [] [] t79616 = true := by
  decide +kernel
def t79615 : CertTree := (.conflictDup 0 3 9 11)
theorem t79615_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,7,0,9,8,5] [] [] t79615 = true := by
  decide +kernel
def t79614 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79614_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,7,0,9,8,5] [10] [] t79614 = true := by
  decide +kernel
def t79613 : CertTree := (.dual 10001 [(1071,p 0x1e394824418820c2),(715,p 0x1e314824418818c2)] [])
theorem t79613_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,7,9,10,8,5] [] [] t79613 = true := by
  decide +kernel
def t79612 : CertTree := (.conflictDup 3 5 6 8)
theorem t79612_ok : checkTreeNode 12 85 11 [1,2,0,6,10,4,7,9,0,8,5] [] [] t79612 = true := by
  decide +kernel
def t79611 : CertTree := (.conflictDup 0 3 9 11)
theorem t79611_ok : checkTreeNode 12 85 11 [1,2,10,6,0,4,7,9,0,8,5] [] [] t79611 = true := by
  decide +kernel
def t79610 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79610_ok : checkTreeNode 12 85 11 [1,2,0,6,0,4,7,9,0,8,5] [10] [] t79610 = true := by
  decide +kernel
def t43769 : CertTree := (.advance 4 6 t79664)
theorem t43769_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,9,8,7,5] [] [] t43769 = true := by
  dsimp only [t43769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79664_ok]
  decide +kernel
def t43768 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t43768_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,9,0,8,7,5] [] [] t43768 = true := by
  decide +kernel
def t43767 : CertTree := (.conflictDup 3 5 8 10)
theorem t43767_ok : checkTreeNode 12 85 10 [1,2,0,9,6,4,0,0,8,7,5] [] [] t43767 = true := by
  decide +kernel
def t43766 : CertTree := (.conflictDup 0 3 9 11)
theorem t43766_ok : checkTreeNode 12 85 10 [1,2,9,0,6,4,0,0,8,7,5] [] [] t43766 = true := by
  decide +kernel
def t43765 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43765_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,0,8,7,5] [9] [] t43765 = true := by
  decide +kernel
def t43764 : CertTree := (.advance 4 6 t79663)
theorem t43764_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,8,9,7,5] [] [] t43764 = true := by
  dsimp only [t43764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79663_ok]
  decide +kernel
def t43763 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t43763_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,9,8,0,7,5] [] [] t43763 = true := by
  decide +kernel
def t43762 : CertTree := (.dual 9998 [(278,p 0x5cb4a0b94730939441c834618830c2),(555,p 0x5cb4a0a92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t43762_ok : checkTreeNode 12 85 10 [1,2,0,9,6,4,0,8,0,7,5] [] [] t43762 = true := by
  decide +kernel
def t43761 : CertTree := (.conflictDup 0 3 9 11)
theorem t43761_ok : checkTreeNode 12 85 10 [1,2,9,0,6,4,0,8,0,7,5] [] [] t43761 = true := by
  decide +kernel
def t43760 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43760_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,8,0,7,5] [9] [] t43760 = true := by
  decide +kernel
def t43759 : CertTree := (.advance 4 6 t79662)
theorem t43759_ok : checkTreeNode 12 85 10 [1,2,0,8,6,4,0,0,9,7,5] [] [] t43759 = true := by
  dsimp only [t43759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79662_ok]
  decide +kernel
def t43758 : CertTree := (.dual 10000 [(556,p 0x5cb4a0b94730939441c834618830c2),(277,p 0x5cb4a0990730839439c834618830c2),(1389,p 0x4a52)] [])
theorem t43758_ok : checkTreeNode 12 85 10 [1,2,0,8,6,4,0,9,0,7,5] [] [] t43758 = true := by
  decide +kernel
def t43757 : CertTree := (.dual 9998 [(833,p 0x2eb928389418420a34618830c2),(2500,p 0x264210),(834,p 0x4a52)] [])
theorem t43757_ok : checkTreeNode 12 85 10 [1,2,0,8,6,4,9,0,0,7,5] [] [] t43757 = true := by
  decide +kernel
def t43756 : CertTree := (.conflictDup 0 3 9 11)
theorem t43756_ok : checkTreeNode 12 85 10 [1,2,9,8,6,4,0,0,0,7,5] [] [] t43756 = true := by
  decide +kernel
def t43755 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t43755_ok : checkTreeNode 12 85 10 [1,2,0,8,6,4,0,0,0,7,5] [9] [] t43755 = true := by
  decide +kernel
def t43754 : CertTree := (.advance 4 6 t79661)
theorem t43754_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,9,7,8,5] [] [] t43754 = true := by
  dsimp only [t43754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79661_ok]
  decide +kernel
def t43753 : CertTree := (.conflictDup 5 7 9 11)
theorem t43753_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,9,0,7,8,5] [] [] t43753 = true := by
  decide +kernel
def t43752 : CertTree := (.conflictDup 3 5 8 10)
theorem t43752_ok : checkTreeNode 12 85 10 [1,2,0,9,6,4,0,0,7,8,5] [] [] t43752 = true := by
  decide +kernel
def t43751 : CertTree := (.dual 4 [(1,p 0x153c73983108),(1,p 0x113c73982108)] [])
theorem t43751_ok : checkTreeNode 12 85 10 [1,2,9,0,6,4,0,0,7,8,5] [] [] t43751 = true := by
  decide +kernel
def t43750 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43750_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,0,7,8,5] [9] [] t43750 = true := by
  decide +kernel
def t43749 : CertTree := (.advance 4 6 t79660)
theorem t43749_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,8,7,9,5] [] [] t43749 = true := by
  dsimp only [t43749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79660_ok]
  decide +kernel
def t43748 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43748_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,9,8,7,0,5] [] [] t43748 = true := by
  decide +kernel
def t43747 : CertTree := (.conflictDup 3 5 7 9)
theorem t43747_ok : checkTreeNode 12 85 10 [1,2,0,9,6,4,0,8,7,0,5] [] [] t43747 = true := by
  decide +kernel
def t43746 : CertTree := (.dual 10003 [(185,p 0xb96a48b520b96730939478c41862083102),(556,p 0xb96a48b520a94730939478c41862083102),(370,p 0x2e52923c73982108),(2593,p 0x5294)] [])
theorem t43746_ok : checkTreeNode 12 85 10 [1,2,9,0,6,4,0,8,7,0,5] [] [] t43746 = true := by
  decide +kernel
def t43745 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43745_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,8,7,0,5] [9] [] t43745 = true := by
  decide +kernel
def t43744 : CertTree := (.advance 4 6 t79659)
theorem t43744_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,7,9,8,5] [] [] t43744 = true := by
  dsimp only [t43744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79659_ok]
  decide +kernel
def t43743 : CertTree := (.conflictDup 5 7 9 11)
theorem t43743_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,9,7,0,8,5] [] [] t43743 = true := by
  decide +kernel
def t43742 : CertTree := (.dual 10000 [(556,p 0x5cb4a0b94730939441c834618830c2),(277,p 0x5cb4a0990730839439c834618830c2),(1389,p 0x4a52)] [])
theorem t43742_ok : checkTreeNode 12 85 10 [1,2,0,9,6,4,0,7,0,8,5] [] [] t43742 = true := by
  decide +kernel
def t43741 : CertTree := (.dual 9998 [(769,p 0x5cb4a0992730939478c41862083102),(2308,p 0x94a439ce),(769,p 0x4a52)] [])
theorem t43741_ok : checkTreeNode 12 85 10 [1,2,9,0,6,4,0,7,0,8,5] [] [] t43741 = true := by
  decide +kernel
def t43740 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43740_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,7,0,8,5] [9] [] t43740 = true := by
  decide +kernel
def t43739 : CertTree := (.advance 4 6 t79658)
theorem t43739_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,7,8,9,5] [] [] t43739 = true := by
  dsimp only [t43739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79658_ok]
  decide +kernel
def t43738 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t43738_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,9,7,8,0,5] [] [] t43738 = true := by
  decide +kernel
def t43737 : CertTree := (.conflictDup 3 5 7 9)
theorem t43737_ok : checkTreeNode 12 85 10 [1,2,0,9,6,4,0,7,8,0,5] [] [] t43737 = true := by
  decide +kernel
def t43736 : CertTree := (.dual 10003 [(185,p 0xb96a48b520b96730939478c41862083102),(556,p 0xb96a48b520a94730939478c41862083102),(370,p 0x2e52923c73982108),(2593,p 0x5294)] [])
theorem t43736_ok : checkTreeNode 12 85 10 [1,2,9,0,6,4,0,7,8,0,5] [] [] t43736 = true := by
  decide +kernel
def t43735 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t43735_ok : checkTreeNode 12 85 10 [1,2,0,0,6,4,0,7,8,0,5] [9] [] t43735 = true := by
  decide +kernel
def t43734 : CertTree := (.branch false t79654 [(2,t79655),(4,t79656),(6,t79657)])
theorem t43734_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,9,8,7,5] [] [] t43734 = true := by
  dsimp only [t43734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79654_ok,t79655_ok,t79656_ok,t79657_ok]
  decide +kernel
def t43733 : CertTree := (.branch false t79650 [(2,t79651),(4,t79652),(7,t79653)])
theorem t43733_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,9,0,8,7,5] [] [] t43733 = true := by
  dsimp only [t43733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79650_ok,t79651_ok,t79652_ok,t79653_ok]
  decide +kernel
def t43732 : CertTree := (.conflictDup 3 5 8 10)
theorem t43732_ok : checkTreeNode 12 85 10 [1,2,0,6,9,4,0,0,8,7,5] [] [] t43732 = true := by
  decide +kernel
def t43731 : CertTree := (.conflictDup 0 3 9 11)
theorem t43731_ok : checkTreeNode 12 85 10 [1,2,9,6,0,4,0,0,8,7,5] [] [] t43731 = true := by
  decide +kernel
def t43730 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43730_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,0,8,7,5] [9] [] t43730 = true := by
  decide +kernel
def t43729 : CertTree := (.branch false t79646 [(2,t79647),(4,t79648),(6,t79649)])
theorem t43729_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,8,9,7,5] [] [] t43729 = true := by
  dsimp only [t43729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79646_ok,t79647_ok,t79648_ok,t79649_ok]
  decide +kernel
def t43728 : CertTree := (.branch false t79642 [(2,t79643),(4,t79644),(8,t79645)])
theorem t43728_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,9,8,0,7,5] [] [] t43728 = true := by
  dsimp only [t43728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79642_ok,t79643_ok,t79644_ok,t79645_ok]
  decide +kernel
def t43727 : CertTree := (.branch false t79638 [(2,t79639),(6,t79640),(8,t79641)])
theorem t43727_ok : checkTreeNode 12 85 10 [1,2,0,6,9,4,0,8,0,7,5] [] [] t43727 = true := by
  dsimp only [t43727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79638_ok,t79639_ok,t79640_ok,t79641_ok]
  decide +kernel
def t43726 : CertTree := (.conflictDup 0 3 9 11)
theorem t43726_ok : checkTreeNode 12 85 10 [1,2,9,6,0,4,0,8,0,7,5] [] [] t43726 = true := by
  decide +kernel
def t43725 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43725_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,8,0,7,5] [9] [] t43725 = true := by
  decide +kernel
def t43724 : CertTree := (.branch false t79634 [(2,t79635),(4,t79636),(6,t79637)])
theorem t43724_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,9,7,8,5] [] [] t43724 = true := by
  dsimp only [t43724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79634_ok,t79635_ok,t79636_ok,t79637_ok]
  decide +kernel
def t43723 : CertTree := (.conflictDup 5 7 9 11)
theorem t43723_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,9,0,7,8,5] [] [] t43723 = true := by
  decide +kernel
def t43722 : CertTree := (.conflictDup 4 6 9 11)
theorem t43722_ok : checkTreeNode 12 85 10 [1,2,0,6,9,4,0,0,7,8,5] [] [] t43722 = true := by
  decide +kernel
def t43721 : CertTree := (.conflictDup 2 4 8 10)
theorem t43721_ok : checkTreeNode 12 85 10 [1,2,9,6,0,4,0,0,7,8,5] [] [] t43721 = true := by
  decide +kernel
def t43720 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43720_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,0,7,8,5] [9] [] t43720 = true := by
  decide +kernel
def t43719 : CertTree := (.branch false t79630 [(2,t79631),(4,t79632),(6,t79633)])
theorem t43719_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,8,7,9,5] [] [] t43719 = true := by
  dsimp only [t43719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79630_ok,t79631_ok,t79632_ok,t79633_ok]
  decide +kernel
def t43718 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43718_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,9,8,7,0,5] [] [] t43718 = true := by
  decide +kernel
def t43717 : CertTree := (.conflictDup 3 5 7 9)
theorem t43717_ok : checkTreeNode 12 85 10 [1,2,0,6,9,4,0,8,7,0,5] [] [] t43717 = true := by
  decide +kernel
def t43716 : CertTree := (.conflictDup 2 4 7 9)
theorem t43716_ok : checkTreeNode 12 85 10 [1,2,9,6,0,4,0,8,7,0,5] [] [] t43716 = true := by
  decide +kernel
def t43715 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t43715_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,8,7,0,5] [9] [] t43715 = true := by
  decide +kernel
def t43714 : CertTree := (.branch false t79626 [(2,t79627),(4,t79628),(7,t79629)])
theorem t43714_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,8,0,7,9,5] [] [] t43714 = true := by
  dsimp only [t43714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79626_ok,t79627_ok,t79628_ok,t79629_ok]
  decide +kernel
def t43713 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43713_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,8,9,7,0,5] [] [] t43713 = true := by
  decide +kernel
def t43712 : CertTree := (.dual 10001 [(303,p 0xb96a4972d0716830941442083c718838c2),(455,p 0x2e5a925c941c4a0c24418820c2),(454,p 0x2e5a924c841c420c24418820c2)] [])
theorem t43712_ok : checkTreeNode 12 85 10 [1,2,0,6,9,4,8,0,7,0,5] [] [] t43712 = true := by
  decide +kernel
def t43711 : CertTree := (.conflictDup 0 3 5 7)
theorem t43711_ok : checkTreeNode 12 85 10 [1,2,9,6,0,4,8,0,7,0,5] [] [] t43711 = true := by
  decide +kernel
def t43710 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t43710_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,8,0,7,0,5] [9] [] t43710 = true := by
  decide +kernel
def t43709 : CertTree := (.branch false t79622 [(2,t79623),(4,t79624),(6,t79625)])
theorem t43709_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,7,9,8,5] [] [] t43709 = true := by
  dsimp only [t43709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79622_ok,t79623_ok,t79624_ok,t79625_ok]
  decide +kernel
def t43708 : CertTree := (.conflictDup 5 7 9 11)
theorem t43708_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,9,7,0,8,5] [] [] t43708 = true := by
  decide +kernel
def t43707 : CertTree := (.conflictDup 4 6 9 11)
theorem t43707_ok : checkTreeNode 12 85 10 [1,2,0,6,9,4,0,7,0,8,5] [] [] t43707 = true := by
  decide +kernel
def t43706 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e3148),(714,p 0x992941120e61a3148)] [])
theorem t43706_ok : checkTreeNode 12 85 10 [1,2,9,6,0,4,0,7,0,8,5] [] [] t43706 = true := by
  decide +kernel
def t43705 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43705_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,7,0,8,5] [9] [] t43705 = true := by
  decide +kernel
def t43704 : CertTree := (.branch false t79618 [(2,t79619),(4,t79620),(6,t79621)])
theorem t43704_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,7,8,9,5] [] [] t43704 = true := by
  dsimp only [t43704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79618_ok,t79619_ok,t79620_ok,t79621_ok]
  decide +kernel
def t43703 : CertTree := (.dual 10002 [(294,p 0xb96a48b5205a8e2d4626414834618830c2),(882,p 0x2e5a922d481e314824418820c2),(295,p 0x2e5a922d481a314824318818c2)] [])
theorem t43703_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,9,7,8,0,5] [] [] t43703 = true := by
  decide +kernel
def t43702 : CertTree := (.conflictDup 3 5 7 9)
theorem t43702_ok : checkTreeNode 12 85 10 [1,2,0,6,9,4,0,7,8,0,5] [] [] t43702 = true := by
  decide +kernel
def t43701 : CertTree := (.conflictDup 2 4 7 9)
theorem t43701_ok : checkTreeNode 12 85 10 [1,2,9,6,0,4,0,7,8,0,5] [] [] t43701 = true := by
  decide +kernel
def t43700 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t43700_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,0,7,8,0,5] [9] [] t43700 = true := by
  decide +kernel
def t43699 : CertTree := (.branch false t79614 [(2,t79615),(4,t79616),(7,t79617)])
theorem t43699_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,7,0,9,8,5] [] [] t43699 = true := by
  dsimp only [t43699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79614_ok,t79615_ok,t79616_ok,t79617_ok]
  decide +kernel
def t43698 : CertTree := (.branch false t79610 [(2,t79611),(4,t79612),(8,t79613)])
theorem t43698_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,7,9,0,8,5] [] [] t43698 = true := by
  dsimp only [t43698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79610_ok,t79611_ok,t79612_ok,t79613_ok]
  decide +kernel
def t43697 : CertTree := (.conflictDup 4 6 9 11)
theorem t43697_ok : checkTreeNode 12 85 10 [1,2,0,6,9,4,7,0,0,8,5] [] [] t43697 = true := by
  decide +kernel
def t43696 : CertTree := (.conflictDup 1 3 5 7)
theorem t43696_ok : checkTreeNode 12 85 10 [1,2,9,6,0,4,7,0,0,8,5] [] [] t43696 = true := by
  decide +kernel
def t43695 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43695_ok : checkTreeNode 12 85 10 [1,2,0,6,0,4,7,0,0,8,5] [9] [] t43695 = true := by
  decide +kernel
def t22100 : CertTree := (.branch false t43765 [(2,t43766),(3,t43767),(6,t43768),(7,t43769)])
theorem t22100_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,0,8,7,5] [] [] t22100 = true := by
  dsimp only [t22100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43765_ok,t43766_ok,t43767_ok,t43768_ok,t43769_ok]
  decide +kernel
def t22099 : CertTree := (.branch false t43760 [(2,t43761),(3,t43762),(6,t43763),(8,t43764)])
theorem t22099_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,8,0,7,5] [] [] t22099 = true := by
  dsimp only [t22099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43760_ok,t43761_ok,t43762_ok,t43763_ok,t43764_ok]
  decide +kernel
def t22098 : CertTree := (.conflictDup 5 7 9 11)
theorem t22098_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,8,0,0,7,5] [] [] t22098 = true := by
  decide +kernel
def t22097 : CertTree := (.branch false t43755 [(2,t43756),(6,t43757),(7,t43758),(8,t43759)])
theorem t22097_ok : checkTreeNode 12 85 9 [1,2,0,8,6,4,0,0,0,7,5] [] [] t22097 = true := by
  dsimp only [t22097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43755_ok,t43756_ok,t43757_ok,t43758_ok,t43759_ok]
  decide +kernel
def t22096 : CertTree := (.conflictDup 1 3 4 6)
theorem t22096_ok : checkTreeNode 12 85 9 [1,2,8,0,6,4,0,0,0,7,5] [] [] t22096 = true := by
  decide +kernel
def t22095 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t22095_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,0,0,7,5] [8] [] t22095 = true := by
  decide +kernel
def t22094 : CertTree := (.branch false t43750 [(2,t43751),(3,t43752),(6,t43753),(7,t43754)])
theorem t22094_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,0,7,8,5] [] [] t22094 = true := by
  dsimp only [t22094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43750_ok,t43751_ok,t43752_ok,t43753_ok,t43754_ok]
  decide +kernel
def t22093 : CertTree := (.branch false t43745 [(2,t43746),(3,t43747),(6,t43748),(9,t43749)])
theorem t22093_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,8,7,0,5] [] [] t22093 = true := by
  dsimp only [t22093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43745_ok,t43746_ok,t43747_ok,t43748_ok,t43749_ok]
  decide +kernel
def t22092 : CertTree := (.dual 10003 [(208,p 0x172d492e5a0e290612828f34618830c2),(209,p 0x172d492e520e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t22092_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,8,0,7,0,5] [] [] t22092 = true := by
  decide +kernel
def t22091 : CertTree := (.dual 9998 [(278,p 0x172d492eb96730939449c834618830c2),(555,p 0x172d492ea92730839439c834618830c2)] [])
theorem t22091_ok : checkTreeNode 12 85 9 [1,2,0,8,6,4,0,0,7,0,5] [] [] t22091 = true := by
  decide +kernel
def t22090 : CertTree := (.conflictDup 1 3 4 6)
theorem t22090_ok : checkTreeNode 12 85 9 [1,2,8,0,6,4,0,0,7,0,5] [] [] t22090 = true := by
  decide +kernel
def t22089 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t22089_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,0,7,0,5] [8] [] t22089 = true := by
  decide +kernel
def t22088 : CertTree := (.branch false t43740 [(2,t43741),(3,t43742),(6,t43743),(8,t43744)])
theorem t22088_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,7,0,8,5] [] [] t22088 = true := by
  dsimp only [t22088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43740_ok,t43741_ok,t43742_ok,t43743_ok,t43744_ok]
  decide +kernel
def t22087 : CertTree := (.branch false t43735 [(2,t43736),(3,t43737),(6,t43738),(9,t43739)])
theorem t22087_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,7,8,0,5] [] [] t22087 = true := by
  dsimp only [t22087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43735_ok,t43736_ok,t43737_ok,t43738_ok,t43739_ok]
  decide +kernel
def t22086 : CertTree := (.dual 10004 [(667,p 0x175cb4a05a4e2d2614929134618830c2),(666,p 0xb9294891c318818c2)] [])
theorem t22086_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,8,7,0,0,5] [] [] t22086 = true := by
  decide +kernel
def t22085 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t22085_ok : checkTreeNode 12 85 9 [1,2,0,8,6,4,0,7,0,0,5] [] [] t22085 = true := by
  decide +kernel
def t22084 : CertTree := (.conflictDup 1 3 4 6)
theorem t22084_ok : checkTreeNode 12 85 9 [1,2,8,0,6,4,0,7,0,0,5] [] [] t22084 = true := by
  decide +kernel
def t22083 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t22083_ok : checkTreeNode 12 85 9 [1,2,0,0,6,4,0,7,0,0,5] [8] [] t22083 = true := by
  decide +kernel
def t22082 : CertTree := (.branch false t43730 [(2,t43731),(4,t43732),(6,t43733),(7,t43734)])
theorem t22082_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,0,8,7,5] [] [] t22082 = true := by
  dsimp only [t22082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43730_ok,t43731_ok,t43732_ok,t43733_ok,t43734_ok]
  decide +kernel
def t22081 : CertTree := (.branch false t43725 [(2,t43726),(4,t43727),(6,t43728),(8,t43729)])
theorem t22081_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,8,0,7,5] [] [] t22081 = true := by
  dsimp only [t22081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43725_ok,t43726_ok,t43727_ok,t43728_ok,t43729_ok]
  decide +kernel
def t22080 : CertTree := (.conflictDup 5 7 9 11)
theorem t22080_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,8,0,0,7,5] [] [] t22080 = true := by
  decide +kernel
def t22079 : CertTree := (.conflictDup 4 6 9 11)
theorem t22079_ok : checkTreeNode 12 85 9 [1,2,0,6,8,4,0,0,0,7,5] [] [] t22079 = true := by
  decide +kernel
def t22078 : CertTree := (.dual 10001 [(909,p 0x2eba641cc3c62902946),(455,p 0x174d120e61a3148),(454,p 0x174511ce61a2948),(455,p 0x134511ce61a2948)] [])
theorem t22078_ok : checkTreeNode 12 85 9 [1,2,8,6,0,4,0,0,0,7,5] [] [] t22078 = true := by
  decide +kernel
def t22077 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t22077_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,0,0,7,5] [8] [] t22077 = true := by
  decide +kernel
def t22076 : CertTree := (.branch false t43720 [(2,t43721),(4,t43722),(6,t43723),(7,t43724)])
theorem t22076_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,0,7,8,5] [] [] t22076 = true := by
  dsimp only [t22076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43720_ok,t43721_ok,t43722_ok,t43723_ok,t43724_ok]
  decide +kernel
def t22075 : CertTree := (.branch false t43715 [(2,t43716),(4,t43717),(6,t43718),(9,t43719)])
theorem t22075_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,8,7,0,5] [] [] t22075 = true := by
  dsimp only [t22075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43715_ok,t43716_ok,t43717_ok,t43718_ok,t43719_ok]
  decide +kernel
def t22074 : CertTree := (.branch false t43710 [(2,t43711),(4,t43712),(7,t43713),(9,t43714)])
theorem t22074_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,8,0,7,0,5] [] [] t22074 = true := by
  dsimp only [t22074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43710_ok,t43711_ok,t43712_ok,t43713_ok,t43714_ok]
  decide +kernel
def t22073 : CertTree := (.dual 9998 [(278,p 0x172d492eb96730939449c834618830c2),(555,p 0x172d492ea92730839439c834618830c2)] [])
theorem t22073_ok : checkTreeNode 12 85 9 [1,2,0,6,8,4,0,0,7,0,5] [] [] t22073 = true := by
  decide +kernel
def t22072 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t22072_ok : checkTreeNode 12 85 9 [1,2,8,6,0,4,0,0,7,0,5] [] [] t22072 = true := by
  decide +kernel
def t22071 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t22071_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,0,7,0,5] [8] [] t22071 = true := by
  decide +kernel
def t22070 : CertTree := (.branch false t43705 [(2,t43706),(4,t43707),(6,t43708),(8,t43709)])
theorem t22070_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,7,0,8,5] [] [] t22070 = true := by
  dsimp only [t22070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43705_ok,t43706_ok,t43707_ok,t43708_ok,t43709_ok]
  decide +kernel
def t22069 : CertTree := (.branch false t43700 [(2,t43701),(4,t43702),(6,t43703),(9,t43704)])
theorem t22069_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,7,8,0,5] [] [] t22069 = true := by
  dsimp only [t22069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43700_ok,t43701_ok,t43702_ok,t43703_ok,t43704_ok]
  decide +kernel
def t22068 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22068_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,8,7,0,0,5] [] [] t22068 = true := by
  decide +kernel
def t22067 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t22067_ok : checkTreeNode 12 85 9 [1,2,0,6,8,4,0,7,0,0,5] [] [] t22067 = true := by
  decide +kernel
def t22066 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t22066_ok : checkTreeNode 12 85 9 [1,2,8,6,0,4,0,7,0,0,5] [] [] t22066 = true := by
  decide +kernel
def t22065 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t22065_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,0,7,0,0,5] [8] [] t22065 = true := by
  decide +kernel
def t22064 : CertTree := (.branch false t43695 [(2,t43696),(4,t43697),(7,t43698),(8,t43699)])
theorem t22064_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,7,0,0,8,5] [] [] t22064 = true := by
  dsimp only [t22064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43695_ok,t43696_ok,t43697_ok,t43698_ok,t43699_ok]
  decide +kernel
def t22063 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22063_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,7,0,8,0,5] [] [] t22063 = true := by
  decide +kernel
def t22062 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22062_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,7,8,0,0,5] [] [] t22062 = true := by
  decide +kernel
def t22061 : CertTree := (.dual 10002 [(238,p 0x175d72d0716830941442083c718838c2),(714,p 0x5d754941c4a0c24418820c2),(358,p 0x5d74c841c420c24418820c2),(476,p 0x2a4a52),(2143,p 0x5294)] [])
theorem t22061_ok : checkTreeNode 12 85 9 [1,2,0,6,8,4,7,0,0,0,5] [] [] t22061 = true := by
  decide +kernel
def t22060 : CertTree := (.conflictDup 0 3 5 7)
theorem t22060_ok : checkTreeNode 12 85 9 [1,2,8,6,0,4,7,0,0,0,5] [] [] t22060 = true := by
  decide +kernel
def t22059 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t22059_ok : checkTreeNode 12 85 9 [1,2,0,6,0,4,7,0,0,0,5] [8] [] t22059 = true := by
  decide +kernel
def t10699 : CertTree := (.branch false t22095 [(2,t22096),(3,t22097),(6,t22098),(7,t22099),(8,t22100)])
theorem t10699_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,0,0,0,7,5] [] [] t10699 = true := by
  dsimp only [t10699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22095_ok,t22096_ok,t22097_ok,t22098_ok,t22099_ok,t22100_ok]
  decide +kernel
def t10698 : CertTree := (.branch false t22089 [(2,t22090),(3,t22091),(6,t22092),(7,t22093),(9,t22094)])
theorem t10698_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,0,0,7,0,5] [] [] t10698 = true := by
  dsimp only [t10698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22089_ok,t22090_ok,t22091_ok,t22092_ok,t22093_ok,t22094_ok]
  decide +kernel
def t10697 : CertTree := (.branch false t22083 [(2,t22084),(3,t22085),(6,t22086),(8,t22087),(9,t22088)])
theorem t10697_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,0,7,0,0,5] [] [] t10697 = true := by
  dsimp only [t10697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22083_ok,t22084_ok,t22085_ok,t22086_ok,t22087_ok,t22088_ok]
  decide +kernel
def t10696 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10696_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,7,0,0,0,5] [] [] t10696 = true := by
  decide +kernel
def t10695 : CertTree := (.dual 9997 [(595,p 0x2ebaeb94730939441c834618830c2),(238,p 0x2ebae990730739439c834618830c2),(1191,p 0x2a4a52)] [])
theorem t10695_ok : checkTreeNode 12 85 8 [1,2,0,7,6,4,0,0,0,0,5] [] [] t10695 = true := by
  decide +kernel
def t10694 : CertTree := (.conflictDup 0 3 4 6)
theorem t10694_ok : checkTreeNode 12 85 8 [1,2,7,0,6,4,0,0,0,0,5] [] [] t10694 = true := by
  decide +kernel
def t10693 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t10693_ok : checkTreeNode 12 85 8 [1,2,0,0,6,4,0,0,0,0,5] [7] [] t10693 = true := by
  decide +kernel
def t10692 : CertTree := (.branch false t22077 [(2,t22078),(4,t22079),(6,t22080),(7,t22081),(8,t22082)])
theorem t10692_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,0,0,0,7,5] [] [] t10692 = true := by
  dsimp only [t10692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22077_ok,t22078_ok,t22079_ok,t22080_ok,t22081_ok,t22082_ok]
  decide +kernel
def t10691 : CertTree := (.branch false t22071 [(2,t22072),(4,t22073),(6,t22074),(7,t22075),(9,t22076)])
theorem t10691_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,0,0,7,0,5] [] [] t10691 = true := by
  dsimp only [t10691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22071_ok,t22072_ok,t22073_ok,t22074_ok,t22075_ok,t22076_ok]
  decide +kernel
def t10690 : CertTree := (.branch false t22065 [(2,t22066),(4,t22067),(6,t22068),(8,t22069),(9,t22070)])
theorem t10690_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,0,7,0,0,5] [] [] t10690 = true := by
  dsimp only [t10690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22065_ok,t22066_ok,t22067_ok,t22068_ok,t22069_ok,t22070_ok]
  decide +kernel
def t10689 : CertTree := (.branch false t22059 [(2,t22060),(4,t22061),(7,t22062),(8,t22063),(9,t22064)])
theorem t10689_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,7,0,0,0,5] [] [] t10689 = true := by
  dsimp only [t10689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22059_ok,t22060_ok,t22061_ok,t22062_ok,t22063_ok,t22064_ok]
  decide +kernel
def t10688 : CertTree := (.dual 9997 [(595,p 0x2ebaeb94730939441c834618830c2),(238,p 0x2ebae990730739439c834618830c2),(1191,p 0x2a4a52)] [])
theorem t10688_ok : checkTreeNode 12 85 8 [1,2,0,6,7,4,0,0,0,0,5] [] [] t10688 = true := by
  decide +kernel
def t10687 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t10687_ok : checkTreeNode 12 85 8 [1,2,7,6,0,4,0,0,0,0,5] [] [] t10687 = true := by
  decide +kernel
def t10686 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t10686_ok : checkTreeNode 12 85 8 [1,2,0,6,0,4,0,0,0,0,5] [7] [] t10686 = true := by
  decide +kernel
def t4375 : CertTree := (.branch false t10693 [(2,t10694),(3,t10695),(6,t10696),(7,t10697),(8,t10698),(9,t10699)])
theorem t4375_ok : checkTreeNode 12 85 7 [1,2,0,0,6,4,0,0,0,0,5] [] [] t4375 = true := by
  dsimp only [t4375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10693_ok,t10694_ok,t10695_ok,t10696_ok,t10697_ok,t10698_ok,t10699_ok]
  decide +kernel
def t4374 : CertTree := (.branch false t10686 [(2,t10687),(4,t10688),(6,t10689),(7,t10690),(8,t10691),(9,t10692)])
theorem t4374_ok : checkTreeNode 12 85 7 [1,2,0,6,0,4,0,0,0,0,5] [] [] t4374 = true := by
  dsimp only [t4374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10686_ok,t10687_ok,t10688_ok,t10689_ok,t10690_ok,t10691_ok,t10692_ok]
  decide +kernel
end Pure12L85
